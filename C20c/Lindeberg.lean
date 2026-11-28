module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Quantitative Lindeberg `C_b^3` Replacement Telescope & Gaussian Bounds

Provides a completely elementary, zero-CLT-dependency replacement for the Central Limit Theorem
on bounded `C_b^2` test functions with Lipschitz second derivative (`HasCubicTaylor`), together
with explicit quintic Hermite step/bump functions and elementary Gaussian tail/interval bounds.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Optim.KLS

/-! ### 1. `HasCubicTaylor` and Convolution Stability -/

/-- A function `f : ℝ → ℝ` with bounded continuous derivatives `f', f''` satisfying a global
cubic Taylor remainder bound with constant `C3 ≥ 0`. -/
structure HasCubicTaylor (f f' f'' : ℝ → ℝ) (C3 : ℝ) : Prop where
  nonneg_C3 : 0 ≤ C3
  cont_f : Continuous f
  cont_f' : Continuous f'
  cont_f'' : Continuous f''
  bdd_f : ∃ M0, ∀ x, |f x| ≤ M0
  bdd_f' : ∃ M1, ∀ x, |f' x| ≤ M1
  bdd_f'' : ∃ M2, ∀ x, |f'' x| ≤ M2
  taylor : ∀ s u, |f (s + u) - (f s + f' s * u + f'' s * u ^ 2 / 2)| ≤ C3 / 6 * |u| ^ 3

/-- Additive convolution operator `(convOp ρ f) s = ∫ w, f (s + w) ∂ρ`. -/
def convOp (ρ : Measure ℝ) (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ w, f (s + w) ∂ρ

lemma integrable_translate_of_bdd_cont {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    {f : ℝ → ℝ} (hcont : Continuous f) (hbdd : ∃ M, ∀ x, |f x| ≤ M) (s : ℝ) :
    Integrable (fun w => f (s + w)) ρ := by
  obtain ⟨M, hM⟩ := hbdd
  refine Integrable.of_bound (hcont.comp (continuous_const.add continuous_id)).aestronglyMeasurable
    (max M 0) ?_
  filter_upwards with w
  simpa [Real.norm_eq_abs] using (hM (s + w)).trans (le_max_left M 0)

lemma continuous_convOp {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    {f : ℝ → ℝ} (hcont : Continuous f) (hbdd : ∃ M, ∀ x, |f x| ≤ M) :
    Continuous (convOp ρ f) := by
  obtain ⟨M, hM⟩ := hbdd
  refine continuous_of_dominated (bound := fun _ => max M 0) ?_ ?_ (integrable_const _) ?_
  · intro s
    exact (hcont.comp (continuous_const.add continuous_id)).aestronglyMeasurable
  · intro s
    filter_upwards with w
    simpa [Real.norm_eq_abs] using (hM (s + w)).trans (le_max_left M 0)
  · filter_upwards with w
    exact hcont.comp (continuous_id.add continuous_const)

lemma convOp_abs_le {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    {f : ℝ → ℝ} {M : ℝ} (hf : ∀ x, |f x| ≤ M) (s : ℝ) :
    |convOp ρ f s| ≤ M := by
  unfold convOp
  calc |∫ w, f (s + w) ∂ρ|
      ≤ ∫ w, |f (s + w)| ∂ρ := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun w => f (s + w))
    _ ≤ ∫ _w, M ∂ρ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (integrable_const M) ?_
        exact ae_of_all _ fun w => hf (s + w)
    _ = M := by simp [measureReal_def]

lemma convOp_sub {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    {f g : ℝ → ℝ} (hf : Continuous f) (hbf : ∃ M, ∀ x, |f x| ≤ M)
    (hg : Continuous g) (hbg : ∃ M, ∀ x, |g x| ≤ M) (s : ℝ) :
    convOp ρ f s - convOp ρ g s = convOp ρ (fun x => f x - g x) s := by
  unfold convOp
  exact (integral_sub (integrable_translate_of_bdd_cont hf hbf s)
    (integrable_translate_of_bdd_cont hg hbg s)).symm

lemma HasCubicTaylor.convOp {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    {f f' f'' : ℝ → ℝ} {C3 : ℝ} (h : HasCubicTaylor f f' f'' C3) :
    HasCubicTaylor (Optim.KLS.convOp ρ f) (Optim.KLS.convOp ρ f') (Optim.KLS.convOp ρ f'') C3 where
  nonneg_C3 := h.nonneg_C3
  cont_f := continuous_convOp h.cont_f h.bdd_f
  cont_f' := continuous_convOp h.cont_f' h.bdd_f'
  cont_f'' := continuous_convOp h.cont_f'' h.bdd_f''
  bdd_f := by
    obtain ⟨M0, hM0⟩ := h.bdd_f
    exact ⟨max M0 0, fun s => convOp_abs_le (ρ := ρ)
      (fun x => (hM0 x).trans (le_max_left _ _)) s⟩
  bdd_f' := by
    obtain ⟨M1, hM1⟩ := h.bdd_f'
    exact ⟨max M1 0, fun s => convOp_abs_le (ρ := ρ)
      (fun x => (hM1 x).trans (le_max_left _ _)) s⟩
  bdd_f'' := by
    obtain ⟨M2, hM2⟩ := h.bdd_f''
    exact ⟨max M2 0, fun s => convOp_abs_le (ρ := ρ)
      (fun x => (hM2 x).trans (le_max_left _ _)) s⟩
  taylor := fun s u => by
    have i1 := integrable_translate_of_bdd_cont (ρ := ρ) h.cont_f h.bdd_f (s + u)
    have i2 := integrable_translate_of_bdd_cont (ρ := ρ) h.cont_f h.bdd_f s
    have i3 := (integrable_translate_of_bdd_cont (ρ := ρ) h.cont_f' h.bdd_f' s).mul_const u
    have i4 := ((integrable_translate_of_bdd_cont (ρ := ρ) h.cont_f'' h.bdd_f'' s).mul_const (u ^ 2)).div_const 2
    have i1' : Integrable (fun w => f ((s + w) + u)) ρ := by
      convert i1 using 1; ext w; ring_nf
    have i23 : Integrable (fun w => f (s + w) + f' (s + w) * u) ρ := i2.add i3
    have i234 : Integrable (fun w => f (s + w) + f' (s + w) * u + f'' (s + w) * u ^ 2 / 2) ρ :=
      i23.add i4
    have hEq :
        Optim.KLS.convOp ρ f (s + u) -
          (Optim.KLS.convOp ρ f s + Optim.KLS.convOp ρ f' s * u +
            Optim.KLS.convOp ρ f'' s * u ^ 2 / 2) =
        ∫ w, (f ((s + w) + u) - (f (s + w) + f' (s + w) * u + f'' (s + w) * u ^ 2 / 2)) ∂ρ := by
      unfold Optim.KLS.convOp
      rw [integral_sub i1' i234, integral_add i23 i4, integral_add i2 i3,
        integral_mul_const, integral_div, integral_mul_const]
      congr 1
      congr 1; ext w; ring_nf
    rw [hEq]
    calc |∫ w, (f ((s + w) + u) - (f (s + w) + f' (s + w) * u + f'' (s + w) * u ^ 2 / 2)) ∂ρ|
        ≤ ∫ w, |f ((s + w) + u) - (f (s + w) + f' (s + w) * u + f'' (s + w) * u ^ 2 / 2)| ∂ρ :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _w, (C3 / 6 * |u| ^ 3) ∂ρ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
            (integrable_const _) (ae_of_all _ fun w => h.taylor (s + w) u)
      _ = C3 / 6 * |u| ^ 3 := by simp [measureReal_def]

lemma HasCubicTaylor.convOp_iterate {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    {f f' f'' : ℝ → ℝ} {C3 : ℝ} (h : HasCubicTaylor f f' f'' C3) (k : ℕ) :
    HasCubicTaylor ((Optim.KLS.convOp ρ)^[k] f)
      ((Optim.KLS.convOp ρ)^[k] f') ((Optim.KLS.convOp ρ)^[k] f'') C3 := by
  induction k with
  | zero => exact h
  | succ k ih =>
    simpa only [Function.iterate_succ_apply'] using ih.convOp

/-! ### 2. One-Step Comparison and `n`-Step Lindeberg Telescope -/

lemma convOp_approx_quad {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {v : ℝ}
    (hint1 : Integrable (fun w : ℝ => w) ρ) (hmean : ∫ w, w ∂ρ = 0)
    (hint2 : Integrable (fun w : ℝ => w ^ 2) ρ) (hvar : ∫ w, w ^ 2 ∂ρ = v)
    (hint3 : Integrable (fun w : ℝ => |w| ^ 3) ρ)
    {f f' f'' : ℝ → ℝ} {C3 : ℝ} (h : HasCubicTaylor f f' f'' C3) (s : ℝ) :
    |convOp ρ f s - (f s + f'' s * v / 2)| ≤ C3 / 6 * ∫ w, |w| ^ 3 ∂ρ := by
  have i1 := integrable_translate_of_bdd_cont (ρ := ρ) h.cont_f h.bdd_f s
  have i2 : Integrable (fun _w : ℝ => f s) ρ := integrable_const _
  have i3 : Integrable (fun w : ℝ => f' s * w) ρ := hint1.const_mul _
  have i4 : Integrable (fun w : ℝ => f'' s * w ^ 2 / 2) ρ := (hint2.const_mul _).div_const 2
  have i23 : Integrable (fun w : ℝ => f s + f' s * w) ρ := i2.add i3
  have i234 : Integrable (fun w : ℝ => f s + f' s * w + f'' s * w ^ 2 / 2) ρ := i23.add i4
  have hEq :
      convOp ρ f s - (f s + f'' s * v / 2) =
      ∫ w, (f (s + w) - (f s + f' s * w + f'' s * w ^ 2 / 2)) ∂ρ := by
    unfold convOp
    rw [integral_sub i1 i234, integral_add i23 i4, integral_add i2 i3,
      integral_const, integral_const_mul, integral_div, integral_const_mul, hmean, hvar]
    simp [measureReal_def]
  rw [hEq]
  calc |∫ w, (f (s + w) - (f s + f' s * w + f'' s * w ^ 2 / 2)) ∂ρ|
      ≤ ∫ w, |f (s + w) - (f s + f' s * w + f'' s * w ^ 2 / 2)| ∂ρ :=
        abs_integral_le_integral_abs
    _ ≤ ∫ w, (C3 / 6 * |w| ^ 3) ∂ρ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
          (hint3.const_mul _) (ae_of_all _ fun w => h.taylor s w)
    _ = C3 / 6 * ∫ w, |w| ^ 3 ∂ρ := integral_const_mul _ _

lemma lindeberg_one_step {ρ₁ ρ₂ : Measure ℝ} [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂]
    {v : ℝ}
    (h1_1 : Integrable (fun w : ℝ => w) ρ₁) (hm1 : ∫ w, w ∂ρ₁ = 0)
    (h1_2 : Integrable (fun w : ℝ => w ^ 2) ρ₁) (hv1 : ∫ w, w ^ 2 ∂ρ₁ = v)
    (h1_3 : Integrable (fun w : ℝ => |w| ^ 3) ρ₁)
    (h2_1 : Integrable (fun w : ℝ => w) ρ₂) (hm2 : ∫ w, w ∂ρ₂ = 0)
    (h2_2 : Integrable (fun w : ℝ => w ^ 2) ρ₂) (hv2 : ∫ w, w ^ 2 ∂ρ₂ = v)
    (h2_3 : Integrable (fun w : ℝ => |w| ^ 3) ρ₂)
    {f f' f'' : ℝ → ℝ} {C3 : ℝ} (h : HasCubicTaylor f f' f'' C3) (s : ℝ) :
    |convOp ρ₁ f s - convOp ρ₂ f s| ≤
      C3 / 6 * (∫ w, |w| ^ 3 ∂ρ₁ + ∫ w, |w| ^ 3 ∂ρ₂) := by
  have e1 := convOp_approx_quad h1_1 hm1 h1_2 hv1 h1_3 h s
  have e2 := convOp_approx_quad h2_1 hm2 h2_2 hv2 h2_3 h s
  have htri : |convOp ρ₁ f s - convOp ρ₂ f s| ≤
      |convOp ρ₁ f s - (f s + f'' s * v / 2)| + |convOp ρ₂ f s - (f s + f'' s * v / 2)| := by
    have := abs_sub_le (convOp ρ₁ f s) (f s + f'' s * v / 2) (convOp ρ₂ f s)
    rwa [abs_sub_comm (f s + f'' s * v / 2) (convOp ρ₂ f s)] at this
  linarith

/-- The `n`-step Lindeberg replacement telescope: no Fourier transforms, no Lévy continuity,
no differentiation under the integral sign. -/
theorem lindeberg_telescope {ρ₁ ρ₂ : Measure ℝ} [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂]
    {v : ℝ}
    (h1_1 : Integrable (fun w : ℝ => w) ρ₁) (hm1 : ∫ w, w ∂ρ₁ = 0)
    (h1_2 : Integrable (fun w : ℝ => w ^ 2) ρ₁) (hv1 : ∫ w, w ^ 2 ∂ρ₁ = v)
    (h1_3 : Integrable (fun w : ℝ => |w| ^ 3) ρ₁)
    (h2_1 : Integrable (fun w : ℝ => w) ρ₂) (hm2 : ∫ w, w ∂ρ₂ = 0)
    (h2_2 : Integrable (fun w : ℝ => w ^ 2) ρ₂) (hv2 : ∫ w, w ^ 2 ∂ρ₂ = v)
    (h2_3 : Integrable (fun w : ℝ => |w| ^ 3) ρ₂)
    {f f' f'' : ℝ → ℝ} {C3 : ℝ} (h : HasCubicTaylor f f' f'' C3) (n : ℕ) (s : ℝ) :
    |(convOp ρ₁)^[n] f s - (convOp ρ₂)^[n] f s| ≤
      (n : ℝ) * (C3 / 6 * (∫ w, |w| ^ 3 ∂ρ₁ + ∫ w, |w| ^ 3 ∂ρ₂)) := by
  set E := C3 / 6 * (∫ w, |w| ^ 3 ∂ρ₁ + ∫ w, |w| ^ 3 ∂ρ₂)
  induction n generalizing s with
  | zero => simp
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    have hk1 := h.convOp_iterate (ρ := ρ₁) k
    have hk2 := h.convOp_iterate (ρ := ρ₂) k
    have hsplit :
        convOp ρ₁ ((convOp ρ₁)^[k] f) s - convOp ρ₂ ((convOp ρ₂)^[k] f) s =
        (convOp ρ₁ ((convOp ρ₁)^[k] f) s - convOp ρ₁ ((convOp ρ₂)^[k] f) s) +
        (convOp ρ₁ ((convOp ρ₂)^[k] f) s - convOp ρ₂ ((convOp ρ₂)^[k] f) s) := by ring
    rw [hsplit]
    have hterm1 : |convOp ρ₁ ((convOp ρ₁)^[k] f) s - convOp ρ₁ ((convOp ρ₂)^[k] f) s| ≤
        (k : ℝ) * E := by
      rw [convOp_sub hk1.cont_f hk1.bdd_f hk2.cont_f hk2.bdd_f s]
      exact convOp_abs_le (ρ := ρ₁) (fun x => ih x) s
    have hterm2 : |convOp ρ₁ ((convOp ρ₂)^[k] f) s - convOp ρ₂ ((convOp ρ₂)^[k] f) s| ≤ E :=
      lindeberg_one_step h1_1 hm1 h1_2 hv1 h1_3 h2_1 hm2 h2_2 hv2 h2_3 hk2 s
    calc |convOp ρ₁ ((convOp ρ₁)^[k] f) s - convOp ρ₁ ((convOp ρ₂)^[k] f) s +
            (convOp ρ₁ ((convOp ρ₂)^[k] f) s - convOp ρ₂ ((convOp ρ₂)^[k] f) s)|
        ≤ |convOp ρ₁ ((convOp ρ₁)^[k] f) s - convOp ρ₁ ((convOp ρ₂)^[k] f) s| +
          |convOp ρ₁ ((convOp ρ₂)^[k] f) s - convOp ρ₂ ((convOp ρ₂)^[k] f) s| := abs_add_le _ _
      _ ≤ (k : ℝ) * E + E := add_le_add hterm1 hterm2
      _ = ((k + 1 : ℕ) : ℝ) * E := by push_cast; ring

/-! ### 3. Identifying Iterated Convolutions with Product Measures and Gaussians -/

lemma convOp_iterate_eq_pi {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {g : ℝ → ℝ} (hg : Measurable g)
    {φ : ℝ → ℝ} (hcont : Continuous φ) (hbdd : ∃ M, ∀ x, |φ x| ≤ M) (n : ℕ) (s : ℝ) :
    (convOp (ν.map g))^[n] φ s =
      ∫ x : Fin n → ℝ, φ (s + ∑ i, g (x i)) ∂(Measure.pi fun _ => ν) := by
  induction n generalizing s with
  | zero =>
    simp [measureReal_def]
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    have hmp := (MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => ν) 0).symm
    have hcomp :
        ∫ x : Fin (k + 1) → ℝ, φ (s + ∑ i, g (x i)) ∂(Measure.pi fun _ => ν) =
        ∫ p : ℝ × (Fin k → ℝ), φ ((s + g p.1) + ∑ j : Fin k, g (p.2 j))
          ∂(ν.prod (Measure.pi fun _ => ν)) := by
      rw [← hmp.integral_comp']
      congr 1; ext ⟨y, z⟩
      simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Equiv.coe_fn_mk, Fin.sum_univ_succ, Fin.insertNth_zero, Fin.cons_zero, Fin.cons_succ,
        cast_eq]
      ring_nf
    rw [hcomp]
    obtain ⟨M, hM⟩ := hbdd
    have hint_prod : Integrable (fun p : ℝ × (Fin k → ℝ) =>
        φ ((s + g p.1) + ∑ j : Fin k, g (p.2 j))) (ν.prod (Measure.pi fun _ => ν)) := by
      refine Integrable.of_bound ?_ (max M 0) ?_
      · refine (hcont.measurable.comp ?_).aestronglyMeasurable
        exact (measurable_const.add (hg.comp measurable_fst)).add
          (Finset.measurable_sum _ fun j _ => hg.comp ((measurable_pi_apply j).comp measurable_snd))
      · filter_upwards with p
        simpa [Real.norm_eq_abs] using (hM _).trans (le_max_left M 0)
    rw [integral_prod _ hint_prod]
    simp_rw [← ih]
    have hcont_k : Continuous ((convOp (ν.map g))^[k] φ) := by
      clear ih hcomp hint_prod hmp
      induction k with
      | zero => exact hcont
      | succ m ihm =>
        have hbdd_m : ∃ M', ∀ x, |(convOp (ν.map g))^[m] φ x| ≤ M' := by
          clear ihm
          induction m with
          | zero => exact ⟨M, hM⟩
          | succ r ihr =>
            obtain ⟨Mr, hMr⟩ := ihr
            refine ⟨max Mr 0, fun x => ?_⟩
            simpa only [Function.iterate_succ_apply'] using
              convOp_abs_le (ρ := ν.map g) (fun z => (hMr z).trans (le_max_left _ _)) x
        simpa only [Function.iterate_succ_apply'] using continuous_convOp ihm hbdd_m
    change ∫ w, ((convOp (ν.map g))^[k] φ) (s + w) ∂(ν.map g) = _
    exact integral_map hg.aemeasurable
      ((hcont_k.comp (continuous_const.add continuous_id)).aestronglyMeasurable)

lemma convOp_iterate_gaussianReal (v : ℝ≥0) {φ : ℝ → ℝ}
    (hcont : Continuous φ) (hbdd : ∃ M, ∀ x, |φ x| ≤ M) (k : ℕ) (s : ℝ) :
    (convOp (gaussianReal 0 v))^[k] φ s = ∫ z, φ (s + z) ∂(gaussianReal 0 (k • v)) := by
  induction k generalizing s with
  | zero =>
    simp [gaussianReal_zero_var]
  | succ m ih =>
    simp only [Function.iterate_succ_apply']
    change ∫ w, (convOp (gaussianReal 0 v))^[m] φ (s + w) ∂gaussianReal 0 v = _
    simp_rw [ih]
    obtain ⟨M, hM⟩ := hbdd
    have hint : Integrable (fun p : ℝ × ℝ => φ (s + (p.1 + p.2)))
        ((gaussianReal 0 v).prod (gaussianReal 0 (m • v))) := by
      refine Integrable.of_bound
        ((hcont.comp (continuous_const.add (continuous_fst.add continuous_snd))).aestronglyMeasurable)
        (max M 0) ?_
      filter_upwards with p
      simpa [Real.norm_eq_abs] using (hM _).trans (le_max_left M 0)
    have hconv : ((gaussianReal 0 v).prod (gaussianReal 0 (m • v))).map (fun p : ℝ × ℝ => p.1 + p.2) =
        gaussianReal 0 ((m + 1) • v) := by
      have h1 : ((gaussianReal 0 v).prod (gaussianReal 0 (m • v))).map (fun p : ℝ × ℝ => p.1 + p.2) =
          (gaussianReal 0 v) ∗ (gaussianReal 0 (m • v)) := rfl
      rw [h1, gaussianReal_conv_gaussianReal, add_zero, add_smul, one_smul, add_comm]
    calc ∫ w, (∫ z, φ (s + w + z) ∂gaussianReal 0 (m • v)) ∂gaussianReal 0 v
        = ∫ w, (∫ z, φ (s + (w + z)) ∂gaussianReal 0 (m • v)) ∂gaussianReal 0 v := by
          congr 1; ext w; congr 1; ext z; ring_nf
      _ = ∫ p : ℝ × ℝ, φ (s + (p.1 + p.2)) ∂((gaussianReal 0 v).prod (gaussianReal 0 (m • v))) :=
          (integral_prod _ hint).symm
      _ = ∫ z, φ (s + z) ∂(((gaussianReal 0 v).prod (gaussianReal 0 (m • v))).map
            (fun p : ℝ × ℝ => p.1 + p.2)) :=
          (integral_map (f := fun z => φ (s + z)) (continuous_fst.add continuous_snd).aemeasurable
            (hcont.comp (continuous_const.add continuous_id)).aestronglyMeasurable).symm
      _ = ∫ z, φ (s + z) ∂(gaussianReal 0 ((m + 1) • v)) := by rw [hconv]

lemma integral_abs_cube_gaussianReal_scaled (n : ℕ) :
    ∫ z, |z| ^ 3 ∂(gaussianReal 0 ((n : ℝ≥0)⁻¹)) =
      (Real.sqrt n)⁻¹ ^ 3 * ∫ z, |z| ^ 3 ∂(gaussianReal 0 1) := by
  have hmap : (gaussianReal 0 1).map (fun z => (Real.sqrt n)⁻¹ * z) =
      gaussianReal 0 ((n : ℝ≥0)⁻¹) := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext
      simp [inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  rw [← hmap, integral_map (by fun_prop) (by fun_prop)]
  calc ∫ x, |(Real.sqrt ↑n)⁻¹ * x| ^ 3 ∂gaussianReal 0 1
      = ∫ x, (Real.sqrt ↑n)⁻¹ ^ 3 * |x| ^ 3 ∂gaussianReal 0 1 := by
        congr 1; ext x
        rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow]
    _ = (Real.sqrt ↑n)⁻¹ ^ 3 * ∫ x, |x| ^ 3 ∂gaussianReal 0 1 := integral_const_mul _ _

lemma integrable_abs_cube_gaussianReal (v : ℝ≥0) :
    Integrable (fun z : ℝ => |z| ^ 3) (gaussianReal 0 v) := by
  have h3 : MemLp (id : ℝ → ℝ) (3 : ℝ≥0) (gaussianReal 0 v) := memLp_id_gaussianReal 3
  have hint := h3.integrable_norm_rpow (by simp) (by simp)
  simpa [Real.norm_eq_abs] using hint

lemma integral_sq_gaussianReal (v : ℝ≥0) :
    ∫ z : ℝ, z ^ 2 ∂(gaussianReal 0 v) = v := by
  have hvar := variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hvar
  simpa using hvar

lemma integrable_sq_gaussianReal (v : ℝ≥0) :
    Integrable (fun z : ℝ => z ^ 2) (gaussianReal 0 v) := by
  have h2 : MemLp (id : ℝ → ℝ) (2 : ℝ≥0) (gaussianReal 0 v) := memLp_id_gaussianReal 2
  have hint := h2.integrable_sq
  simpa using hint

lemma integrable_id_gaussianReal (v : ℝ≥0) :
    Integrable (fun z : ℝ => z) (gaussianReal 0 v) := by
  have h1 : MemLp (id : ℝ → ℝ) (1 : ℝ≥0) (gaussianReal 0 v) := memLp_id_gaussianReal 1
  exact memLp_one_iff_integrable.mp h1

/-! ### 4. Quintic Hermite Step and Bump Functions with `HasCubicTaylor` -/

/-- Quintic Hermite step function: `0` on `(-∞, 0]`, `10u³ - 15u⁴ + 6u⁵` on `[0, 1]`, `1` on `[1, ∞)`. -/
def quinticStep (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else if u ≤ 1 then 10 * u ^ 3 - 15 * u ^ 4 + 6 * u ^ 5 else 1

def quinticStep' (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else if u ≤ 1 then 30 * u ^ 2 - 60 * u ^ 3 + 30 * u ^ 4 else 0

def quinticStep'' (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else if u ≤ 1 then 60 * u - 180 * u ^ 2 + 120 * u ^ 3 else 0

lemma quinticStep_nonneg (u : ℝ) : 0 ≤ quinticStep u := by
  unfold quinticStep
  split_ifs with h1 h2
  · exact le_refl 0
  · push Not at h1
    have : 10 * u ^ 3 - 15 * u ^ 4 + 6 * u ^ 5 = u ^ 3 * (6 * (u - 1) ^ 2 + 4 - 3 * u) := by ring
    rw [this]; nlinarith [pow_nonneg h1.le 3, sq_nonneg (u - 1)]
  · norm_num

lemma quinticStep_le_one (u : ℝ) : quinticStep u ≤ 1 := by
  unfold quinticStep
  split_ifs with h1 h2
  · norm_num
  · push Not at h1
    have : 1 - (10 * u ^ 3 - 15 * u ^ 4 + 6 * u ^ 5) =
        (1 - u) ^ 3 * (1 + 3 * u + 6 * u ^ 2) := by ring
    have hpos : 0 ≤ (1 - u) ^ 3 * (1 + 3 * u + 6 * u ^ 2) := by
      have : 0 ≤ 1 - u := by linarith
      nlinarith [pow_nonneg this 3, sq_nonneg u]
    linarith
  · exact le_refl 1

lemma quinticStep_of_le_zero {u : ℝ} (hu : u ≤ 0) : quinticStep u = 0 := by
  simp [quinticStep, hu]

lemma quinticStep_of_one_le {u : ℝ} (hu : 1 ≤ u) : quinticStep u = 1 := by
  unfold quinticStep
  split_ifs with h1 h2
  · linarith
  · have : u = 1 := le_antisymm h2 hu
    subst this; norm_num
  · rfl

lemma hasDerivAt_quinticStep (u : ℝ) : HasDerivAt quinticStep (quinticStep' u) u := by
  by_cases h0 : u < 0
  · have hev : quinticStep =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
      filter_upwards [eventually_lt_nhds h0] with x hx
      simp [quinticStep, hx.le]
    rw [show quinticStep' u = 0 by simp [quinticStep', h0.le]]
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev
  · by_cases h0e : u = 0
    · subst h0e
      rw [show quinticStep' 0 = 0 by simp [quinticStep']]
      rw [hasDerivAt_iff_tendsto_slope_zero]
      refine squeeze_zero_norm' (a := fun t => 31 * |t| ^ 2) ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))] with t ht
        simp only [zero_add, quinticStep_of_le_zero (le_refl 0), sub_zero, smul_eq_mul,
          Real.norm_eq_abs, abs_mul, abs_inv]
        by_cases ht0 : t ≤ 0
        · simp [quinticStep_of_le_zero ht0]; positivity
        · push Not at ht0
          have h1 : t ≤ 1 := ht.2.le
          rw [show quinticStep t = 10 * t ^ 3 - 15 * t ^ 4 + 6 * t ^ 5 by
            simp [quinticStep, not_le.mpr ht0, h1]]
          have habs : |t| = t := abs_of_pos ht0
          rw [habs]
          have hbound : |10 * t ^ 3 - 15 * t ^ 4 + 6 * t ^ 5| ≤ 31 * t ^ 3 := by
            rw [abs_le]
            constructor <;> nlinarith [pow_nonneg ht0.le 2, pow_nonneg ht0.le 3, pow_nonneg ht0.le 4]
          calc t⁻¹ * |10 * t ^ 3 - 15 * t ^ 4 + 6 * t ^ 5|
              ≤ t⁻¹ * (31 * t ^ 3) := mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr ht0.le)
            _ = 31 * t ^ 2 := by field_simp
      · have : Tendsto (fun t : ℝ => 31 * |t| ^ 2) (𝓝[≠] 0) (𝓝 (31 * |(0 : ℝ)| ^ 2)) :=
          ((continuous_abs.pow 2).const_mul 31).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        simpa using this
    · have h0gt : 0 < u := lt_of_le_of_ne (not_lt.mp h0) (Ne.symm h0e)
      by_cases h1 : u < 1
      · have hev : quinticStep =ᶠ[𝓝 u] fun x => 10 * x ^ 3 - 15 * x ^ 4 + 6 * x ^ 5 := by
          filter_upwards [Ioo_mem_nhds h0gt h1] with x hx
          simp [quinticStep, not_le.mpr hx.1, hx.2.le]
        rw [show quinticStep' u = 30 * u ^ 2 - 60 * u ^ 3 + 30 * u ^ 4 by
          simp [quinticStep', not_le.mpr h0gt, h1.le]]
        have hd : HasDerivAt (fun x : ℝ => 10 * x ^ 3 - 15 * x ^ 4 + 6 * x ^ 5)
            (30 * u ^ 2 - 60 * u ^ 3 + 30 * u ^ 4) u := by
          have := (((hasDerivAt_pow 3 u).const_mul 10).sub
            ((hasDerivAt_pow 4 u).const_mul 15)).add ((hasDerivAt_pow 5 u).const_mul 6)
          convert this using 1; ring
        exact hd.congr_of_eventuallyEq hev
      · by_cases h1e : u = 1
        · subst h1e
          rw [show quinticStep' 1 = 0 by simp [quinticStep']; norm_num]
          rw [hasDerivAt_iff_tendsto_slope_zero]
          refine squeeze_zero_norm' (a := fun t => 31 * |t| ^ 2) ?_ ?_
          · filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))] with t ht
            simp only [quinticStep_of_one_le (le_refl 1), smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
            by_cases ht0 : 0 ≤ t
            · rw [quinticStep_of_one_le (by linarith), sub_self, abs_zero, mul_zero]; positivity
            · push Not at ht0
              have hxpos : 0 < 1 + t := by linarith [ht.1]
              have hxle1 : 1 + t ≤ 1 := by linarith
              rw [show quinticStep (1 + t) = 10 * (1 + t) ^ 3 - 15 * (1 + t) ^ 4 + 6 * (1 + t) ^ 5 by
                simp [quinticStep, not_le.mpr hxpos, hxle1]]
              have hfac : 10 * (1 + t) ^ 3 - 15 * (1 + t) ^ 4 + 6 * (1 + t) ^ 5 - 1 =
                  t ^ 3 * (10 + 15 * t + 6 * t ^ 2) := by ring
              rw [hfac, abs_mul, abs_pow]
              have hpoly : |10 + 15 * t + 6 * t ^ 2| ≤ 31 := by
                rw [abs_le]
                constructor <;> nlinarith [ht.1, ht0]
              have htpos : 0 < |t| := abs_pos.mpr ht0.ne
              calc |t|⁻¹ * (|t| ^ 3 * |10 + 15 * t + 6 * t ^ 2|)
                  ≤ |t|⁻¹ * (|t| ^ 3 * 31) := by gcongr
                _ = 31 * |t| ^ 2 := by field_simp
          · have : Tendsto (fun t : ℝ => 31 * |t| ^ 2) (𝓝[≠] 0) (𝓝 (31 * |(0 : ℝ)| ^ 2)) :=
              ((continuous_abs.pow 2).const_mul 31).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
            simpa using this
        · have h1gt : 1 < u := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h1e)
          have hev : quinticStep =ᶠ[𝓝 u] fun _ => (1 : ℝ) := by
            filter_upwards [eventually_gt_nhds h1gt] with x hx
            exact quinticStep_of_one_le hx.le
          rw [show quinticStep' u = 0 by simp [quinticStep', not_le.mpr h0gt, not_le.mpr h1gt]]
          exact (hasDerivAt_const u (1 : ℝ)).congr_of_eventuallyEq hev

lemma hasDerivAt_quinticStep' (u : ℝ) : HasDerivAt quinticStep' (quinticStep'' u) u := by
  by_cases h0 : u < 0
  · have hev : quinticStep' =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
      filter_upwards [eventually_lt_nhds h0] with x hx
      simp [quinticStep', hx.le]
    rw [show quinticStep'' u = 0 by simp [quinticStep'', h0.le]]
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev
  · by_cases h0e : u = 0
    · subst h0e
      rw [show quinticStep'' 0 = 0 by simp [quinticStep'']]
      rw [hasDerivAt_iff_tendsto_slope_zero]
      refine squeeze_zero_norm' (a := fun t => 120 * |t|) ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))] with t ht
        simp only [zero_add, show quinticStep' 0 = 0 by simp [quinticStep'], sub_zero, smul_eq_mul,
          Real.norm_eq_abs, abs_mul, abs_inv]
        by_cases ht0 : t ≤ 0
        · simp [quinticStep', ht0]
        · push Not at ht0
          rw [show quinticStep' t = 30 * t ^ 2 - 60 * t ^ 3 + 30 * t ^ 4 by
            simp [quinticStep', not_le.mpr ht0, ht.2.le]]
          have habs : |t| = t := abs_of_pos ht0
          rw [habs]
          have hbound : |30 * t ^ 2 - 60 * t ^ 3 + 30 * t ^ 4| ≤ 120 * t ^ 2 := by
            rw [abs_le]
            constructor <;> nlinarith [ht.2, sq_nonneg t, pow_nonneg ht0.le 3]
          calc t⁻¹ * |30 * t ^ 2 - 60 * t ^ 3 + 30 * t ^ 4|
              ≤ t⁻¹ * (120 * t ^ 2) := mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr ht0.le)
            _ = 120 * t := by field_simp
      · have : Tendsto (fun t : ℝ => 120 * |t|) (𝓝[≠] 0) (𝓝 (120 * |(0 : ℝ)|)) :=
          (continuous_abs.const_mul 120).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        simpa using this
    · have h0gt : 0 < u := lt_of_le_of_ne (not_lt.mp h0) (Ne.symm h0e)
      by_cases h1 : u < 1
      · have hev : quinticStep' =ᶠ[𝓝 u] fun x => 30 * x ^ 2 - 60 * x ^ 3 + 30 * x ^ 4 := by
          filter_upwards [Ioo_mem_nhds h0gt h1] with x hx
          simp [quinticStep', not_le.mpr hx.1, hx.2.le]
        rw [show quinticStep'' u = 60 * u - 180 * u ^ 2 + 120 * u ^ 3 by
          simp [quinticStep'', not_le.mpr h0gt, h1.le]]
        have hd : HasDerivAt (fun x : ℝ => 30 * x ^ 2 - 60 * x ^ 3 + 30 * x ^ 4)
            (60 * u - 180 * u ^ 2 + 120 * u ^ 3) u := by
          have := (((hasDerivAt_pow 2 u).const_mul 30).sub
            ((hasDerivAt_pow 3 u).const_mul 60)).add ((hasDerivAt_pow 4 u).const_mul 30)
          convert this using 1; ring
        exact hd.congr_of_eventuallyEq hev
      · by_cases h1e : u = 1
        · subst h1e
          rw [show quinticStep'' 1 = 0 by simp [quinticStep'']; norm_num]
          rw [hasDerivAt_iff_tendsto_slope_zero]
          refine squeeze_zero_norm' (a := fun t => 120 * |t|) ?_ ?_
          · filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))] with t ht
            simp only [show quinticStep' 1 = 0 by simp [quinticStep']; norm_num, sub_zero, smul_eq_mul,
              Real.norm_eq_abs, abs_mul, abs_inv]
            by_cases ht0 : 0 ≤ t
            · rw [show quinticStep' (1 + t) = 0 by
                unfold quinticStep'; split_ifs with a b
                · rfl
                · have : t = 0 := by linarith
                  subst this; norm_num
                · rfl]
              simp
            · push Not at ht0
              have hxpos : 0 < 1 + t := by linarith [ht.1]
              have hxle1 : 1 + t ≤ 1 := by linarith
              rw [show quinticStep' (1 + t) = 30 * (1 + t) ^ 2 - 60 * (1 + t) ^ 3 + 30 * (1 + t) ^ 4 by
                simp [quinticStep', not_le.mpr hxpos, hxle1]]
              have hfac : 30 * (1 + t) ^ 2 - 60 * (1 + t) ^ 3 + 30 * (1 + t) ^ 4 =
                  t ^ 2 * (30 + 60 * t + 30 * t ^ 2) := by ring
              rw [hfac, abs_mul, abs_pow]
              have hpoly : |30 + 60 * t + 30 * t ^ 2| ≤ 120 := by
                rw [abs_le]
                constructor <;> nlinarith [ht.1, ht0]
              have htpos : 0 < |t| := abs_pos.mpr ht0.ne
              calc |t|⁻¹ * (|t| ^ 2 * |30 + 60 * t + 30 * t ^ 2|)
                  ≤ |t|⁻¹ * (|t| ^ 2 * 120) := by gcongr
                _ = 120 * |t| := by field_simp
          · have : Tendsto (fun t : ℝ => 120 * |t|) (𝓝[≠] 0) (𝓝 (120 * |(0 : ℝ)|)) :=
              (continuous_abs.const_mul 120).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
            simpa using this
        · have h1gt : 1 < u := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h1e)
          have hev : quinticStep' =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
            filter_upwards [eventually_gt_nhds h1gt] with x hx
            simp [quinticStep', not_le.mpr (lt_trans zero_lt_one hx), not_le.mpr hx]
          rw [show quinticStep'' u = 0 by simp [quinticStep'', not_le.mpr h0gt, not_le.mpr h1gt]]
          exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev

lemma quinticStep''_lipschitz (x y : ℝ) : |quinticStep'' y - quinticStep'' x| ≤ 60 * |y - x| := by
  let clamp : ℝ → ℝ := fun t => max 0 (min 1 t)
  have hcl_eq : ∀ t, quinticStep'' t = 60 * clamp t - 180 * clamp t ^ 2 + 120 * clamp t ^ 3 := by
    intro t
    unfold quinticStep'' clamp
    split_ifs with h1 h2
    · have : min 1 t = t := min_eq_right (by linarith)
      rw [this, max_eq_left h1]; norm_num
    · push Not at h1
      rw [min_eq_right h2, max_eq_right h1.le]
    · push Not at h2
      rw [min_eq_left h2.le, max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]; norm_num
  have hcl_lip : |clamp y - clamp x| ≤ |y - x| := by
    dsimp only [clamp]
    have hmin : |min 1 y - min 1 x| ≤ |y - x| := by
      rcases le_total 1 x with hx | hx <;> rcases le_total 1 y with hy | hy
      · simp [min_eq_left hx, min_eq_left hy]
      · rw [min_eq_left hx, min_eq_right hy, abs_le]
        constructor <;> linarith [le_abs_self (y - x), neg_abs_le (y - x)]
      · rw [min_eq_right hx, min_eq_left hy, abs_le]
        constructor <;> linarith [le_abs_self (y - x), neg_abs_le (y - x)]
      · simp [min_eq_right hx, min_eq_right hy]
    rw [max_comm 0 (min 1 y), max_comm 0 (min 1 x)]
    exact (abs_max_sub_max_le_abs _ _ _).trans hmin
  have hcl_mem : ∀ t, 0 ≤ clamp t ∧ clamp t ≤ 1 := fun t =>
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  rw [hcl_eq y, hcl_eq x]
  set a := clamp x; set b := clamp y
  obtain ⟨ha0, ha1⟩ := hcl_mem x
  obtain ⟨hb0, hb1⟩ := hcl_mem y
  have hfac : (60 * b - 180 * b ^ 2 + 120 * b ^ 3) - (60 * a - 180 * a ^ 2 + 120 * a ^ 3) =
      (b - a) * (60 - 180 * (a + b) + 120 * (a ^ 2 + a * b + b ^ 2)) := by ring
  rw [hfac, abs_mul]
  have hslope : |60 - 180 * (a + b) + 120 * (a ^ 2 + a * b + b ^ 2)| ≤ 60 := by
    rw [abs_le]
    constructor
    · nlinarith [sq_nonneg (a - 1 / 2 + (b - 1 / 2) / 2), sq_nonneg (b - 1 / 2)]
    · nlinarith [mul_nonneg ha0 (sub_nonneg.mpr ha1), mul_nonneg hb0 (sub_nonneg.mpr hb1),
        mul_nonneg ha0 (sub_nonneg.mpr hb1), mul_nonneg hb0 (sub_nonneg.mpr ha1)]
  calc |b - a| * |60 - 180 * (a + b) + 120 * (a ^ 2 + a * b + b ^ 2)|
      ≤ |b - a| * 60 := mul_le_mul_of_nonneg_left hslope (abs_nonneg _)
    _ = 60 * |b - a| := mul_comm _ _
    _ ≤ 60 * |y - x| := mul_le_mul_of_nonneg_left hcl_lip (by norm_num)

/-- General FTC helper: if `f` is `C^2` with `C3`-Lipschitz `f''`, then `f` satisfies the global
cubic Taylor remainder bound `|f(s+u) - (f(s) + f'(s)u + f''(s)u^2/2)| ≤ C3/6 * |u|^3`. -/
lemma cubic_taylor_of_lipschitz_second_deriv {f f' f'' : ℝ → ℝ} {C3 : ℝ}
    (hC3 : 0 ≤ C3)
    (hd1 : ∀ x, HasDerivAt f (f' x) x)
    (hd2 : ∀ x, HasDerivAt f' (f'' x) x)
    (hlip : ∀ x y, |f'' y - f'' x| ≤ C3 * |y - x|)
    (s u : ℝ) :
    |f (s + u) - (f s + f' s * u + f'' s * u ^ 2 / 2)| ≤ C3 / 6 * |u| ^ 3 := by
  let r : ℝ → ℝ := fun t => f (s + t) - (f s + f' s * t + f'' s * t ^ 2 / 2)
  let r' : ℝ → ℝ := fun t => f' (s + t) - (f' s + f'' s * t)
  have hdr : ∀ t, HasDerivAt r (r' t) t := fun t => by
    have h1 : HasDerivAt (fun x => f (s + x)) (f' (s + t)) t := by
      have hc := (hd1 (s + t)).comp t ((hasDerivAt_id t).const_add s)
      simpa only [Function.comp_def, mul_one] using hc
    have h2 : HasDerivAt (fun x => f s + f' s * x + f'' s * x ^ 2 / 2) (f' s + f'' s * t) t := by
      have ha : HasDerivAt (fun x : ℝ => f s + f' s * x) (0 + f' s * 1) t :=
        (hasDerivAt_const t (f s)).add ((hasDerivAt_id t).const_mul (f' s))
      have hb : HasDerivAt (fun x : ℝ => f'' s * x ^ 2 / 2) (f'' s * (2 * t ^ 1) / 2) t := by
        simpa using ((hasDerivAt_pow 2 t).const_mul (f'' s)).div_const 2
      have hab := ha.add hb
      convert hab using 1; ring
    exact h1.sub h2
  have hdr' : ∀ t, HasDerivAt r' (f'' (s + t) - f'' s) t := fun t => by
    have h1 : HasDerivAt (fun x => f' (s + x)) (f'' (s + t)) t := by
      have hc := (hd2 (s + t)).comp t ((hasDerivAt_id t).const_add s)
      simpa only [Function.comp_def, mul_one] using hc
    have h2 : HasDerivAt (fun x : ℝ => f' s + f'' s * x) (f'' s) t := by
      have hab : HasDerivAt (fun x : ℝ => f' s + f'' s * x) (0 + f'' s * 1) t :=
        (hasDerivAt_const t (f' s)).add ((hasDerivAt_id t).const_mul (f'' s))
      simpa only [zero_add, mul_one] using hab
    exact h1.sub h2
  have hcont_r'' : Continuous (fun t => f'' (s + t) - f'' s) := by
    have hcf'' : Continuous f'' := by
      refine Metric.continuous_iff.mpr fun x ε hε => ⟨ε / (C3 + 1), by positivity, fun y hy => ?_⟩
      rw [Real.dist_eq] at hy ⊢
      calc |f'' y - f'' x| ≤ C3 * |y - x| := hlip x y
        _ < C3 * (ε / (C3 + 1)) + ε / (C3 + 1) := by
            have h1 : C3 * |y - x| ≤ C3 * (ε / (C3 + 1)) :=
              mul_le_mul_of_nonneg_left hy.le hC3
            have h2 : 0 < ε / (C3 + 1) := by positivity
            linarith
        _ = ε := by field_simp
    exact (hcf''.comp (continuous_const.add continuous_id)).sub continuous_const
  have hr'_bound : ∀ t, |r' t| ≤ C3 / 2 * t ^ 2 := fun t => by
    have hftc : ∫ x in (0 : ℝ)..t, (f'' (s + x) - f'' s) = r' t - r' 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hdr' x)
        (hcont_r''.intervalIntegrable 0 t)
    have hr'0 : r' 0 = 0 := by simp [r']
    rw [hr'0, sub_zero] at hftc
    rw [← hftc]
    by_cases ht : 0 ≤ t
    · calc |∫ x in (0 : ℝ)..t, (f'' (s + x) - f'' s)|
          ≤ ∫ x in (0 : ℝ)..t, |f'' (s + x) - f'' s| := by
            simpa [Real.norm_eq_abs] using
              intervalIntegral.norm_integral_le_integral_norm (f := fun x => f'' (s + x) - f'' s) ht
        _ ≤ ∫ x in (0 : ℝ)..t, (C3 * x) := by
            refine intervalIntegral.integral_mono_on ht (hcont_r''.abs.intervalIntegrable _ _)
              ((continuous_id.const_mul C3).intervalIntegrable _ _) fun x hx => ?_
            have := hlip s (s + x)
            simpa [add_sub_cancel_left, abs_of_nonneg hx.1] using this
        _ = C3 / 2 * t ^ 2 := by
            rw [intervalIntegral.integral_const_mul, integral_id]; ring
    · push Not at ht
      rw [intervalIntegral.integral_symm, abs_neg]
      calc |∫ x in t..(0 : ℝ), (f'' (s + x) - f'' s)|
          ≤ ∫ x in t..(0 : ℝ), |f'' (s + x) - f'' s| := by
            simpa [Real.norm_eq_abs] using
              intervalIntegral.norm_integral_le_integral_norm (f := fun x => f'' (s + x) - f'' s) ht.le
        _ ≤ ∫ x in t..(0 : ℝ), (C3 * (-x)) := by
            refine intervalIntegral.integral_mono_on ht.le (hcont_r''.abs.intervalIntegrable _ _)
              ((continuous_id.neg.const_mul C3).intervalIntegrable _ _) fun x hx => ?_
            have := hlip s (s + x)
            simpa [add_sub_cancel_left, abs_of_nonpos hx.2] using this
        _ = C3 / 2 * t ^ 2 := by
            rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_neg, integral_id]; ring
  have hcont_r' : Continuous r' := continuous_iff_continuousAt.mpr fun t => (hdr' t).continuousAt
  have hftc2 : ∫ x in (0 : ℝ)..u, r' x = r u - r 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hdr x)
      (hcont_r'.intervalIntegrable 0 u)
  have hr0 : r 0 = 0 := by simp [r]
  rw [hr0, sub_zero] at hftc2
  change |r u| ≤ C3 / 6 * |u| ^ 3
  rw [← hftc2]
  by_cases hu : 0 ≤ u
  · calc |∫ x in (0 : ℝ)..u, r' x|
        ≤ ∫ x in (0 : ℝ)..u, |r' x| := by
          simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm (f := r') hu
      _ ≤ ∫ x in (0 : ℝ)..u, (C3 / 2 * x ^ 2) := by
          refine intervalIntegral.integral_mono_on hu (hcont_r'.abs.intervalIntegrable _ _)
            (((continuous_pow 2).const_mul _).intervalIntegrable _ _) fun x _ => hr'_bound x
      _ = C3 / 6 * |u| ^ 3 := by
          rw [intervalIntegral.integral_const_mul, integral_pow, abs_of_nonneg hu]; ring
  · push Not at hu
    rw [intervalIntegral.integral_symm, abs_neg]
    calc |∫ x in u..(0 : ℝ), r' x|
        ≤ ∫ x in u..(0 : ℝ), |r' x| := by
          simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm (f := r') hu.le
      _ ≤ ∫ x in u..(0 : ℝ), (C3 / 2 * x ^ 2) := by
          refine intervalIntegral.integral_mono_on hu.le (hcont_r'.abs.intervalIntegrable _ _)
            (((continuous_pow 2).const_mul _).intervalIntegrable _ _) fun x _ => hr'_bound x
      _ = C3 / 6 * |u| ^ 3 := by
          rw [intervalIntegral.integral_const_mul, integral_pow, abs_of_neg hu]; ring

lemma hasCubicTaylor_quinticStep : HasCubicTaylor quinticStep quinticStep' quinticStep'' 60 where
  nonneg_C3 := by norm_num
  cont_f := continuous_iff_continuousAt.mpr fun u => (hasDerivAt_quinticStep u).continuousAt
  cont_f' := continuous_iff_continuousAt.mpr fun u => (hasDerivAt_quinticStep' u).continuousAt
  cont_f'' := by
    refine Metric.continuous_iff.mpr fun x ε hε => ⟨ε / 61, by positivity, fun y hy => ?_⟩
    rw [Real.dist_eq] at hy ⊢
    calc |quinticStep'' y - quinticStep'' x| ≤ 60 * |y - x| := quinticStep''_lipschitz x y
      _ < 60 * (ε / 61) := by linarith
      _ ≤ ε := by linarith
  bdd_f := ⟨1, fun x => abs_le.mpr ⟨by linarith [quinticStep_nonneg x], quinticStep_le_one x⟩⟩
  bdd_f' := ⟨120, fun x => by
    unfold quinticStep'
    split_ifs with h1 h2
    · norm_num
    · push Not at h1
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg x, pow_nonneg h1.le 3, pow_nonneg h1.le 4]
    · norm_num⟩
  bdd_f'' := ⟨60, fun x => by
    have := quinticStep''_lipschitz 0 x
    rw [show quinticStep'' 0 = 0 by simp [quinticStep''], sub_zero, sub_zero] at this
    by_cases hx : |x| ≤ 1
    · linarith
    · unfold quinticStep''
      split_ifs with h1 h2
      · norm_num
      · exfalso; push Not at h1 hx; rw [abs_of_pos h1] at hx; linarith
      · norm_num⟩
  taylor := cubic_taylor_of_lipschitz_second_deriv (by norm_num)
    hasDerivAt_quinticStep hasDerivAt_quinticStep' quinticStep''_lipschitz

lemma HasCubicTaylor.comp_affine {f f' f'' : ℝ → ℝ} {C3 : ℝ}
    (h : HasCubicTaylor f f' f'' C3) (a b : ℝ) :
    HasCubicTaylor (fun x => f (a * x + b)) (fun x => a * f' (a * x + b))
      (fun x => a ^ 2 * f'' (a * x + b)) (|a| ^ 3 * C3) where
  nonneg_C3 := mul_nonneg (pow_nonneg (abs_nonneg a) 3) h.nonneg_C3
  cont_f := h.cont_f.comp ((continuous_id.const_mul a).add continuous_const)
  cont_f' := (h.cont_f'.comp ((continuous_id.const_mul a).add continuous_const)).const_mul a
  cont_f'' := (h.cont_f''.comp ((continuous_id.const_mul a).add continuous_const)).const_mul (a ^ 2)
  bdd_f := by obtain ⟨M, hM⟩ := h.bdd_f; exact ⟨M, fun x => hM _⟩
  bdd_f' := by
    obtain ⟨M, hM⟩ := h.bdd_f'
    exact ⟨|a| * max M 0, fun x => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((hM _).trans (le_max_left _ _)) (abs_nonneg _)⟩
  bdd_f'' := by
    obtain ⟨M, hM⟩ := h.bdd_f''
    exact ⟨a ^ 2 * max M 0, fun x => by
      rw [abs_mul, abs_of_nonneg (sq_nonneg a)]
      exact mul_le_mul_of_nonneg_left ((hM _).trans (le_max_left _ _)) (sq_nonneg _)⟩
  taylor := fun s u => by
    have ht := h.taylor (a * s + b) (a * u)
    have h1 : a * (s + u) + b = (a * s + b) + a * u := by ring
    have h2 : f (a * s + b + a * u) -
        (f (a * s + b) + a * f' (a * s + b) * u + a ^ 2 * f'' (a * s + b) * u ^ 2 / 2) =
        f (a * s + b + a * u) -
        (f (a * s + b) + f' (a * s + b) * (a * u) + f'' (a * s + b) * (a * u) ^ 2 / 2) := by ring
    rw [h1, h2]
    calc |f (a * s + b + a * u) - (f (a * s + b) + f' (a * s + b) * (a * u) +
            f'' (a * s + b) * (a * u) ^ 2 / 2)|
        ≤ C3 / 6 * |a * u| ^ 3 := ht
      _ = |a| ^ 3 * C3 / 6 * |u| ^ 3 := by rw [abs_mul, mul_pow]; ring

lemma HasCubicTaylor.const_sub {f f' f'' : ℝ → ℝ} {C3 : ℝ}
    (h : HasCubicTaylor f f' f'' C3) (c : ℝ) :
    HasCubicTaylor (fun x => c - f x) (fun x => -f' x) (fun x => -f'' x) C3 where
  nonneg_C3 := h.nonneg_C3
  cont_f := continuous_const.sub h.cont_f
  cont_f' := h.cont_f'.neg
  cont_f'' := h.cont_f''.neg
  bdd_f := by
    obtain ⟨M, hM⟩ := h.bdd_f
    exact ⟨|c| + max M 0, fun x =>
      (abs_sub c (f x)).trans (add_le_add (le_refl |c|) ((hM x).trans (le_max_left _ _)))⟩
  bdd_f' := by obtain ⟨M, hM⟩ := h.bdd_f'; exact ⟨M, fun x => by simpa using hM x⟩
  bdd_f'' := by obtain ⟨M, hM⟩ := h.bdd_f''; exact ⟨M, fun x => by simpa using hM x⟩
  taylor := fun s u => by
    have : c - f (s + u) - (c - f s + -f' s * u + -f'' s * u ^ 2 / 2) =
        -(f (s + u) - (f s + f' s * u + f'' s * u ^ 2 / 2)) := by ring
    rw [this, abs_neg]
    exact h.taylor s u

lemma HasCubicTaylor.sub {f f' f'' g g' g'' : ℝ → ℝ} {C1 C2 : ℝ}
    (hf : HasCubicTaylor f f' f'' C1) (hg : HasCubicTaylor g g' g'' C2) :
    HasCubicTaylor (fun x => f x - g x) (fun x => f' x - g' x) (fun x => f'' x - g'' x) (C1 + C2) where
  nonneg_C3 := add_nonneg hf.nonneg_C3 hg.nonneg_C3
  cont_f := hf.cont_f.sub hg.cont_f
  cont_f' := hf.cont_f'.sub hg.cont_f'
  cont_f'' := hf.cont_f''.sub hg.cont_f''
  bdd_f := by
    obtain ⟨M1, h1⟩ := hf.bdd_f; obtain ⟨M2, h2⟩ := hg.bdd_f
    exact ⟨M1 + M2, fun x => (abs_sub _ _).trans (add_le_add (h1 x) (h2 x))⟩
  bdd_f' := by
    obtain ⟨M1, h1⟩ := hf.bdd_f'; obtain ⟨M2, h2⟩ := hg.bdd_f'
    exact ⟨M1 + M2, fun x => (abs_sub _ _).trans (add_le_add (h1 x) (h2 x))⟩
  bdd_f'' := by
    obtain ⟨M1, h1⟩ := hf.bdd_f''; obtain ⟨M2, h2⟩ := hg.bdd_f''
    exact ⟨M1 + M2, fun x => (abs_sub _ _).trans (add_le_add (h1 x) (h2 x))⟩
  taylor := fun s u => by
    have : f (s + u) - g (s + u) - (f s - g s + (f' s - g' s) * u + (f'' s - g'' s) * u ^ 2 / 2) =
        (f (s + u) - (f s + f' s * u + f'' s * u ^ 2 / 2)) -
        (g (s + u) - (g s + g' s * u + g'' s * u ^ 2 / 2)) := by ring
    rw [this]
    calc _ ≤ |f (s + u) - (f s + f' s * u + f'' s * u ^ 2 / 2)| +
              |g (s + u) - (g s + g' s * u + g'' s * u ^ 2 / 2)| := abs_sub _ _
      _ ≤ C1 / 6 * |u| ^ 3 + C2 / 6 * |u| ^ 3 := add_le_add (hf.taylor s u) (hg.taylor s u)
      _ = (C1 + C2) / 6 * |u| ^ 3 := by ring

/-- Smooth upper bump `≥ 1_{[-r, r]}` supported in `[-(r + η), r + η]`. -/
def bumpUpper (r η x : ℝ) : ℝ :=
  quinticStep (η⁻¹ * x + (r + η) * η⁻¹) - quinticStep (η⁻¹ * x - r * η⁻¹)

/-- Smooth lower left step `≤ 1_{(-∞, -r]}` equal to `1` on `(-∞, -(r + η)]`. -/
def stepLeftLower (r η x : ℝ) : ℝ :=
  1 - quinticStep (η⁻¹ * x + (r + η) * η⁻¹)

/-- Smooth lower right step `≤ 1_{(r, ∞)}` equal to `1` on `[r + η, ∞)`. -/
def stepRightLower (r η x : ℝ) : ℝ :=
  quinticStep (η⁻¹ * x - r * η⁻¹)

lemma bumpUpper_hasCubicTaylor (r η : ℝ) :
    ∃ b' b'', HasCubicTaylor (bumpUpper r η) b' b'' (|η⁻¹| ^ 3 * 60 + |η⁻¹| ^ 3 * 60) := by
  have h1 := hasCubicTaylor_quinticStep.comp_affine η⁻¹ ((r + η) * η⁻¹)
  have h2 := hasCubicTaylor_quinticStep.comp_affine η⁻¹ (-(r * η⁻¹))
  have hsub := h1.sub h2
  have hfun : (fun x => quinticStep (η⁻¹ * x + (r + η) * η⁻¹) - quinticStep (η⁻¹ * x + -(r * η⁻¹))) =
      bumpUpper r η := by
    ext x; simp [bumpUpper, sub_eq_add_neg]
  rw [← hfun]
  exact ⟨_, _, hsub⟩

lemma stepLeftLower_hasCubicTaylor (r η : ℝ) :
    ∃ s' s'', HasCubicTaylor (stepLeftLower r η) s' s'' (|η⁻¹| ^ 3 * 60) :=
  ⟨_, _, (hasCubicTaylor_quinticStep.comp_affine η⁻¹ ((r + η) * η⁻¹)).const_sub 1⟩

lemma stepRightLower_hasCubicTaylor (r η : ℝ) :
    ∃ s' s'', HasCubicTaylor (stepRightLower r η) s' s'' (|η⁻¹| ^ 3 * 60) := by
  have h2 := hasCubicTaylor_quinticStep.comp_affine η⁻¹ (-(r * η⁻¹))
  have hfun : (fun x => quinticStep (η⁻¹ * x + -(r * η⁻¹))) = stepRightLower r η := by
    ext x; simp [stepRightLower, sub_eq_add_neg]
  rw [← hfun]
  exact ⟨_, _, h2⟩

lemma bumpUpper_nonneg {r η : ℝ} (hr : 0 ≤ r) (hη : 0 < η) (x : ℝ) : 0 ≤ bumpUpper r η x := by
  unfold bumpUpper
  have hle : η⁻¹ * x - r * η⁻¹ ≤ η⁻¹ * x + (r + η) * η⁻¹ := by
    have : 0 < η⁻¹ := inv_pos.mpr hη
    nlinarith
  have hmono : Monotone quinticStep := by
    refine monotone_of_deriv_nonneg (fun u => (hasDerivAt_quinticStep u).differentiableAt) fun u => ?_
    rw [(hasDerivAt_quinticStep u).deriv]
    unfold quinticStep'
    split_ifs with h1 h2
    · exact le_refl 0
    · push Not at h1
      have : 30 * u ^ 2 - 60 * u ^ 3 + 30 * u ^ 4 = 30 * u ^ 2 * (1 - u) ^ 2 := by ring
      rw [this]; positivity
    · exact le_refl 0
  linarith [hmono hle]

lemma bumpUpper_le_one (r η x : ℝ) : bumpUpper r η x ≤ 1 := by
  unfold bumpUpper
  linarith [quinticStep_le_one (η⁻¹ * x + (r + η) * η⁻¹), quinticStep_nonneg (η⁻¹ * x - r * η⁻¹)]

lemma indicator_le_bumpUpper {r η : ℝ} (hr : 0 ≤ r) (hη : 0 < η) (x : ℝ) :
    (Set.Icc (-r) r).indicator (fun _ => (1 : ℝ)) x ≤ bumpUpper r η x := by
  by_cases hx : x ∈ Set.Icc (-r) r
  · rw [Set.indicator_of_mem hx]
    unfold bumpUpper
    have h1 : 1 ≤ η⁻¹ * x + (r + η) * η⁻¹ := by
      have : η⁻¹ * x + (r + η) * η⁻¹ = (x + r + η) / η := by field_simp; ring
      rw [this, one_le_div hη]; linarith [hx.1]
    have h2 : η⁻¹ * x - r * η⁻¹ ≤ 0 := by
      have : η⁻¹ * x - r * η⁻¹ = (x - r) / η := by field_simp
      rw [this, div_nonpos_iff]; right; exact ⟨by linarith [hx.2], hη.le⟩
    rw [quinticStep_of_one_le h1, quinticStep_of_le_zero h2, sub_zero]
  · rw [Set.indicator_of_notMem hx]
    exact bumpUpper_nonneg hr hη x

lemma bumpUpper_le_indicator {r η : ℝ} (hr : 0 ≤ r) (hη : 0 < η) (x : ℝ) :
    bumpUpper r η x ≤ (Set.Icc (-(r + η)) (r + η)).indicator (fun _ => (1 : ℝ)) x := by
  by_cases hx : x ∈ Set.Icc (-(r + η)) (r + η)
  · rw [Set.indicator_of_mem hx]
    exact bumpUpper_le_one r η x
  · rw [Set.indicator_of_notMem hx]
    unfold bumpUpper
    simp only [Set.mem_Icc, not_and_or, not_le] at hx
    rcases hx with hlt | hgt
    · have h1 : η⁻¹ * x + (r + η) * η⁻¹ ≤ 0 := by
        have : η⁻¹ * x + (r + η) * η⁻¹ = (x + r + η) / η := by field_simp; ring
        rw [this, div_nonpos_iff]; right; exact ⟨by linarith, hη.le⟩
      have h2 : η⁻¹ * x - r * η⁻¹ ≤ 0 := by
        have : η⁻¹ * x - r * η⁻¹ = (x - r) / η := by field_simp
        rw [this, div_nonpos_iff]; right; exact ⟨by linarith, hη.le⟩
      rw [quinticStep_of_le_zero h1, quinticStep_of_le_zero h2, sub_self]
    · have h1 : 1 ≤ η⁻¹ * x + (r + η) * η⁻¹ := by
        have : η⁻¹ * x + (r + η) * η⁻¹ = (x + r + η) / η := by field_simp; ring
        rw [this, one_le_div hη]; linarith
      have h2 : 1 ≤ η⁻¹ * x - r * η⁻¹ := by
        have : η⁻¹ * x - r * η⁻¹ = (x - r) / η := by field_simp
        rw [this, one_le_div hη]; linarith
      rw [quinticStep_of_one_le h1, quinticStep_of_one_le h2, sub_self]

lemma stepLeftLower_le_indicator {r η : ℝ} (hη : 0 < η) (x : ℝ) :
    stepLeftLower r η x ≤ (Set.Iic (-r)).indicator (fun _ => (1 : ℝ)) x := by
  unfold stepLeftLower
  by_cases hx : x ∈ Set.Iic (-r)
  · rw [Set.indicator_of_mem hx]
    linarith [quinticStep_nonneg (η⁻¹ * x + (r + η) * η⁻¹)]
  · rw [Set.indicator_of_notMem hx]
    have hgt : -r < x := by simpa [Set.mem_Iic] using hx
    have h1 : 1 ≤ η⁻¹ * x + (r + η) * η⁻¹ := by
      have : η⁻¹ * x + (r + η) * η⁻¹ = (x + r + η) / η := by field_simp; ring
      rw [this, one_le_div hη]; linarith
    rw [quinticStep_of_one_le h1, sub_self]

lemma indicator_le_stepLeftLower {r η : ℝ} (hη : 0 < η) (x : ℝ) :
    (Set.Iic (-(r + η))).indicator (fun _ => (1 : ℝ)) x ≤ stepLeftLower r η x := by
  unfold stepLeftLower
  by_cases hx : x ∈ Set.Iic (-(r + η))
  · rw [Set.indicator_of_mem hx]
    have hle : x ≤ -(r + η) := hx
    have h0 : η⁻¹ * x + (r + η) * η⁻¹ ≤ 0 := by
      have : η⁻¹ * x + (r + η) * η⁻¹ = (x + r + η) / η := by field_simp; ring
      rw [this, div_nonpos_iff]; right; exact ⟨by linarith, hη.le⟩
    rw [quinticStep_of_le_zero h0, sub_zero]
  · rw [Set.indicator_of_notMem hx]
    linarith [quinticStep_le_one (η⁻¹ * x + (r + η) * η⁻¹)]

lemma stepRightLower_le_indicator {r η : ℝ} (hη : 0 < η) (x : ℝ) :
    stepRightLower r η x ≤ (Set.Ioi r).indicator (fun _ => (1 : ℝ)) x := by
  unfold stepRightLower
  by_cases hx : x ∈ Set.Ioi r
  · rw [Set.indicator_of_mem hx]
    exact quinticStep_le_one _
  · rw [Set.indicator_of_notMem hx]
    have hle : x ≤ r := by simpa [Set.mem_Ioi] using hx
    have h0 : η⁻¹ * x - r * η⁻¹ ≤ 0 := by
      have : η⁻¹ * x - r * η⁻¹ = (x - r) / η := by field_simp
      rw [this, div_nonpos_iff]; right; exact ⟨by linarith, hη.le⟩
    rw [quinticStep_of_le_zero h0]

lemma indicator_le_stepRightLower {r η : ℝ} (hη : 0 < η) (x : ℝ) :
    (Set.Ici (r + η)).indicator (fun _ => (1 : ℝ)) x ≤ stepRightLower r η x := by
  unfold stepRightLower
  by_cases hx : x ∈ Set.Ici (r + η)
  · rw [Set.indicator_of_mem hx]
    have hge : r + η ≤ x := hx
    have h1 : 1 ≤ η⁻¹ * x - r * η⁻¹ := by
      have : η⁻¹ * x - r * η⁻¹ = (x - r) / η := by field_simp
      rw [this, one_le_div hη]; linarith
    rw [quinticStep_of_one_le h1]
  · rw [Set.indicator_of_notMem hx]
    exact quinticStep_nonneg _

/-! ### 5. Elementary Gaussian Density Bounds for `gaussianReal 0 1` -/

lemma gaussianPDFReal_std_le (x : ℝ) :
    gaussianPDFReal 0 1 x ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
  unfold gaussianPDFReal
  simp only [NNReal.coe_one, mul_one, sub_zero]
  have hexp : Real.exp (-(x ^ 2) / 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [sq_nonneg x]
  calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2)
      ≤ (Real.sqrt (2 * Real.pi))⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr (Real.sqrt_nonneg _))
    _ = (Real.sqrt (2 * Real.pi))⁻¹ := mul_one _

lemma gaussianReal_std_Icc_le (a b : ℝ) (hab : a ≤ b) :
    ((gaussianReal 0 1) (Set.Icc a b)).toReal ≤ (b - a) / Real.sqrt (2 * Real.pi) := by
  rw [gaussianReal_apply_eq_integral 0 (by norm_num : (1 : ℝ≥0) ≠ 0)]
  have hle : ∫ x in Set.Icc a b, gaussianPDFReal 0 1 x ≤
      ∫ _x in Set.Icc a b, (Real.sqrt (2 * Real.pi))⁻¹ := by
    refine setIntegral_mono_on ?_ (integrableOn_const (by simp)) measurableSet_Icc
      (fun x _ => gaussianPDFReal_std_le x)
    exact (integrable_gaussianPDFReal 0 1).integrableOn
  calc (ENNReal.ofReal (∫ x in Set.Icc a b, gaussianPDFReal 0 1 x)).toReal
      = ∫ x in Set.Icc a b, gaussianPDFReal 0 1 x :=
        ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc fun x _ => gaussianPDFReal_nonneg _ _ _)
    _ ≤ ∫ _x in Set.Icc a b, (Real.sqrt (2 * Real.pi))⁻¹ := hle
    _ = (b - a) / Real.sqrt (2 * Real.pi) := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hab, div_eq_mul_inv]

lemma gaussianReal_std_Iic_zero : ((gaussianReal 0 1) (Set.Iic 0)).toReal = 1 / 2 := by
  have hneg : (gaussianReal 0 1) (Set.Ici 0) = (gaussianReal 0 1) (Set.Iic 0) := by
    have hm := gaussianReal_map_neg (μ := 0) (v := 1)
    rw [neg_zero] at hm
    conv_lhs => rw [← hm]
    rw [Measure.map_apply measurable_neg measurableSet_Ici]
    congr 1; ext x; simp
  have hzero : (gaussianReal 0 1) ({0} : Set ℝ) = 0 := by
    rw [gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : ℝ≥0) ≠ 0)]
    simp
  have hunion : (Set.Iic (0 : ℝ)) ∪ (Set.Ici (0 : ℝ)) = Set.univ := by
    ext x; simp
  have hinter : (Set.Iic (0 : ℝ)) ∩ (Set.Ici (0 : ℝ)) = {0} := by
    ext x; simp [le_antisymm_iff]
  have hadd := measure_union_add_inter (μ := gaussianReal 0 1) (s := Set.Iic 0) (t := Set.Ici 0)
    measurableSet_Ici
  rw [hunion, hinter, hzero, add_zero, hneg, measure_univ] at hadd
  have h2 : (2 : ℝ) * ((gaussianReal 0 1) (Set.Iic 0)).toReal = 1 := by
    have := congr_arg ENNReal.toReal hadd
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at this
    linarith
  linarith

lemma gaussianReal_std_Iic_neg_ge (r : ℝ) (hr : 0 ≤ r) :
    1 / 2 - r / Real.sqrt (2 * Real.pi) ≤ ((gaussianReal 0 1) (Set.Iic (-r))).toReal := by
  have hsub : Set.Iic (0 : ℝ) ⊆ Set.Iic (-r) ∪ Set.Icc (-r) 0 := by
    intro x hx
    by_cases hxr : x ≤ -r
    · exact Or.inl hxr
    · exact Or.inr ⟨le_of_not_ge hxr, hx⟩
  have hle : (gaussianReal 0 1) (Set.Iic 0) ≤
      (gaussianReal 0 1) (Set.Iic (-r)) + (gaussianReal 0 1) (Set.Icc (-r) 0) :=
    (measure_mono hsub).trans (measure_union_le _ _)
  have htoR := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) hle
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), gaussianReal_std_Iic_zero] at htoR
  have hcc := gaussianReal_std_Icc_le (-r) 0 (by linarith)
  simp only [sub_neg_eq_add, zero_add] at hcc
  linarith

lemma gaussianReal_std_Ici_ge (r : ℝ) (hr : 0 ≤ r) :
    1 / 2 - r / Real.sqrt (2 * Real.pi) ≤ ((gaussianReal 0 1) (Set.Ici r)).toReal := by
  have hneg : (gaussianReal 0 1) (Set.Ici r) = (gaussianReal 0 1) (Set.Iic (-r)) := by
    have hm := gaussianReal_map_neg (μ := 0) (v := 1)
    rw [neg_zero] at hm
    conv_lhs => rw [← hm]
    rw [Measure.map_apply measurable_neg measurableSet_Ici]
    congr 1; ext x; simp
  rw [hneg]
  exact gaussianReal_std_Iic_neg_ge r hr

end Optim.KLS
