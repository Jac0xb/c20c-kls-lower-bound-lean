module

public import C20c.Defs
public import C20c.Lifting
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.ExpDecay
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Explicit Witnesses for the KLS Constant (`C_20c`)

Proves the three theorems of `Challenge.lean`:
1. `unifIso1_admissible_and_nondegenerate`: the 1D isotropic uniform measure on `(-√3, √3)` is
   log-concave, isotropic, and satisfies `invCheegerConst unifIso1 ≤ √3 < ⊤`.
2. `klsConstant_ge_sqrt_two_pi`: `√(2π) ≤ klsConstant`, via product measures of the shifted
   standard exponential law `Exp(1) - 1` and truncated exponential test functions
   `h_{α, K}(x) = exp (α * psiK K (x + 1))`.
3. `klsConstantSym_ge_sqrt_pi`: `√π ≤ klsConstantSym`, via product measures of the isotropic
   Laplace law `(1 / √2) exp (-√2 |x|)` and truncated odd hyperbolic sine test functions
   `h_{α, K}(x) = sinh (α * psiOdd K x)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace Optim.KLS

/-! ### 1. Product-Measure Admissibility Lifting (`prodMeasureEuclid`) -/

/-- Product-of-densities Tonelli identity on `Fin n → ℝ` for `ℝ≥0∞`-valued measurable functions. -/
lemma lintegral_pi_prod_eq_prod :
    ∀ (n : ℕ) (g : Fin n → ℝ → ℝ≥0∞), (∀ i, Measurable (g i)) →
      ∫⁻ x : Fin n → ℝ, ∏ i : Fin n, g i (x i) ∂(Measure.pi fun _ : Fin n => (volume : Measure ℝ)) =
        ∏ i : Fin n, ∫⁻ y : ℝ, g i y ∂volume
  | 0, _, _ => by simp
  | k + 1, g, hg => by
    have hmp := (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).symm
    have hcomp :
        ∫⁻ x : Fin (k + 1) → ℝ, ∏ i : Fin (k + 1), g i (x i)
          ∂(Measure.pi fun _ : Fin (k + 1) => (volume : Measure ℝ)) =
        ∫⁻ p : ℝ × (Fin k → ℝ), g 0 p.1 * ∏ j : Fin k, g j.succ (p.2 j)
          ∂((volume : Measure ℝ).prod (Measure.pi fun _ : Fin k => (volume : Measure ℝ))) := by
      change ∫⁻ x : Fin (k + 1) → ℝ, ∏ i : Fin (k + 1), g i (x i) ∂volume = _
      rw [← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
      congr 1; ext ⟨y, z⟩
      simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk,
        Fin.prod_univ_succ, Fin.insertNth_zero, Fin.cons_zero, Fin.cons_succ, cast_eq]
    have hmeas_prod : Measurable (fun p : ℝ × (Fin k → ℝ) =>
        g 0 p.1 * ∏ j : Fin k, g j.succ (p.2 j)) :=
      ((hg 0).comp measurable_fst).mul
        (Finset.measurable_prod _ fun j _ => (hg j.succ).comp ((measurable_pi_apply j).comp measurable_snd))
    have hmeas_tail : Measurable (fun z : Fin k → ℝ => ∏ j : Fin k, g j.succ (z j)) :=
      Finset.measurable_prod _ fun j _ => (hg j.succ).comp (measurable_pi_apply j)
    rw [hcomp, lintegral_prod _ hmeas_prod.aemeasurable]
    simp_rw [lintegral_const_mul _ hmeas_tail]
    rw [lintegral_mul_const _ (hg 0), lintegral_pi_prod_eq_prod k (fun j => g j.succ) (fun j => hg j.succ),
      Fin.prod_univ_succ]

/-- `Measure.pi` of `n` identical 1D density measures has the product density w.r.t. `volume`. -/
lemma measure_pi_withDensity_eq {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    [IsProbabilityMeasure (volume.withDensity f)] (n : ℕ) :
    Measure.pi (fun _ : Fin n => volume.withDensity f) =
      (Measure.pi fun _ : Fin n => (volume : Measure ℝ)).withDensity (fun x => ∏ i : Fin n, f (x i)) := by
  refine Measure.pi_eq fun s hs => ?_
  have hmeas_pi : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  symm
  rw [withDensity_apply _ hmeas_pi, ← lintegral_indicator hmeas_pi]
  have hind : (Set.univ.pi s).indicator (fun x : Fin n → ℝ => ∏ i : Fin n, f (x i)) =
      fun x : Fin n → ℝ => ∏ i : Fin n, (s i).indicator f (x i) := by
    ext x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      refine Finset.prod_congr rfl fun i _ => ?_
      exact (Set.indicator_of_mem (hx i trivial) f).symm
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_univ_pi, not_forall] at hx
      obtain ⟨i, hi⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi f)).symm
  rw [hind, lintegral_pi_prod_eq_prod n (fun i => (s i).indicator f) (fun i => hf.indicator (hs i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [lintegral_indicator (hs i), ← withDensity_apply _ (hs i)]

/-- Pushing forward a density measure on `Fin n → ℝ` via `toLp 2` gives the density measure
on `EuclideanSpace ℝ (Fin n)`. -/
lemma map_toLp_withDensity (n : ℕ) (g : (Fin n → ℝ) → ℝ≥0∞) :
    ((Measure.pi fun _ : Fin n => (volume : Measure ℝ)).withDensity g).map
        (MeasurableEquiv.toLp 2 (Fin n → ℝ)) =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).withDensity
        (fun x => g (WithLp.ofLp x)) := by
  let toE := MeasurableEquiv.toLp 2 (Fin n → ℝ)
  have hvp : MeasurePreserving toE (Measure.pi fun _ : Fin n => (volume : Measure ℝ))
      (volume : Measure (EuclideanSpace ℝ (Fin n))) := PiLp.volume_preserving_toLp (Fin n)
  ext s hs
  rw [Measure.map_apply toE.measurable hs, withDensity_apply _ (hs.preimage toE.measurable),
    withDensity_apply _ hs]
  have h1 : ∫⁻ y in s, g (WithLp.ofLp y) ∂volume =
      ∫⁻ x in toE ⁻¹' s, g (WithLp.ofLp (toE x)) ∂(Measure.pi fun _ : Fin n => (volume : Measure ℝ)) :=
    (hvp.setLIntegral_comp_preimage_emb toE.measurableEmbedding (fun y => g (WithLp.ofLp y)) s).symm
  rw [h1]
  rfl

/-- General log-concavity lifting for `prodMeasureEuclid`. -/
lemma isLogConcave_prodMeasureEuclid {S1 : Set ℝ} {V1 : ℝ → ℝ}
    (hS1_meas : MeasurableSet S1) (hS1_conv : Convex ℝ S1)
    (hV1_meas : Measurable V1) (hV1_conv : ConvexOn ℝ S1 V1)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν = volume.withDensity (fun x => S1.indicator (fun y => ENNReal.ofReal (Real.exp (-V1 y))) x))
    (n : ℕ) :
    IsLogConcave (prodMeasureEuclid ν n) := by
  refine ⟨isProbabilityMeasure_prodMeasureEuclid ν n, ?_⟩
  let S_n : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i : Fin n, x i ∈ S1}
  let V_n : EuclideanSpace ℝ (Fin n) → ℝ := fun x => ∑ i : Fin n, V1 (x i)
  have hSn_meas : MeasurableSet S_n := by
    have : S_n = ⋂ i : Fin n, (fun x : EuclideanSpace ℝ (Fin n) => x i) ⁻¹' S1 := by
      ext x; simp [S_n]
    rw [this]
    exact MeasurableSet.iInter fun i => hS1_meas.preimage (PiLp.continuous_apply 2 _ i).measurable
  have hSn_conv : Convex ℝ S_n := by
    intro x hx y hy a b ha hb hab i
    exact hS1_conv (hx i) (hy i) ha hb hab
  have hVn_meas : Measurable V_n :=
    Finset.measurable_sum _ fun i _ => hV1_meas.comp (PiLp.continuous_apply 2 _ i).measurable
  have hVn_conv : ConvexOn ℝ S_n V_n := by
    refine ⟨hSn_conv, fun x hx y hy a b ha hb hab => ?_⟩
    dsimp only [V_n]
    calc ∑ i : Fin n, V1 ((a • x + b • y) i)
        = ∑ i : Fin n, V1 (a * x i + b * y i) := rfl
      _ ≤ ∑ i : Fin n, (a * V1 (x i) + b * V1 (y i)) :=
          Finset.sum_le_sum fun i _ => hV1_conv.2 (hx i) (hy i) ha hb hab
      _ = a * ∑ i : Fin n, V1 (x i) + b * ∑ i : Fin n, V1 (y i) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  refine ⟨S_n, V_n, hSn_meas, hSn_conv, hVn_meas, hVn_conv, ?_⟩
  let f1 : ℝ → ℝ≥0∞ := fun x => S1.indicator (fun y => ENNReal.ofReal (Real.exp (-V1 y))) x
  have hf1_meas : Measurable f1 :=
    (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp hV1_meas.neg)).indicator hS1_meas
  have hprob_f1 : IsProbabilityMeasure (volume.withDensity f1) := by rwa [← hν]
  unfold prodMeasureEuclid
  rw [hν, measure_pi_withDensity_eq hf1_meas n, map_toLp_withDensity n]
  congr 1; ext x
  by_cases hx : x ∈ S_n
  · rw [Set.indicator_of_mem hx]
    have hprod : ∏ i : Fin n, f1 (WithLp.ofLp x i) =
        ∏ i : Fin n, ENNReal.ofReal (Real.exp (-V1 (x i))) :=
      Finset.prod_congr rfl fun i _ => Set.indicator_of_mem (hx i) _
    rw [hprod, ← ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le),
      ← Real.exp_sum]
    congr 2; simp [V_n]
  · rw [Set.indicator_of_notMem hx]
    simp only [S_n, Set.mem_ofPred_eq, not_forall] at hx
    obtain ⟨i, hi⟩ := hx
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)

/-- General isotropy lifting for `prodMeasureEuclid`. -/
lemma isIsotropic_prodMeasureEuclid {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h1_int : Integrable (fun x : ℝ => x) ν) (h1_zero : ∫ x, x ∂ν = 0)
    (h2_int : Integrable (fun x : ℝ => x ^ 2) ν) (h2_one : ∫ x, x ^ 2 ∂ν = 1)
    (n : ℕ) :
    IsIsotropic (prodMeasureEuclid ν n) := by
  let toE := MeasurableEquiv.toLp 2 (Fin n → ℝ)
  let π_n := Measure.pi (fun _ : Fin n => ν)
  have hprob : IsProbabilityMeasure (prodMeasureEuclid ν n) := isProbabilityMeasure_prodMeasureEuclid ν n
  have hmp_toE : MeasurePreserving toE π_n (prodMeasureEuclid ν n) :=
    ⟨toE.measurable, rfl⟩
  refine ⟨hprob, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [← hmp_toE.integrable_comp_emb toE.measurableEmbedding]
    exact (MeasureTheory.measurePreserving_eval (fun _ : Fin n => ν) i).integrable_comp_of_integrable h1_int
  · intro i
    rw [← hmp_toE.integral_comp']
    have hmp_i := MeasureTheory.measurePreserving_eval (fun _ : Fin n => ν) i
    have hcomp : ∫ x : Fin n → ℝ, x i ∂π_n = ∫ y : ℝ, y ∂ν := by
      have himap : ∫ y : ℝ, y ∂Measure.map (Function.eval i) π_n = ∫ x : Fin n → ℝ, x i ∂π_n :=
        MeasureTheory.integral_map (measurable_pi_apply i).aemeasurable
          measurable_id.aestronglyMeasurable
      rw [hmp_i.map_eq] at himap
      exact himap.symm
    change ∫ x : Fin n → ℝ, toE x i ∂π_n = 0
    simpa [toE] using hcomp.trans h1_zero
  · intro i j
    rw [← hmp_toE.integrable_comp_emb toE.measurableEmbedding]
    change Integrable (fun x : Fin n → ℝ => toE x i * toE x j) π_n
    by_cases hij : i = j
    · subst hij
      have hsq : (fun x : Fin n → ℝ => toE x i * toE x i) = fun x => (x i) ^ 2 := by
        ext x; change x i * x i = x i ^ 2; ring
      rw [hsq]
      exact (MeasureTheory.measurePreserving_eval (fun _ : Fin n => ν) i).integrable_comp_of_integrable h2_int
    · let F : Fin n → ℝ → ℝ := fun k y => if k = i then y else if k = j then y else 1
      have hF_eq : (fun x : Fin n → ℝ => toE x i * toE x j) = fun x => ∏ k : Fin n, F k (x k) := by
        ext x
        have hprod : ∏ k : Fin n, F k (x k) =
            ∏ k ∈ ({i, j} : Finset (Fin n)), F k (x k) := by
          refine (Finset.prod_subset (Finset.subset_univ _) fun k _ hk => ?_).symm
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          simp [F, hk.1, hk.2]
        rw [hprod, Finset.prod_pair hij]
        simp [F, Ne.symm hij]; rfl
      rw [hF_eq]
      refine Integrable.fintype_prod fun k => ?_
      dsimp only [F]
      split_ifs <;> [exact h1_int; exact h1_int; exact integrable_const 1]
  · intro i j
    rw [← hmp_toE.integral_comp']
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      have hsq : (fun x : Fin n → ℝ => toE x i * toE x i) = fun x => (x i) ^ 2 := by
        ext x; change x i * x i = x i ^ 2; ring
      rw [hsq]
      have hmp_i := MeasureTheory.measurePreserving_eval (fun _ : Fin n => ν) i
      have hcomp : ∫ x : Fin n → ℝ, (x i) ^ 2 ∂π_n = ∫ y : ℝ, y ^ 2 ∂ν := by
        have himap : ∫ y : ℝ, y ^ 2 ∂Measure.map (Function.eval i) π_n =
            ∫ x : Fin n → ℝ, (x i) ^ 2 ∂π_n :=
          MeasureTheory.integral_map (measurable_pi_apply i).aemeasurable
            (continuous_pow 2).measurable.aestronglyMeasurable
        rw [hmp_i.map_eq] at himap
        exact himap.symm
      exact hcomp.trans h2_one
    · simp only [hij, ↓reduceIte]
      let F : Fin n → ℝ → ℝ := fun k y => if k = i then y else if k = j then y else 1
      have hF_eq : (fun x : Fin n → ℝ => toE x i * toE x j) = fun x => ∏ k : Fin n, F k (x k) := by
        ext x
        have hprod : ∏ k : Fin n, F k (x k) =
            ∏ k ∈ ({i, j} : Finset (Fin n)), F k (x k) := by
          refine (Finset.prod_subset (Finset.subset_univ _) fun k _ hk => ?_).symm
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          simp [F, hk.1, hk.2]
        rw [hprod, Finset.prod_pair hij]
        simp [F, Ne.symm hij]; rfl
      rw [hF_eq, integral_fintype_prod_eq_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [F, h1_zero]

/-- General central-symmetry lifting for `prodMeasureEuclid`. -/
lemma isCentrallySymmetric_prodMeasureEuclid {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsym : ν.map (fun x : ℝ => -x) = ν) (n : ℕ) :
    IsCentrallySymmetric (prodMeasureEuclid ν n) := by
  unfold IsCentrallySymmetric prodMeasureEuclid
  let toE := MeasurableEquiv.toLp 2 (Fin n → ℝ)
  have hpi_sym : (Measure.pi fun _ : Fin n => ν).map (fun x : Fin n → ℝ => -x) =
      Measure.pi fun _ : Fin n => ν := by
    refine (Measure.pi_eq fun s hs => ?_).symm
    rw [Measure.map_apply measurable_neg (MeasurableSet.univ_pi hs)]
    have hpre : (fun x : Fin n → ℝ => -x) ⁻¹' Set.univ.pi s =
        Set.univ.pi fun i => (fun y : ℝ => -y) ⁻¹' s i := by
      ext x; simp
    rw [hpre, Measure.pi_pi]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Measure.map_apply measurable_neg (hs i), hsym]
  rw [Measure.map_map measurable_neg toE.measurable]
  have hcomm : Neg.neg ∘ ⇑toE = ⇑toE ∘ fun x : Fin n → ℝ => -x := by
    ext x i; rfl
  rw [hcomm, ← Measure.map_map toE.measurable measurable_neg, hpi_sym]

/-! ### 2. Calibration / Non-Degeneracy Theorem (`unifIso1_admissible_and_nondegenerate`) -/

/-- Canonical isometry `ℝ ≃ᵢ EuclideanSpace ℝ (Fin 1)`. -/
def realToEuclid1 : ℝ ≃ᵢ EuclideanSpace ℝ (Fin 1) where
  toFun t := WithLp.toLp 2 (fun _ : Fin 1 => t)
  invFun x := x 0
  left_inv _ := rfl
  right_inv x := by ext i; fin_cases i; rfl
  isometry_toFun := by
    refine Isometry.of_dist_eq fun s t => ?_
    rw [dist_eq_norm, PiLp.norm_eq_of_L2]
    simp [Real.dist_eq, Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

lemma volume_preserving_realToEuclid1 :
    MeasurePreserving realToEuclid1 (volume : Measure ℝ)
      (volume : Measure (EuclideanSpace ℝ (Fin 1))) := by
  have h1 := (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).symm
  have h2 := PiLp.volume_preserving_toLp (Fin 1)
  exact h2.comp h1

/-- 1D uniform probability measure on `(-√3, √3)`. -/
def unif1 : Measure ℝ :=
  volume.withDensity (fun t => (Set.Ioo (-Real.sqrt 3) (Real.sqrt 3)).indicator
    (fun _ => ENNReal.ofReal (Real.exp (-Real.log (2 * Real.sqrt 3)))) t)

lemma unif1_density_val :
    Real.exp (-Real.log (2 * Real.sqrt 3)) = (2 * Real.sqrt 3)⁻¹ := by
  rw [Real.exp_neg, Real.exp_log (by positivity)]

lemma isProbabilityMeasure_unif1 : IsProbabilityMeasure unif1 := by
  refine ⟨?_⟩
  unfold unif1
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo, unif1_density_val,
    ← ENNReal.ofReal_mul (by positivity)]
  have hne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h1 : (2 * Real.sqrt 3)⁻¹ * (Real.sqrt 3 - -Real.sqrt 3) = 1 := by field_simp; ring
  rw [h1, ENNReal.ofReal_one]

lemma unifIso1_eq_map_unif1 : unifIso1 = unif1.map realToEuclid1 := by
  have hvp := volume_preserving_realToEuclid1
  have hme := realToEuclid1.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  ext s hs
  rw [Measure.map_apply realToEuclid1.continuous.measurable hs]
  unfold unifIso1 unif1
  rw [withDensity_apply _ hs, withDensity_apply _ (hs.preimage realToEuclid1.continuous.measurable)]
  rw [← hvp.setLIntegral_comp_preimage_emb hme _ s]
  congr 1

lemma unifIso1_eq_prodMeasureEuclid : unifIso1 = prodMeasureEuclid unif1 1 := by
  rw [unifIso1_eq_map_unif1]
  unfold prodMeasureEuclid
  have hpi : (Measure.pi fun _ : Fin 1 => unif1) = unif1.map (fun t : ℝ => fun _ : Fin 1 => t) := by
    have : IsProbabilityMeasure unif1 := isProbabilityMeasure_unif1
    have hmeas_c : Measurable (fun t : ℝ => fun _ : Fin 1 => t) :=
      measurable_pi_iff.mpr fun _ => measurable_id
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply hmeas_c (MeasurableSet.univ_pi hs)]
    have hpre : (fun t : ℝ => fun _ : Fin 1 => t) ⁻¹' Set.univ.pi s = s 0 := by
      ext t; simp [Fin.forall_fin_one]
    rw [hpre, Fin.prod_univ_one]
  have hmeas_c : Measurable (fun t : ℝ => fun _ : Fin 1 => t) :=
    measurable_pi_iff.mpr fun _ => measurable_id
  rw [hpi, Measure.map_map (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).measurable hmeas_c]
  rfl

/-- Exact 1D Minkowski boundary lower bound on `Ioo (-a) a`:
for every Borel set `B ⊆ ℝ` with `0 < vol(B ∩ I) < vol(I)`, eventually as `ε → 0⁺` the
incremental volume quotient in `I` is `≥ 1`. -/
lemma eventually_one_le_volume_cthickening_Ioo {a : ℝ} {B : Set ℝ} (hBm : MeasurableSet B)
    (hB0 : 0 < volume (B ∩ Set.Ioo (-a) a)) (hB1 : volume (B ∩ Set.Ioo (-a) a) < volume (Set.Ioo (-a) a)) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (1 : ℝ≥0∞) ≤ (volume (Metric.cthickening ε B ∩ Set.Ioo (-a) a) -
        volume (B ∩ Set.Ioo (-a) a)) / ENNReal.ofReal ε := by
  let I := Set.Ioo (-a) a
  have hI_fin : volume I ≠ ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  have hBI_fin : volume (B ∩ I) ≠ ⊤ := ne_top_of_le_ne_top hI_fin (measure_mono inter_subset_right)
  by_cases hcl : volume (B ∩ I) < volume (closure B ∩ I)
  · -- Case 1: closure B ∩ I strictly larger than B ∩ I ⇒ quotient ≥ 1 eventually
    set c := volume (closure B ∩ I) - volume (B ∩ I)
    have hc_pos : 0 < c := tsub_pos_of_lt hcl
    have hc_gt : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ c := by
      by_cases htop : c = ⊤
      · exact ⟨1, zero_lt_one, htop ▸ le_top⟩
      · exact ⟨c.toReal, ENNReal.toReal_pos hc_pos.ne' htop, (ENNReal.ofReal_toReal htop).le⟩
    obtain ⟨δ, hδ_pos, hδ_le⟩ := hc_gt
    have hmem : Set.Ioo (0 : ℝ) δ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hδ_pos
    filter_upwards [hmem] with ε hε
    have hsub_cl : closure B ⊆ Metric.cthickening ε B :=
      Metric.closure_subset_cthickening ε B
    have hmono : c ≤ volume (Metric.cthickening ε B ∩ I) - volume (B ∩ I) :=
      tsub_le_tsub_right (measure_mono (inter_subset_inter_left I hsub_cl)) _
    have hof : ENNReal.ofReal ε ≤ volume (Metric.cthickening ε B ∩ I) - volume (B ∩ I) :=
      ((ENNReal.ofReal_le_ofReal hε.2.le).trans hδ_le).trans hmono
    rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hε.1).ne') (Or.inl ENNReal.ofReal_ne_top),
      one_mul]
    exact hof
  · -- Case 2: vol (closure B ∩ I) = vol (B ∩ I)
    have hcl_eq : volume (closure B ∩ I) = volume (B ∩ I) :=
      le_antisymm (not_lt.mp hcl) (measure_mono (inter_subset_inter_left I subset_closure))
    have hne_cl : (closure B ∩ I).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, measure_empty] at hcl_eq
      exact hB0.ne hcl_eq
    have hne_out : (I \ closure B).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
      have hle : volume I ≤ volume (closure B ∩ I) :=
        measure_mono fun x hx => ⟨hempty hx, hx⟩
      rw [hcl_eq] at hle
      exact not_lt.mpr hle hB1
    obtain ⟨y0, hy0_cl, hy0_I⟩ := hne_cl
    obtain ⟨x0, hx0_I, hx0_ncl⟩ := hne_out
    have hne_xy : x0 ≠ y0 := fun h => hx0_ncl (h ▸ hy0_cl)
    -- In either ordering x0 < y0 or y0 < x0, find an adjacent open interval of length ε
    -- inside (cthickening ε B ∩ I) \ (B ∩ I) for all sufficiently small ε > 0.
    have hex_ev : ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ ε : ℝ, 0 < ε → ε < ε0 →
        ∃ J : Set ℝ, MeasurableSet J ∧ volume J = ENNReal.ofReal ε ∧
          J ⊆ Metric.cthickening ε B ∩ I ∧ Disjoint J (B ∩ I) := by
      rcases lt_or_gt_of_ne hne_xy with hlt | hgt
      · let T : Set ℝ := closure B ∩ Set.Icc x0 y0
        have hT_cl : IsClosed T := isClosed_closure.inter isClosed_Icc
        have hT_ne : T.Nonempty := ⟨y0, hy0_cl, hlt.le, le_refl y0⟩
        have hT_bdd : BddBelow T := ⟨x0, fun _ hz => hz.2.1⟩
        let p := sInf T
        have hp_mem : p ∈ T := hT_cl.csInf_mem hT_ne hT_bdd
        have hp_cl : p ∈ closure B := hp_mem.1
        have hp_gt : x0 < p := lt_of_le_of_ne hp_mem.2.1 fun h => hx0_ncl (h ▸ hp_cl)
        refine ⟨p - x0, sub_pos.mpr hp_gt, fun ε hε hε_lt => ?_⟩
        refine ⟨Set.Ioo (p - ε) p, measurableSet_Ioo, ?_, ?_, ?_⟩
        · rw [Real.volume_Ioo]; ring_nf
        · intro t ht
          refine ⟨?_, ⟨by linarith [hx0_I.1, ht.1, hε_lt], by linarith [hy0_I.2, hp_mem.2.2, ht.2]⟩⟩
          change Metric.infEDist t B ≤ ENNReal.ofReal ε
          have hp0 : Metric.infEDist p B = 0 :=
            (Metric.mem_closure_iff_infEDist_zero.mp hp_cl)
          calc Metric.infEDist t B
              ≤ edist t p + Metric.infEDist p B := Metric.infEDist_le_edist_add_infEDist
            _ = edist t p := by rw [hp0, add_zero]
            _ = ENNReal.ofReal (dist t p) := edist_dist t p
            _ ≤ ENNReal.ofReal ε := by
                refine ENNReal.ofReal_le_ofReal ?_
                rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht.2)]
                linarith [ht.1]
        · rw [Set.disjoint_left]
          intro t ht htB
          have ht_in : t ∈ T := ⟨subset_closure htB.1, by linarith [ht.1, hε_lt], by linarith [ht.2, hp_mem.2.2]⟩
          exact not_le.mpr ht.2 (csInf_le hT_bdd ht_in)
      · let T : Set ℝ := closure B ∩ Set.Icc y0 x0
        have hT_cl : IsClosed T := isClosed_closure.inter isClosed_Icc
        have hT_ne : T.Nonempty := ⟨y0, hy0_cl, le_refl y0, hgt.le⟩
        have hT_bdd : BddAbove T := ⟨x0, fun _ hz => hz.2.2⟩
        let p := sSup T
        have hp_mem : p ∈ T := hT_cl.csSup_mem hT_ne hT_bdd
        have hp_cl : p ∈ closure B := hp_mem.1
        have hp_lt : p < x0 := lt_of_le_of_ne hp_mem.2.2 fun h => hx0_ncl (h ▸ hp_cl)
        refine ⟨x0 - p, sub_pos.mpr hp_lt, fun ε hε hε_lt => ?_⟩
        refine ⟨Set.Ioo p (p + ε), measurableSet_Ioo, ?_, ?_, ?_⟩
        · rw [Real.volume_Ioo]; ring_nf
        · intro t ht
          refine ⟨?_, ⟨by linarith [hy0_I.1, hp_mem.2.1, ht.1], by linarith [hx0_I.2, ht.2, hε_lt]⟩⟩
          change Metric.infEDist t B ≤ ENNReal.ofReal ε
          have hp0 : Metric.infEDist p B = 0 :=
            (Metric.mem_closure_iff_infEDist_zero.mp hp_cl)
          calc Metric.infEDist t B
              ≤ edist t p + Metric.infEDist p B := Metric.infEDist_le_edist_add_infEDist
            _ = edist t p := by rw [hp0, add_zero]
            _ = ENNReal.ofReal (dist t p) := edist_dist t p
            _ ≤ ENNReal.ofReal ε := by
                refine ENNReal.ofReal_le_ofReal ?_
                rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
                linarith [ht.2]
        · rw [Set.disjoint_left]
          intro t ht htB
          have ht_in : t ∈ T := ⟨subset_closure htB.1, by linarith [ht.1, hp_mem.2.1], by linarith [ht.2, hε_lt]⟩
          exact not_le.mpr ht.1 (le_csSup hT_bdd ht_in)
    obtain ⟨ε0, hε0_pos, hJ⟩ := hex_ev
    filter_upwards [Ioo_mem_nhdsGT hε0_pos] with ε hε
    obtain ⟨J, hJm, hJvol, hJsub, hJdisj⟩ := hJ ε hε.1 hε.2
    have hBI_sub : B ∩ I ⊆ Metric.cthickening ε B ∩ I :=
      inter_subset_inter_left I (Metric.self_subset_cthickening B)
    have hunion_sub : J ∪ (B ∩ I) ⊆ Metric.cthickening ε B ∩ I :=
      union_subset hJsub hBI_sub
    have hadd : volume J + volume (B ∩ I) ≤ volume (Metric.cthickening ε B ∩ I) := by
      rw [← measure_union hJdisj (hBm.inter measurableSet_Ioo)]
      exact measure_mono hunion_sub
    have hsub : ENNReal.ofReal ε ≤ volume (Metric.cthickening ε B ∩ I) - volume (B ∩ I) := by
      rw [← hJvol]
      exact ENNReal.le_sub_of_add_le_right hBI_fin hadd
    rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hε.1).ne') (Or.inl ENNReal.ofReal_ne_top),
      one_mul]
    exact hsub

theorem unifIso1_admissible_and_nondegenerate :
    IsLogConcave unifIso1 ∧ IsIsotropic unifIso1 ∧
      invCheegerConst unifIso1 ≤ ENNReal.ofReal (Real.sqrt 3) := by
  have : IsProbabilityMeasure unif1 := isProbabilityMeasure_unif1
  have hprob : IsProbabilityMeasure unifIso1 := by
    rw [unifIso1_eq_prodMeasureEuclid]
    exact isProbabilityMeasure_prodMeasureEuclid unif1 1
  have ha_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have ha_sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hS_conv : Convex ℝ {y : EuclideanSpace ℝ (Fin 1) | -Real.sqrt 3 < y 0 ∧ y 0 < Real.sqrt 3} := by
    intro x hx y hy a b ha hb hab
    change -Real.sqrt 3 < a * x 0 + b * y 0 ∧ a * x 0 + b * y 0 < Real.sqrt 3
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      rw [ha0, hb1]; simpa using hy
    · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      constructor <;> nlinarith [hx.1, hx.2, hy.1, hy.2, hapos, hb, hab]
  have hlogc : IsLogConcave unifIso1 := by
    refine ⟨hprob, {y : EuclideanSpace ℝ (Fin 1) | -Real.sqrt 3 < y 0 ∧ y 0 < Real.sqrt 3},
      fun _ => Real.log (2 * Real.sqrt 3), ?_, hS_conv, measurable_const, convexOn_const _ hS_conv, rfl⟩
    exact (measurableSet_lt measurable_const (PiLp.continuous_apply 2 _ 0).measurable).inter
      (measurableSet_lt (PiLp.continuous_apply 2 _ 0).measurable measurable_const)
  have hiso : IsIsotropic unifIso1 := by
    rw [unifIso1_eq_prodMeasureEuclid]
    let f_dens : ℝ → ℝ≥0∞ := (Set.Ioo (-Real.sqrt 3) (Real.sqrt 3)).indicator
      (fun _ => ENNReal.ofReal (Real.exp (-Real.log (2 * Real.sqrt 3))))
    have hf_meas : Measurable f_dens := measurable_const.indicator measurableSet_Ioo
    have hf_lt : ∀ᵐ t ∂volume, f_dens t < ⊤ := ae_of_all _ fun t => by
      dsimp only [f_dens]; by_cases ht : t ∈ Set.Ioo (-Real.sqrt 3) (Real.sqrt 3) <;> simp [ht]
    have hf_toReal : ∀ t, (f_dens t).toReal =
        (Set.Ioo (-Real.sqrt 3) (Real.sqrt 3)).indicator (fun _ => (2 * Real.sqrt 3)⁻¹) t := fun t => by
      dsimp only [f_dens]
      by_cases ht : t ∈ Set.Ioo (-Real.sqrt 3) (Real.sqrt 3)
      · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, unif1_density_val,
          ENNReal.toReal_ofReal (by positivity)]
      · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht]; simp
    refine isIsotropic_prodMeasureEuclid ?_ ?_ ?_ ?_ 1
    · rw [unif1, integrable_withDensity_iff_integrable_smul' hf_meas hf_lt]
      have hEq : (fun t : ℝ => (f_dens t).toReal • t) =
          (Set.Ioo (-Real.sqrt 3) (Real.sqrt 3)).indicator (fun t => (2 * Real.sqrt 3)⁻¹ * t) := by
        ext t; rw [hf_toReal, smul_eq_mul]
        by_cases ht : t ∈ Set.Ioo (-Real.sqrt 3) (Real.sqrt 3) <;> simp [ht]
      rw [hEq, integrable_indicator_iff measurableSet_Ioo]
      exact (continuous_const.mul continuous_id).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    · rw [unif1, integral_withDensity_eq_integral_toReal_smul hf_meas hf_lt]
      have hEq : (fun t : ℝ => (f_dens t).toReal • t) =
          (Set.Ioo (-Real.sqrt 3) (Real.sqrt 3)).indicator (fun t => (2 * Real.sqrt 3)⁻¹ * t) := by
        ext t; rw [hf_toReal, smul_eq_mul]
        by_cases ht : t ∈ Set.Ioo (-Real.sqrt 3) (Real.sqrt 3) <;> simp [ht]
      rw [hEq, integral_indicator measurableSet_Ioo,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith),
        intervalIntegral.integral_const_mul, integral_id]
      ring
    · rw [unif1, integrable_withDensity_iff_integrable_smul' hf_meas hf_lt]
      have hEq : (fun t : ℝ => (f_dens t).toReal • t ^ 2) =
          (Set.Ioo (-Real.sqrt 3) (Real.sqrt 3)).indicator (fun t => (2 * Real.sqrt 3)⁻¹ * t ^ 2) := by
        ext t; rw [hf_toReal, smul_eq_mul]
        by_cases ht : t ∈ Set.Ioo (-Real.sqrt 3) (Real.sqrt 3) <;> simp [ht]
      rw [hEq, integrable_indicator_iff measurableSet_Ioo]
      exact (continuous_const.mul (continuous_pow 2)).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    · rw [unif1, integral_withDensity_eq_integral_toReal_smul hf_meas hf_lt]
      have hEq : (fun t : ℝ => (f_dens t).toReal • t ^ 2) =
          (Set.Ioo (-Real.sqrt 3) (Real.sqrt 3)).indicator (fun t => (2 * Real.sqrt 3)⁻¹ * t ^ 2) := by
        ext t; rw [hf_toReal, smul_eq_mul]
        by_cases ht : t ∈ Set.Ioo (-Real.sqrt 3) (Real.sqrt 3) <;> simp [ht]
      rw [hEq, integral_indicator measurableSet_Ioo,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith),
        intervalIntegral.integral_const_mul, integral_pow]
      have hne : Real.sqrt 3 ≠ 0 := ha_pos.ne'
      have h3 : (Real.sqrt 3) ^ (2 + 1) = 3 * Real.sqrt 3 := by
        rw [show (2 : ℕ) + 1 = 3 from rfl]; nlinarith [ha_sq]
      have hm3 : (-Real.sqrt 3) ^ (2 + 1) = -(Real.sqrt 3) ^ (2 + 1) := by
        rw [show (2 : ℕ) + 1 = 3 from rfl]; ring
      rw [hm3, h3]
      norm_num
      field_simp [hne]
      ring
  have hcheeg : ENNReal.ofReal (Real.sqrt 3)⁻¹ ≤ cheegerConst unifIso1 := by
    refine le_iInf fun A => le_iInf fun hAm => le_iInf fun hA0 => le_iInf fun hA1 => ?_
    let B : Set ℝ := realToEuclid1 ⁻¹' A
    have hBm : MeasurableSet B := hAm.preimage realToEuclid1.continuous.measurable
    let I := Set.Ioo (-Real.sqrt 3) (Real.sqrt 3)
    have hunif_eval : ∀ S : Set ℝ, MeasurableSet S →
        unif1 S = ENNReal.ofReal (2 * Real.sqrt 3)⁻¹ * volume (S ∩ I) := fun S hSm => by
      unfold unif1
      rw [withDensity_apply _ hSm, lintegral_indicator measurableSet_Ioo,
        Measure.restrict_restrict measurableSet_Ioo, setLIntegral_const, unif1_density_val,
        Set.inter_comm]
    have hA_eq : unifIso1 A = unif1 B := by
      rw [unifIso1_eq_map_unif1, Measure.map_apply realToEuclid1.continuous.measurable hAm]
    have hct_eq : ∀ ε : ℝ, unifIso1 (Metric.cthickening ε A) = unif1 (Metric.cthickening ε B) := fun ε => by
      rw [unifIso1_eq_map_unif1, Measure.map_apply realToEuclid1.continuous.measurable
        Metric.isClosed_cthickening.measurableSet]
      congr 1; ext t
      simp only [Set.mem_preimage, Metric.mem_cthickening_iff]
      have himg : realToEuclid1 '' B = A := realToEuclid1.surjective.image_preimage A
      rw [← himg, Metric.infEDist_image realToEuclid1.isometry]
    have hB0 : 0 < volume (B ∩ I) := by
      rw [hA_eq, hunif_eval B hBm] at hA0
      by_contra h0
      rw [not_lt, le_zero_iff] at h0
      rw [h0, mul_zero] at hA0
      exact lt_irrefl 0 hA0
    have hB1 : volume (B ∩ I) < volume I := by
      rw [hA_eq, hunif_eval B hBm] at hA1
      have h1 : ENNReal.ofReal (2 * Real.sqrt 3)⁻¹ * volume I = 1 := by
        rw [Real.volume_Ioo, ← ENNReal.ofReal_mul (by positivity)]
        have hne : Real.sqrt 3 ≠ 0 := ha_pos.ne'
        have : (2 * Real.sqrt 3)⁻¹ * (Real.sqrt 3 - -Real.sqrt 3) = 1 := by field_simp; ring
        rw [this, ENNReal.ofReal_one]
      rw [← h1] at hA1
      exact lt_of_not_ge fun hle => not_le.mpr hA1 (mul_le_mul_right hle _)
    have hmb_ge : ENNReal.ofReal (2 * Real.sqrt 3)⁻¹ ≤ minkowskiBoundary unifIso1 A := by
      unfold minkowskiBoundary
      have hquot : ∀ ε : ℝ, 0 < ε →
          (unifIso1 (Metric.cthickening ε A) - unifIso1 A) / ENNReal.ofReal ε =
          ENNReal.ofReal (2 * Real.sqrt 3)⁻¹ *
            ((volume (Metric.cthickening ε B ∩ I) - volume (B ∩ I)) / ENNReal.ofReal ε) := fun ε _ => by
        rw [hct_eq ε, hA_eq, hunif_eval _ Metric.isClosed_cthickening.measurableSet,
          hunif_eval B hBm, ← ENNReal.mul_sub (fun _ _ => ENNReal.ofReal_ne_top), mul_div_assoc]
      have hev1 := eventually_one_le_volume_cthickening_Ioo hBm hB0 hB1
      refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
      filter_upwards [self_mem_nhdsWithin, hev1] with ε hε h1
      rw [hquot ε hε]
      calc ENNReal.ofReal (2 * Real.sqrt 3)⁻¹
          = ENNReal.ofReal (2 * Real.sqrt 3)⁻¹ * 1 := (mul_one _).symm
        _ ≤ ENNReal.ofReal (2 * Real.sqrt 3)⁻¹ *
              ((volume (Metric.cthickening ε B ∩ I) - volume (B ∩ I)) / ENNReal.ofReal ε) := by
            gcongr
    have hmin_le : min (unifIso1 A) (1 - unifIso1 A) ≤ ENNReal.ofReal (1 / 2) := by
      rcases le_total (unifIso1 A) (ENNReal.ofReal (1 / 2)) with h | h
      · exact (min_le_left _ _).trans h
      · refine (min_le_right _ _).trans ?_
        have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) := by
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
        rw [tsub_le_iff_right]
        calc (1 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) := h1
          _ ≤ ENNReal.ofReal (1 / 2) + unifIso1 A := add_le_add (le_refl _) h
    calc ENNReal.ofReal (Real.sqrt 3)⁻¹
        = ENNReal.ofReal (2 * Real.sqrt 3)⁻¹ / ENNReal.ofReal (1 / 2) := by
          rw [← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          congr 1; field_simp
      _ ≤ minkowskiBoundary unifIso1 A / min (unifIso1 A) (1 - unifIso1 A) :=
          ENNReal.div_le_div hmb_ge hmin_le
  refine ⟨hlogc, hiso, ?_⟩
  unfold invCheegerConst
  calc (cheegerConst unifIso1)⁻¹
      ≤ (ENNReal.ofReal (Real.sqrt 3)⁻¹)⁻¹ := ENNReal.inv_le_inv.mpr hcheeg
    _ = ENNReal.ofReal (Real.sqrt 3) := by
        rw [← ENNReal.ofReal_inv_of_pos (inv_pos.mpr ha_pos), inv_inv]

/-! ### 3. Elementary Exponential Integrals on `(0, ∞)` and Smooth Ramp `psiK` / `psiOdd` -/

lemma tendsto_exp_neg_mul_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun y : ℝ => Real.exp (-c * y)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ => c * y) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hc tendsto_id
  have h2 := Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
  exact h2.congr fun y => by simp [neg_mul]

lemma tendsto_pow_mul_exp_neg_mul_atTop (k : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun y : ℝ => y ^ k * Real.exp (-c * y)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ => c * y) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hc tendsto_id
  have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp h1
  have h3 := h2.const_mul ((c ^ k)⁻¹)
  simp only [mul_zero] at h3
  refine h3.congr fun y => ?_
  have hcne : c ^ k ≠ 0 := pow_ne_zero k hc.ne'
  simp only [Function.comp_def, mul_pow, neg_mul]
  field_simp

lemma integral_Ioi_exp_neg_mul {c : ℝ} (hc : 0 < c) :
    ∫ y in Set.Ioi (0 : ℝ), Real.exp (-c * y) = 1 / c := by
  have hd : ∀ y ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ => (-1 / c) * Real.exp (-c * t)) (Real.exp (-c * y)) y := fun y _ => by
    have h0 : HasDerivAt (fun t : ℝ => -c * t) (-c) y := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id y).const_mul (-c)
    have h1 : HasDerivAt (fun t : ℝ => (-1 / c) * Real.exp (-c * t))
        ((-1 / c) * (Real.exp (-c * y) * (-c))) y := h0.exp.const_mul (-1 / c)
    have hcne : c ≠ 0 := hc.ne'
    convert h1 using 1; field_simp
  have hlim : Tendsto (fun y : ℝ => (-1 / c) * Real.exp (-c * y)) atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_mul_atTop hc).const_mul (-1 / c)
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun y _ => (Real.exp_pos _).le) hlim]
  simp; ring

lemma hasDerivAt_exp_antideriv1 {c : ℝ} (hc : 0 < c) (y : ℝ) :
    HasDerivAt (fun t : ℝ => (-(c⁻¹) * t + -(c ^ 2)⁻¹) * Real.exp (-c * t))
      (y * Real.exp (-c * y)) y := by
  have hlin : HasDerivAt (fun t : ℝ => -(c⁻¹) * t + -(c ^ 2)⁻¹) (-(c⁻¹)) y := by
    have h1 : HasDerivAt (fun t : ℝ => -(c⁻¹) * t) (-(c⁻¹) * 1) y :=
      (hasDerivAt_id y).const_mul (-(c⁻¹))
    simpa only [mul_one] using h1.add_const (-(c ^ 2)⁻¹)
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (-c * t)) (Real.exp (-c * y) * (-c)) y := by
    have h0 : HasDerivAt (fun t : ℝ => -c * t) (-c) y := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id y).const_mul (-c)
    exact h0.exp
  have hab := hlin.mul hexp
  have hcne : c ≠ 0 := hc.ne'
  convert hab using 1; field_simp; ring

lemma tendsto_exp_antideriv1 {c : ℝ} (hc : 0 < c) :
    Tendsto (fun y : ℝ => (-(c⁻¹) * y + -(c ^ 2)⁻¹) * Real.exp (-c * y)) atTop (𝓝 0) := by
  have hEq : (fun y : ℝ => (-(c⁻¹) * y + -(c ^ 2)⁻¹) * Real.exp (-c * y)) =
      fun y => -(c⁻¹) * (y ^ 1 * Real.exp (-c * y)) + -(c ^ 2)⁻¹ * Real.exp (-c * y) := by
    ext y; ring
  rw [hEq]
  simpa using ((tendsto_pow_mul_exp_neg_mul_atTop 1 hc).const_mul (-(c⁻¹))).add
    ((tendsto_exp_neg_mul_atTop hc).const_mul (-(c ^ 2)⁻¹))

lemma integrableOn_Ioi_mul_exp_neg_mul {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun y : ℝ => y * Real.exp (-c * y)) (Set.Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun y _ => hasDerivAt_exp_antideriv1 hc y)
    (fun y _ => mul_nonneg (le_of_lt (by exact ‹y ∈ Set.Ioi 0›)) (Real.exp_pos _).le) (tendsto_exp_antideriv1 hc)

lemma integral_Ioi_mul_exp_neg_mul {c : ℝ} (hc : 0 < c) :
    ∫ y in Set.Ioi (0 : ℝ), y * Real.exp (-c * y) = 1 / c ^ 2 := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun y _ => hasDerivAt_exp_antideriv1 hc y)
    (fun y _ => mul_nonneg (le_of_lt (by exact ‹y ∈ Set.Ioi 0›)) (Real.exp_pos _).le) (tendsto_exp_antideriv1 hc)]
  simp [one_div]

lemma hasDerivAt_exp_antideriv2 {c : ℝ} (hc : 0 < c) (y : ℝ) :
    HasDerivAt (fun t : ℝ => (-(c⁻¹) * t ^ 2 + -(2 / c ^ 2) * t + -(2 / c ^ 3)) * Real.exp (-c * t))
      (y ^ 2 * Real.exp (-c * y)) y := by
  have h1 : HasDerivAt (fun t : ℝ => -(c⁻¹) * t ^ 2) (-(c⁻¹) * (2 * y ^ 1)) y :=
    (hasDerivAt_pow 2 y).const_mul (-(c⁻¹))
  have h2 : HasDerivAt (fun t : ℝ => -(2 / c ^ 2) * t) (-(2 / c ^ 2) * 1) y :=
    (hasDerivAt_id y).const_mul (-(2 / c ^ 2))
  have h12 : HasDerivAt (fun t : ℝ => -(c⁻¹) * t ^ 2 + -(2 / c ^ 2) * t)
      (-(c⁻¹) * (2 * y ^ 1) + -(2 / c ^ 2) * 1) y := h1.add h2
  have hpoly : HasDerivAt (fun t : ℝ => -(c⁻¹) * t ^ 2 + -(2 / c ^ 2) * t + -(2 / c ^ 3))
      (-(c⁻¹) * (2 * y ^ 1) + -(2 / c ^ 2) * 1) y := h12.add_const (-(2 / c ^ 3))
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (-c * t)) (Real.exp (-c * y) * (-c)) y := by
    have h0 : HasDerivAt (fun t : ℝ => -c * t) (-c) y := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id y).const_mul (-c)
    exact h0.exp
  have hab := hpoly.mul hexp
  have hcne : c ≠ 0 := hc.ne'
  convert hab using 1; field_simp; ring

lemma tendsto_exp_antideriv2 {c : ℝ} (hc : 0 < c) :
    Tendsto (fun y : ℝ => (-(c⁻¹) * y ^ 2 + -(2 / c ^ 2) * y + -(2 / c ^ 3)) * Real.exp (-c * y))
      atTop (𝓝 0) := by
  have hEq : (fun y : ℝ => (-(c⁻¹) * y ^ 2 + -(2 / c ^ 2) * y + -(2 / c ^ 3)) * Real.exp (-c * y)) =
      fun y => (-(c⁻¹) * (y ^ 2 * Real.exp (-c * y)) + -(2 / c ^ 2) * (y ^ 1 * Real.exp (-c * y))) +
        -(2 / c ^ 3) * Real.exp (-c * y) := by
    ext y; ring
  rw [hEq]
  simpa using (((tendsto_pow_mul_exp_neg_mul_atTop 2 hc).const_mul (-(c⁻¹))).add
    ((tendsto_pow_mul_exp_neg_mul_atTop 1 hc).const_mul (-(2 / c ^ 2)))).add
    ((tendsto_exp_neg_mul_atTop hc).const_mul (-(2 / c ^ 3)))

lemma integrableOn_Ioi_sq_mul_exp_neg_mul {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun y : ℝ => y ^ 2 * Real.exp (-c * y)) (Set.Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun y _ => hasDerivAt_exp_antideriv2 hc y)
    (fun y _ => mul_nonneg (sq_nonneg y) (Real.exp_pos _).le) (tendsto_exp_antideriv2 hc)

lemma integral_Ioi_sq_mul_exp_neg_mul {c : ℝ} (hc : 0 < c) :
    ∫ y in Set.Ioi (0 : ℝ), y ^ 2 * Real.exp (-c * y) = 2 / c ^ 3 := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun y _ => hasDerivAt_exp_antideriv2 hc y)
    (fun y _ => mul_nonneg (sq_nonneg y) (Real.exp_pos _).le) (tendsto_exp_antideriv2 hc)]
  simp

/-- Globally `C^2` smooth ramp: `0` on `(-∞, 0]`, `u³ - u⁴/2` on `[0, 1]`, `u - 1/2` on `[1, ∞)`. -/
def smoothRamp (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else if u ≤ 1 then u ^ 3 - u ^ 4 / 2 else u - 1 / 2

def smoothRamp' (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else if u ≤ 1 then 3 * u ^ 2 - 2 * u ^ 3 else 1

def smoothRamp'' (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else if u ≤ 1 then 6 * u - 6 * u ^ 2 else 0

lemma hasDerivAt_smoothRamp (u : ℝ) : HasDerivAt smoothRamp (smoothRamp' u) u := by
  by_cases h0 : u < 0
  · have hev : smoothRamp =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
      filter_upwards [eventually_lt_nhds h0] with x hx; simp [smoothRamp, hx.le]
    rw [show smoothRamp' u = 0 by simp [smoothRamp', h0.le]]
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev
  · by_cases h0e : u = 0
    · subst h0e
      rw [show smoothRamp' 0 = 0 by simp [smoothRamp']]
      rw [hasDerivAt_iff_tendsto_slope_zero]
      refine squeeze_zero_norm' (a := fun t => 2 * |t| ^ 2) ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))] with t ht
        simp only [zero_add, show smoothRamp 0 = 0 by simp [smoothRamp], sub_zero, smul_eq_mul,
          Real.norm_eq_abs, abs_mul, abs_inv]
        by_cases ht0 : t ≤ 0
        · simp [smoothRamp, ht0]; exact sq_nonneg t
        · push Not at ht0
          rw [show smoothRamp t = t ^ 3 - t ^ 4 / 2 by simp [smoothRamp, not_le.mpr ht0, ht.2.le],
            abs_of_pos ht0]
          have hb : |t ^ 3 - t ^ 4 / 2| ≤ 2 * t ^ 3 := by
            rw [abs_le]; constructor <;> nlinarith [ht.2, pow_nonneg ht0.le 2, pow_nonneg ht0.le 3]
          calc t⁻¹ * |t ^ 3 - t ^ 4 / 2| ≤ t⁻¹ * (2 * t ^ 3) :=
                mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr ht0.le)
            _ = 2 * t ^ 2 := by field_simp
      · have : Tendsto (fun t : ℝ => 2 * |t| ^ 2) (𝓝[≠] 0) (𝓝 (2 * |(0 : ℝ)| ^ 2)) :=
          ((continuous_abs.pow 2).const_mul 2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        simpa using this
    · have h0gt : 0 < u := lt_of_le_of_ne (not_lt.mp h0) (Ne.symm h0e)
      by_cases h1 : u < 1
      · have hev : smoothRamp =ᶠ[𝓝 u] fun x => x ^ 3 - x ^ 4 / 2 := by
          filter_upwards [Ioo_mem_nhds h0gt h1] with x hx
          simp [smoothRamp, not_le.mpr hx.1, hx.2.le]
        rw [show smoothRamp' u = 3 * u ^ 2 - 2 * u ^ 3 by simp [smoothRamp', not_le.mpr h0gt, h1.le]]
        have hd : HasDerivAt (fun x : ℝ => x ^ 3 - x ^ 4 / 2) (3 * u ^ 2 - 2 * u ^ 3) u := by
          have := (hasDerivAt_pow 3 u).sub ((hasDerivAt_pow 4 u).div_const 2)
          convert this using 1; ring
        exact hd.congr_of_eventuallyEq hev
      · by_cases h1e : u = 1
        · subst h1e
          rw [show smoothRamp' 1 = 1 by simp [smoothRamp']; norm_num]
          rw [hasDerivAt_iff_tendsto_slope_zero, ← tendsto_sub_nhds_zero_iff]
          refine squeeze_zero_norm' (a := fun t => 4 * |t|) ?_ ?_
          · filter_upwards [self_mem_nhdsWithin,
              nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))] with t ht_ne ht
            simp only [show smoothRamp 1 = 1 / 2 by simp [smoothRamp]; norm_num, smul_eq_mul,
              Real.norm_eq_abs]
            by_cases ht0 : 0 ≤ t
            · have hgt1 : 1 < 1 + t := by linarith [lt_of_le_of_ne ht0 (Ne.symm ht_ne)]
              rw [show smoothRamp (1 + t) = 1 + t - 1 / 2 by
                simp [smoothRamp, not_le.mpr (lt_trans zero_lt_one hgt1), not_le.mpr hgt1]]
              have : t⁻¹ * (1 + t - 1 / 2 - 1 / 2) - 1 = 0 := by
                have htne : t ≠ 0 := ht_ne
                field_simp; ring
              rw [this, abs_zero]; positivity
            · push Not at ht0
              have hxpos : 0 < 1 + t := by linarith [ht.1]
              have hxle1 : 1 + t ≤ 1 := by linarith
              rw [show smoothRamp (1 + t) = (1 + t) ^ 3 - (1 + t) ^ 4 / 2 by
                simp [smoothRamp, not_le.mpr hxpos, hxle1]]
              have hfac : t⁻¹ * ((1 + t) ^ 3 - (1 + t) ^ 4 / 2 - 1 / 2) - 1 =
                  -(t ^ 2 * (1 + t / 2)) := by
                have htne : t ≠ 0 := ht0.ne
                field_simp; ring
              rw [hfac, abs_neg, abs_mul, abs_pow]
              have hpoly : |1 + t / 2| ≤ 4 := by rw [abs_le]; constructor <;> linarith [ht.1, ht0]
              have ht1 : |t| ≤ 1 := by rw [abs_of_neg ht0]; linarith [ht.1]
              nlinarith [abs_nonneg t]
          · have : Tendsto (fun t : ℝ => 4 * |t|) (𝓝[≠] 0) (𝓝 (4 * |(0 : ℝ)|)) :=
              (continuous_abs.const_mul 4).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
            simpa using this
        · have h1gt : 1 < u := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h1e)
          have hev : smoothRamp =ᶠ[𝓝 u] fun x => x - 1 / 2 := by
            filter_upwards [eventually_gt_nhds h1gt] with x hx
            simp [smoothRamp, not_le.mpr (lt_trans zero_lt_one hx), not_le.mpr hx]
          rw [show smoothRamp' u = 1 by simp [smoothRamp', not_le.mpr h0gt, not_le.mpr h1gt]]
          exact ((hasDerivAt_id u).sub_const (1 / 2)).congr_of_eventuallyEq hev

lemma hasDerivAt_smoothRamp' (u : ℝ) : HasDerivAt smoothRamp' (smoothRamp'' u) u := by
  by_cases h0 : u < 0
  · have hev : smoothRamp' =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
      filter_upwards [eventually_lt_nhds h0] with x hx; simp [smoothRamp', hx.le]
    rw [show smoothRamp'' u = 0 by simp [smoothRamp'', h0.le]]
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev
  · by_cases h0e : u = 0
    · subst h0e
      rw [show smoothRamp'' 0 = 0 by simp [smoothRamp'']]
      rw [hasDerivAt_iff_tendsto_slope_zero]
      refine squeeze_zero_norm' (a := fun t => 5 * |t|) ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))] with t ht
        simp only [zero_add, show smoothRamp' 0 = 0 by simp [smoothRamp'], sub_zero, smul_eq_mul,
          Real.norm_eq_abs, abs_mul, abs_inv]
        by_cases ht0 : t ≤ 0
        · simp [smoothRamp', ht0]
        · push Not at ht0
          rw [show smoothRamp' t = 3 * t ^ 2 - 2 * t ^ 3 by simp [smoothRamp', not_le.mpr ht0, ht.2.le],
            abs_of_pos ht0]
          have hb : |3 * t ^ 2 - 2 * t ^ 3| ≤ 5 * t ^ 2 := by
            rw [abs_le]; constructor <;> nlinarith [ht.2, sq_nonneg t]
          calc t⁻¹ * |3 * t ^ 2 - 2 * t ^ 3| ≤ t⁻¹ * (5 * t ^ 2) :=
                mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr ht0.le)
            _ = 5 * t := by field_simp
      · have : Tendsto (fun t : ℝ => 5 * |t|) (𝓝[≠] 0) (𝓝 (5 * |(0 : ℝ)|)) :=
          (continuous_abs.const_mul 5).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        simpa using this
    · have h0gt : 0 < u := lt_of_le_of_ne (not_lt.mp h0) (Ne.symm h0e)
      by_cases h1 : u < 1
      · have hev : smoothRamp' =ᶠ[𝓝 u] fun x => 3 * x ^ 2 - 2 * x ^ 3 := by
          filter_upwards [Ioo_mem_nhds h0gt h1] with x hx
          simp [smoothRamp', not_le.mpr hx.1, hx.2.le]
        rw [show smoothRamp'' u = 6 * u - 6 * u ^ 2 by simp [smoothRamp'', not_le.mpr h0gt, h1.le]]
        have hd : HasDerivAt (fun x : ℝ => 3 * x ^ 2 - 2 * x ^ 3) (6 * u - 6 * u ^ 2) u := by
          have := ((hasDerivAt_pow 2 u).const_mul 3).sub ((hasDerivAt_pow 3 u).const_mul 2)
          convert this using 1; ring
        exact hd.congr_of_eventuallyEq hev
      · by_cases h1e : u = 1
        · subst h1e
          rw [show smoothRamp'' 1 = 0 by simp [smoothRamp'']]
          rw [hasDerivAt_iff_tendsto_slope_zero]
          refine squeeze_zero_norm' (a := fun t => 5 * |t|) ?_ ?_
          · filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))] with t ht
            simp only [show smoothRamp' 1 = 1 by simp [smoothRamp']; norm_num, smul_eq_mul,
              Real.norm_eq_abs, abs_mul, abs_inv]
            by_cases ht0 : 0 ≤ t
            · rw [show smoothRamp' (1 + t) = 1 by
                unfold smoothRamp'; split_ifs with a b
                · linarith
                · have : t = 0 := by linarith
                  subst this; norm_num
                · rfl]
              simp
            · push Not at ht0
              have hxpos : 0 < 1 + t := by linarith [ht.1]
              have hxle1 : 1 + t ≤ 1 := by linarith
              rw [show smoothRamp' (1 + t) = 3 * (1 + t) ^ 2 - 2 * (1 + t) ^ 3 by
                simp [smoothRamp', not_le.mpr hxpos, hxle1]]
              have hfac : 3 * (1 + t) ^ 2 - 2 * (1 + t) ^ 3 - 1 = -(t ^ 2 * (3 + 2 * t)) := by ring
              rw [hfac, abs_neg, abs_mul, abs_pow]
              have hpoly : |3 + 2 * t| ≤ 5 := by rw [abs_le]; constructor <;> linarith [ht.1, ht0]
              have htpos : 0 < |t| := abs_pos.mpr ht0.ne
              calc |t|⁻¹ * (|t| ^ 2 * |3 + 2 * t|) ≤ |t|⁻¹ * (|t| ^ 2 * 5) := by gcongr
                _ = 5 * |t| := by field_simp
          · have : Tendsto (fun t : ℝ => 5 * |t|) (𝓝[≠] 0) (𝓝 (5 * |(0 : ℝ)|)) :=
              (continuous_abs.const_mul 5).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
            simpa using this
        · have h1gt : 1 < u := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h1e)
          have hev : smoothRamp' =ᶠ[𝓝 u] fun _ => (1 : ℝ) := by
            filter_upwards [eventually_gt_nhds h1gt] with x hx
            simp [smoothRamp', not_le.mpr (lt_trans zero_lt_one hx), not_le.mpr hx]
          rw [show smoothRamp'' u = 0 by simp [smoothRamp'', not_le.mpr h0gt, not_le.mpr h1gt]]
          exact (hasDerivAt_const u (1 : ℝ)).congr_of_eventuallyEq hev

lemma smoothRamp_nonneg (u : ℝ) : 0 ≤ smoothRamp u := by
  unfold smoothRamp; split_ifs with h1 h2
  · exact le_refl 0
  · push Not at h1; nlinarith [pow_nonneg h1.le 3]
  · push Not at h2; linarith

lemma smoothRamp'_nonneg (u : ℝ) : 0 ≤ smoothRamp' u := by
  unfold smoothRamp'; split_ifs with h1 h2
  · exact le_refl 0
  · push Not at h1; nlinarith [sq_nonneg u]
  · norm_num

lemma smoothRamp'_le_one (u : ℝ) : smoothRamp' u ≤ 1 := by
  unfold smoothRamp'; split_ifs with h1 h2
  · norm_num
  · push Not at h1
    have : 1 - (3 * u ^ 2 - 2 * u ^ 3) = (1 - u) ^ 2 * (1 + 2 * u) := by ring
    have : 0 ≤ (1 - u) ^ 2 * (1 + 2 * u) := mul_nonneg (sq_nonneg _) (by linarith)
    linarith
  · exact le_refl 1

lemma smoothRamp'_mono : Monotone smoothRamp' := by
  refine monotone_of_deriv_nonneg (fun u => (hasDerivAt_smoothRamp' u).differentiableAt) fun u => ?_
  rw [(hasDerivAt_smoothRamp' u).deriv]
  unfold smoothRamp''; split_ifs with h1 h2
  · exact le_refl 0
  · push Not at h1; nlinarith
  · exact le_refl 0

lemma smoothRamp''_abs_le (u : ℝ) : |smoothRamp'' u| ≤ 2 := by
  unfold smoothRamp''; split_ifs with h1 h2
  · norm_num
  · push Not at h1; rw [abs_le]; constructor <;> nlinarith [sq_nonneg (u - 1 / 2)]
  · norm_num

/-- Truncated smooth identity `psiK K y`: `-1/2` on `(-∞, -1]`, `y` on `[0, K]`, `K + 1/2` on `[K+1, ∞)`. -/
def psiK (K y : ℝ) : ℝ := smoothRamp (y + 1) - smoothRamp (y - K) - 1 / 2
def psiK' (K y : ℝ) : ℝ := smoothRamp' (y + 1) - smoothRamp' (y - K)
def psiK'' (K y : ℝ) : ℝ := smoothRamp'' (y + 1) - smoothRamp'' (y - K)

lemma hasDerivAt_psiK (K y : ℝ) : HasDerivAt (psiK K) (psiK' K y) y := by
  have h1 : HasDerivAt (fun t => smoothRamp (t + 1)) (smoothRamp' (y + 1)) y := by
    simpa only [Function.comp_def, id_eq, mul_one] using
      (hasDerivAt_smoothRamp (y + 1)).comp y ((hasDerivAt_id y).add_const 1)
  have h2 : HasDerivAt (fun t => smoothRamp (t - K)) (smoothRamp' (y - K)) y := by
    simpa only [Function.comp_def, id_eq, mul_one] using
      (hasDerivAt_smoothRamp (y - K)).comp y ((hasDerivAt_id y).sub_const K)
  exact (h1.sub h2).sub_const (1 / 2)

lemma hasDerivAt_psiK' (K y : ℝ) : HasDerivAt (psiK' K) (psiK'' K y) y := by
  have h1 : HasDerivAt (fun t => smoothRamp' (t + 1)) (smoothRamp'' (y + 1)) y := by
    simpa only [Function.comp_def, id_eq, mul_one] using
      (hasDerivAt_smoothRamp' (y + 1)).comp y ((hasDerivAt_id y).add_const 1)
  have h2 : HasDerivAt (fun t => smoothRamp' (t - K)) (smoothRamp'' (y - K)) y := by
    simpa only [Function.comp_def, id_eq, mul_one] using
      (hasDerivAt_smoothRamp' (y - K)).comp y ((hasDerivAt_id y).sub_const K)
  exact h1.sub h2

lemma psiK_eq_self {K y : ℝ} (hy0 : 0 ≤ y) (hyK : y ≤ K) : psiK K y = y := by
  unfold psiK smoothRamp
  have h1 : ¬(y + 1 ≤ 0) := by linarith
  have h2 : y - K ≤ 0 := by linarith
  by_cases h1e : y + 1 ≤ 1
  · have hy : y = 0 := by linarith
    subst hy
    have hK0 : -K ≤ 0 := by linarith
    simp [hK0]; norm_num
  · simp [h1, h1e, h2]; ring

lemma psiK'_eq_one {K y : ℝ} (hy0 : 0 ≤ y) (hyK : y ≤ K) : psiK' K y = 1 := by
  unfold psiK' smoothRamp'
  have h1 : ¬(y + 1 ≤ 0) := by linarith
  have h2 : y - K ≤ 0 := by linarith
  by_cases h1e : y + 1 ≤ 1
  · have hy : y = 0 := by linarith
    subst hy
    have hK0 : -K ≤ 0 := by linarith
    simp [hK0]; norm_num
  · simp [h1, h1e, h2]

lemma psiK'_nonneg {K : ℝ} (hK : 0 ≤ K) (y : ℝ) : 0 ≤ psiK' K y := by
  unfold psiK'
  have : smoothRamp' (y - K) ≤ smoothRamp' (y + 1) := smoothRamp'_mono (by linarith)
  linarith

lemma psiK'_le_one {K : ℝ} (y : ℝ) : psiK' K y ≤ 1 := by
  unfold psiK'
  linarith [smoothRamp'_le_one (y + 1), smoothRamp'_nonneg (y - K)]

lemma psiK''_abs_le (K y : ℝ) : |psiK'' K y| ≤ 4 := by
  unfold psiK''
  calc |smoothRamp'' (y + 1) - smoothRamp'' (y - K)|
      ≤ |smoothRamp'' (y + 1)| + |smoothRamp'' (y - K)| := abs_sub _ _
    _ ≤ 2 + 2 := add_le_add (smoothRamp''_abs_le _) (smoothRamp''_abs_le _)
    _ = 4 := by norm_num

lemma psiK_bounds_nonneg {K y : ℝ} (hK : 0 ≤ K) (hy : 0 ≤ y) :
    0 ≤ psiK K y ∧ psiK K y ≤ y ∧ psiK K y ≤ K + 1 / 2 := by
  have hr1 : smoothRamp (y + 1) = y + 1 / 2 := by
    unfold smoothRamp
    by_cases hy0 : y = 0
    · subst hy0; norm_num
    · have hgt : 1 < y + 1 := by linarith [lt_of_le_of_ne hy (Ne.symm hy0)]
      simp [not_le.mpr (lt_trans zero_lt_one hgt), not_le.mpr hgt]; ring
  have hpsi : psiK K y = y - smoothRamp (y - K) := by unfold psiK; rw [hr1]; ring
  rw [hpsi]
  refine ⟨?_, by linarith [smoothRamp_nonneg (y - K)], ?_⟩
  · have hle : smoothRamp (y - K) ≤ y := by
      unfold smoothRamp; split_ifs with a b
      · exact hy
      · push Not at a
        have h1 : (y - K) ^ 3 ≤ y - K := by
          have : (y - K) * (1 - (y - K)) * (1 + (y - K)) ≥ 0 := by
            have := sub_nonneg.mpr b; positivity
          nlinarith
        have h2 : 0 ≤ (y - K) ^ 4 / 2 := by positivity
        linarith
      · push Not at b; linarith
    linarith
  · have hge : y - K - 1 / 2 ≤ smoothRamp (y - K) := by
      unfold smoothRamp; split_ifs with a b
      · linarith
      · push Not at a
        have hfac : (y - K) ^ 3 - (y - K) ^ 4 / 2 - (y - K - 1 / 2) =
            (1 - (y - K)) ^ 3 * (1 + (y - K)) / 2 := by ring
        have hpos : 0 ≤ (1 - (y - K)) ^ 3 * (1 + (y - K)) / 2 := by
          have := sub_nonneg.mpr b; positivity
        linarith
      · exact le_refl _
    linarith

lemma psiK_abs_le {K : ℝ} (hK : 0 ≤ K) (y : ℝ) : |psiK K y| ≤ K + 1 := by
  have hmono : Monotone (psiK K) :=
    monotone_of_deriv_nonneg (fun t => (hasDerivAt_psiK K t).differentiableAt) fun t => by
      rw [(hasDerivAt_psiK K t).deriv]; exact psiK'_nonneg hK t
  have hlow : -(1 / 2) ≤ psiK K y := by
    by_cases hy : y ≤ -1
    · have h1 : y + 1 ≤ 0 := by linarith
      have h2 : y - K ≤ 0 := by linarith
      unfold psiK; simp [smoothRamp, h1, h2]
    · push Not at hy
      have := hmono hy.le
      have hval : psiK K (-1) = -(1 / 2) := by
        unfold psiK; simp [smoothRamp, show -1 - K ≤ 0 by linarith]
      linarith
  have hhigh : psiK K y ≤ K + 1 / 2 := by
    by_cases hy : 0 ≤ y
    · exact (psiK_bounds_nonneg hK hy).2.2
    · push Not at hy
      have := hmono hy.le
      rw [psiK_eq_self (le_refl 0) hK] at this
      linarith
  rw [abs_le]; constructor <;> linarith

/-! ### 4. Main Theorem: `klsConstant_ge_sqrt_two_pi` via `Exp(1) - 1` -/

/-- Shifted standard exponential probability measure `Exp(1) - 1` on `(-1, ∞)`. -/
def expShift1 : Measure ℝ :=
  volume.withDensity (fun x => (Set.Ioi (-1 : ℝ)).indicator
    (fun y => ENNReal.ofReal (Real.exp (-(y + 1)))) x)

lemma isProbabilityMeasure_expShift1 : IsProbabilityMeasure expShift1 := by
  refine ⟨?_⟩
  unfold expShift1
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_indicator measurableSet_Ioi]
  have hint : IntegrableOn (fun y : ℝ => Real.exp (-(y + 1))) (Set.Ioi (-1)) := by
    rw [← integrable_indicator_iff measurableSet_Ioi]
    have h1 : Integrable ((Set.Ioi (0 : ℝ)).indicator (fun z : ℝ => Real.exp (-1 * z))) volume :=
      (integrable_indicator_iff measurableSet_Ioi).mpr (exp_neg_integrableOn_Ioi 0 zero_lt_one)
    have h2 := ((MeasureTheory.measurePreserving_add_right (volume : Measure ℝ) (1 : ℝ)).integrable_comp_emb
      (MeasurableEquiv.addRight (1 : ℝ)).measurableEmbedding).mpr h1
    have hEq : ((Set.Ioi (0 : ℝ)).indicator (fun z : ℝ => Real.exp (-1 * z))) ∘
        ⇑(MeasurableEquiv.addRight (1 : ℝ)) =
        (Set.Ioi (-1 : ℝ)).indicator (fun y => Real.exp (-(y + 1))) := by
      ext y
      simp only [Function.comp_def, MeasurableEquiv.coe_addRight]
      by_cases hy : y ∈ Set.Ioi (-1 : ℝ)
      · have ht : y + 1 ∈ Set.Ioi (0 : ℝ) := by simp only [Set.mem_Ioi] at hy ⊢; linarith
        rw [Set.indicator_of_mem ht, Set.indicator_of_mem hy]; ring_nf
      · have ht : y + 1 ∉ Set.Ioi (0 : ℝ) := by simp only [Set.mem_Ioi] at hy ⊢; linarith
        rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem hy]
    rwa [← hEq]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  have hshift : ∫ y in Set.Ioi (-1 : ℝ), Real.exp (-(y + 1)) =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-1 * t) := by
    have := MeasureTheory.integral_add_right_eq_self (μ := volume)
      (fun t : ℝ => (Set.Ioi (0 : ℝ)).indicator (fun z => Real.exp (-1 * z)) t) 1
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi] at *
    rw [← this]
    congr 1; ext y
    by_cases hy : y ∈ Set.Ioi (-1 : ℝ)
    · have ht : y + 1 ∈ Set.Ioi (0 : ℝ) := by simp only [Set.mem_Ioi] at hy ⊢; linarith
      rw [Set.indicator_of_mem hy, Set.indicator_of_mem ht]; ring_nf
    · have ht : y + 1 ∉ Set.Ioi (0 : ℝ) := by simp only [Set.mem_Ioi] at hy ⊢; linarith
      rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem ht]
  rw [hshift, integral_Ioi_exp_neg_mul zero_lt_one]
  simp

lemma integral_expShift1_eq {g : ℝ → ℝ} :
    ∫ x, g x ∂expShift1 = ∫ y in Set.Ioi (0 : ℝ), g (y - 1) * Real.exp (-y) := by
  let f : ℝ → ℝ≥0∞ := (Set.Ioi (-1 : ℝ)).indicator (fun y => ENNReal.ofReal (Real.exp (-(y + 1))))
  have hf_meas : Measurable f :=
    (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (measurable_id.add measurable_const).neg)).indicator measurableSet_Ioi
  have hf_lt : ∀ᵐ x ∂volume, f x < ⊤ := ae_of_all _ fun x => by
    dsimp only [f]; by_cases hx : x ∈ Set.Ioi (-1 : ℝ) <;> simp [hx]
  rw [expShift1, integral_withDensity_eq_integral_toReal_smul hf_meas hf_lt]
  have hEq : (fun x : ℝ => (f x).toReal • g x) =
      (Set.Ioi (-1 : ℝ)).indicator (fun x => g x * Real.exp (-(x + 1))) := by
    ext x; dsimp only [f]
    by_cases hx : x ∈ Set.Ioi (-1 : ℝ)
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, ENNReal.toReal_ofReal (Real.exp_pos _).le,
        smul_eq_mul, mul_comm]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]; simp
  rw [hEq]
  have hshift := MeasureTheory.integral_add_right_eq_self (μ := volume)
    (fun t : ℝ => (Set.Ioi (0 : ℝ)).indicator (fun y => g (y - 1) * Real.exp (-y)) t) 1
  have hcongr : (Set.Ioi (-1 : ℝ)).indicator (fun x => g x * Real.exp (-(x + 1))) =
      fun x => (Set.Ioi (0 : ℝ)).indicator (fun y => g (y - 1) * Real.exp (-y)) (x + 1) := by
    ext x
    by_cases hx : x ∈ Set.Ioi (-1 : ℝ)
    · have ht : x + 1 ∈ Set.Ioi (0 : ℝ) := by simp only [Set.mem_Ioi] at hx ⊢; linarith
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem ht]; simp
    · have ht : x + 1 ∉ Set.Ioi (0 : ℝ) := by simp only [Set.mem_Ioi] at hx ⊢; linarith
      rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem ht]
  rw [hcongr, hshift, integral_indicator measurableSet_Ioi]

lemma integrable_expShift1_iff {g : ℝ → ℝ} :
    Integrable g expShift1 ↔ IntegrableOn (fun y : ℝ => g (y - 1) * Real.exp (-y)) (Set.Ioi 0) := by
  let f : ℝ → ℝ≥0∞ := (Set.Ioi (-1 : ℝ)).indicator (fun y => ENNReal.ofReal (Real.exp (-(y + 1))))
  have hf_meas : Measurable f :=
    (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (measurable_id.add measurable_const).neg)).indicator measurableSet_Ioi
  have hf_lt : ∀ᵐ x ∂volume, f x < ⊤ := ae_of_all _ fun x => by
    dsimp only [f]; by_cases hx : x ∈ Set.Ioi (-1 : ℝ) <;> simp [hx]
  rw [expShift1, integrable_withDensity_iff_integrable_smul' hf_meas hf_lt]
  have hEq : (fun x : ℝ => (f x).toReal • g x) =
      (Set.Ioi (-1 : ℝ)).indicator (fun x => g x * Real.exp (-(x + 1))) := by
    ext x; dsimp only [f]
    by_cases hx : x ∈ Set.Ioi (-1 : ℝ)
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, ENNReal.toReal_ofReal (Real.exp_pos _).le,
        smul_eq_mul, mul_comm]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]; simp
  rw [hEq, ← integrable_indicator_iff measurableSet_Ioi]
  have hcomp := (MeasureTheory.measurePreserving_add_right (volume : Measure ℝ) (1 : ℝ)).integrable_comp_emb
    (g := (Set.Ioi (0 : ℝ)).indicator (fun y : ℝ => g (y - 1) * Real.exp (-y)))
    (MeasurableEquiv.addRight (1 : ℝ)).measurableEmbedding
  have hEq2 : (Set.Ioi (-1 : ℝ)).indicator (fun x => g x * Real.exp (-(x + 1))) =
      ((Set.Ioi (0 : ℝ)).indicator (fun y => g (y - 1) * Real.exp (-y))) ∘
        (fun x : ℝ => x + 1) := by
    ext x
    simp only [Function.comp_def]
    by_cases hx : x ∈ Set.Ioi (-1 : ℝ)
    · have ht : x + 1 ∈ Set.Ioi (0 : ℝ) := by simp only [Set.mem_Ioi] at hx ⊢; linarith
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem ht]; simp
    · have ht : x + 1 ∉ Set.Ioi (0 : ℝ) := by simp only [Set.mem_Ioi] at hx ⊢; linarith
      rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem ht]
  rw [hEq2, hcomp, integrable_indicator_iff measurableSet_Ioi]

lemma isLogConcave_expShift1_prod (n : ℕ) : IsLogConcave (prodMeasureEuclid expShift1 n) := by
  have : IsProbabilityMeasure expShift1 := isProbabilityMeasure_expShift1
  refine isLogConcave_prodMeasureEuclid (V1 := fun x : ℝ => x + 1)
    measurableSet_Ioi (convex_Ioi (-1))
    (measurable_id.add_const 1) ?_ expShift1 rfl n
  refine ⟨convex_Ioi (-1), fun x _ y _ a b _ _ hab => ?_⟩
  simp only [smul_eq_mul]; nlinarith

lemma isIsotropic_expShift1_prod (n : ℕ) : IsIsotropic (prodMeasureEuclid expShift1 n) := by
  have : IsProbabilityMeasure expShift1 := isProbabilityMeasure_expShift1
  have i0 : IntegrableOn (fun y : ℝ => Real.exp (-y)) (Set.Ioi 0) := by
    simpa using exp_neg_integrableOn_Ioi (0 : ℝ) zero_lt_one
  have i1 : IntegrableOn (fun y : ℝ => y * Real.exp (-y)) (Set.Ioi 0) := by
    simpa using integrableOn_Ioi_mul_exp_neg_mul zero_lt_one
  have i2 : IntegrableOn (fun y : ℝ => y ^ 2 * Real.exp (-y)) (Set.Ioi 0) := by
    simpa using integrableOn_Ioi_sq_mul_exp_neg_mul zero_lt_one
  have e0 : ∫ y in Set.Ioi (0 : ℝ), Real.exp (-y) = 1 := by
    simpa using integral_Ioi_exp_neg_mul zero_lt_one
  have e1 : ∫ y in Set.Ioi (0 : ℝ), y * Real.exp (-y) = 1 := by
    simpa using integral_Ioi_mul_exp_neg_mul zero_lt_one
  have e2 : ∫ y in Set.Ioi (0 : ℝ), y ^ 2 * Real.exp (-y) = 2 := by
    simpa using integral_Ioi_sq_mul_exp_neg_mul zero_lt_one
  refine isIsotropic_prodMeasureEuclid ?_ ?_ ?_ ?_ n
  · rw [integrable_expShift1_iff]
    have : (fun y : ℝ => (y - 1) * Real.exp (-y)) = fun y => y * Real.exp (-y) - Real.exp (-y) := by
      ext y; ring
    rw [this]; exact i1.sub i0
  · rw [integral_expShift1_eq]
    have : (fun y : ℝ => (y - 1) * Real.exp (-y)) = fun y => y * Real.exp (-y) - Real.exp (-y) := by
      ext y; ring
    rw [this, integral_sub i1 i0, e1, e0, sub_self]
  · rw [integrable_expShift1_iff]
    have : (fun y : ℝ => (y - 1) ^ 2 * Real.exp (-y)) =
        fun y => (y ^ 2 * Real.exp (-y) - 2 * (y * Real.exp (-y))) + Real.exp (-y) := by
      ext y; ring
    rw [this]; exact (i2.sub (i1.const_mul 2)).add i0
  · rw [integral_expShift1_eq]
    have i21 : IntegrableOn (fun y : ℝ => y ^ 2 * Real.exp (-y) - 2 * (y * Real.exp (-y))) (Set.Ioi 0) :=
      i2.sub (i1.const_mul 2)
    have : (fun y : ℝ => (y - 1) ^ 2 * Real.exp (-y)) =
        fun y => (y ^ 2 * Real.exp (-y) - 2 * (y * Real.exp (-y))) + Real.exp (-y) := by
      ext y; ring
    rw [this, integral_add i21 i0, integral_sub i2 (i1.const_mul 2),
      integral_const_mul, e2, e1, e0]
    norm_num

theorem klsConstant_ge_sqrt_two_pi :
    ENNReal.ofReal (Real.sqrt (2 * Real.pi)) ≤ klsConstant := by
  have : IsProbabilityMeasure expShift1 := isProbabilityMeasure_expShift1
  -- For every α ∈ (0, 1/2), prove √(π/2) / (1 - α) ≤ klsConstant
  have halpha : ∀ α : ℝ, 0 < α → α < 1 / 2 →
      ENNReal.ofReal (Real.sqrt (Real.pi / 2) / (1 - α)) ≤ klsConstant := fun α hα0 hα1 => by
    -- For each K : ℕ (K ≥ 1), define h_K(x) = exp (α * psiK K (x + 1))
    let h_K : ℕ → ℝ → ℝ := fun K x => Real.exp (α * psiK K (x + 1))
    let h'_K : ℕ → ℝ → ℝ := fun K x => α * psiK' K (x + 1) * Real.exp (α * psiK K (x + 1))
    let h''_K : ℕ → ℝ → ℝ := fun K x =>
      (α * psiK'' K (x + 1) + (α * psiK' K (x + 1)) ^ 2) * Real.exp (α * psiK K (x + 1))
    -- Limits as K → ∞ via DCT
    have hlim_m1 : Tendsto (fun K : ℕ => ∫ x, h_K K x ∂expShift1) atTop (𝓝 (1 / (1 - α))) := by
      simp_rw [integral_expShift1_eq]
      have hEq : ∀ K : ℕ, (fun y : ℝ => h_K K (y - 1) * Real.exp (-y)) =
          fun y => Real.exp (α * psiK K y) * Real.exp (-y) := fun K => by
        ext y; simp [h_K]
      simp_rw [hEq]
      have htarget : ∫ y in Set.Ioi (0 : ℝ), Real.exp (-(1 - α) * y) = 1 / (1 - α) :=
        integral_Ioi_exp_neg_mul (by linarith)
      rw [← htarget]
      refine tendsto_integral_of_dominated_convergence (bound := fun y => Real.exp (-(1 - α) * y))
        ?_ (exp_neg_integrableOn_Ioi 0 (by linarith)) ?_ ?_
      · intro K
        exact ((Real.continuous_exp.comp (continuous_const.mul
          (continuous_iff_continuousAt.mpr fun t => (hasDerivAt_psiK K t).continuousAt))).mul
          (Real.continuous_exp.comp continuous_neg)).aestronglyMeasurable
      · intro K
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le),
          ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hle := (psiK_bounds_nonneg (Nat.cast_nonneg K) (le_of_lt hy)).2.1
        nlinarith
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        have hev : ∀ᶠ K : ℕ in atTop, Real.exp (α * psiK K y) * Real.exp (-y) =
            Real.exp (-(1 - α) * y) := by
          filter_upwards [eventually_ge_atTop (Nat.ceil y)] with K hK
          have hyK : y ≤ (K : ℝ) := (Nat.le_ceil y).trans (by exact_mod_cast hK)
          rw [psiK_eq_self (le_of_lt hy) hyK, ← Real.exp_add]; congr 1; ring
        exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
    have hlim_m2 : Tendsto (fun K : ℕ => ∫ x, (h_K K x) ^ 2 ∂expShift1) atTop (𝓝 (1 / (1 - 2 * α))) := by
      simp_rw [integral_expShift1_eq]
      have hEq : ∀ K : ℕ, (fun y : ℝ => (h_K K (y - 1)) ^ 2 * Real.exp (-y)) =
          fun y => Real.exp (2 * α * psiK K y) * Real.exp (-y) := fun K => by
        ext y; simp only [h_K, sub_add_cancel, sq, ← Real.exp_add]; congr 2; ring
      simp_rw [hEq]
      have htarget : ∫ y in Set.Ioi (0 : ℝ), Real.exp (-(1 - 2 * α) * y) = 1 / (1 - 2 * α) :=
        integral_Ioi_exp_neg_mul (by linarith)
      rw [← htarget]
      refine tendsto_integral_of_dominated_convergence (bound := fun y => Real.exp (-(1 - 2 * α) * y))
        ?_ (exp_neg_integrableOn_Ioi 0 (by linarith)) ?_ ?_
      · intro K
        exact ((Real.continuous_exp.comp (continuous_const.mul
          (continuous_iff_continuousAt.mpr fun t => (hasDerivAt_psiK K t).continuousAt))).mul
          (Real.continuous_exp.comp continuous_neg)).aestronglyMeasurable
      · intro K
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le),
          ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hle := (psiK_bounds_nonneg (Nat.cast_nonneg K) (le_of_lt hy)).2.1
        nlinarith
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        have hev : ∀ᶠ K : ℕ in atTop, Real.exp (2 * α * psiK K y) * Real.exp (-y) =
            Real.exp (-(1 - 2 * α) * y) := by
          filter_upwards [eventually_ge_atTop (Nat.ceil y)] with K hK
          have hyK : y ≤ (K : ℝ) := (Nat.le_ceil y).trans (by exact_mod_cast hK)
          rw [psiK_eq_self (le_of_lt hy) hyK, ← Real.exp_add]; congr 1; ring
        exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
    have hlim_D2 : Tendsto (fun K : ℕ => ∫ x, (h'_K K x) ^ 2 ∂expShift1) atTop
        (𝓝 (α ^ 2 / (1 - 2 * α))) := by
      simp_rw [integral_expShift1_eq]
      have hEq : ∀ K : ℕ, (fun y : ℝ => (h'_K K (y - 1)) ^ 2 * Real.exp (-y)) =
          fun y => (α * psiK' K y) ^ 2 * Real.exp (2 * α * psiK K y) * Real.exp (-y) := fun K => by
        ext y; simp only [h'_K, sub_add_cancel]
        have hexp : (Real.exp (α * psiK K y)) ^ 2 = Real.exp (2 * α * psiK K y) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        rw [mul_pow, hexp]
      simp_rw [hEq]
      have htarget : ∫ y in Set.Ioi (0 : ℝ), α ^ 2 * Real.exp (-(1 - 2 * α) * y) =
          α ^ 2 / (1 - 2 * α) := by
        rw [integral_const_mul, integral_Ioi_exp_neg_mul (by linarith)]; ring
      rw [← htarget]
      refine tendsto_integral_of_dominated_convergence
        (bound := fun y => α ^ 2 * Real.exp (-(1 - 2 * α) * y))
        ?_ ((exp_neg_integrableOn_Ioi 0 (by linarith)).const_mul (α ^ 2)) ?_ ?_
      · intro K
        have hc1 : Continuous (psiK K) := continuous_iff_continuousAt.mpr fun t => (hasDerivAt_psiK K t).continuousAt
        have hc2 : Continuous (psiK' K) := continuous_iff_continuousAt.mpr fun t => (hasDerivAt_psiK' K t).continuousAt
        exact ((((continuous_const.mul hc2).pow 2).mul
          (Real.continuous_exp.comp (continuous_const.mul hc1))).mul
          (Real.continuous_exp.comp continuous_neg)).aestronglyMeasurable
      · intro K
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        have hnn : 0 ≤ (α * psiK' K y) ^ 2 * Real.exp (2 * α * psiK K y) * Real.exp (-y) := by positivity
        rw [Real.norm_eq_abs, abs_of_nonneg hnn, mul_assoc, ← Real.exp_add]
        have hp' : (α * psiK' K y) ^ 2 ≤ α ^ 2 := by
          rw [mul_pow]
          have h1 : (psiK' K y) ^ 2 ≤ 1 := by
            have := psiK'_nonneg (Nat.cast_nonneg K) y
            have := psiK'_le_one (K := K) y
            nlinarith
          nlinarith [sq_nonneg α]
        have hexp : Real.exp (2 * α * psiK K y + -y) ≤ Real.exp (-(1 - 2 * α) * y) := by
          refine Real.exp_le_exp.mpr ?_
          have hle := (psiK_bounds_nonneg (Nat.cast_nonneg K) (le_of_lt hy)).2.1
          nlinarith
        exact mul_le_mul hp' hexp (Real.exp_pos _).le (sq_nonneg α)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        have hev : ∀ᶠ K : ℕ in atTop,
            (α * psiK' K y) ^ 2 * Real.exp (2 * α * psiK K y) * Real.exp (-y) =
            α ^ 2 * Real.exp (-(1 - 2 * α) * y) := by
          filter_upwards [eventually_ge_atTop (Nat.ceil y)] with K hK
          have hyK : y ≤ (K : ℝ) := (Nat.le_ceil y).trans (by exact_mod_cast hK)
          rw [psiK_eq_self (le_of_lt hy) hyK, psiK'_eq_one (le_of_lt hy) hyK, mul_one,
            mul_assoc, ← Real.exp_add]
          congr 2; ring
        exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
    -- Variance identity: ∫ (h_K - μ)^2 = ∫ h_K^2 - (∫ h_K)^2
    have hvar_eq : ∀ K : ℕ,
        ∫ x, (h_K K x - ∫ y, h_K K y ∂expShift1) ^ 2 ∂expShift1 =
        (∫ x, (h_K K x) ^ 2 ∂expShift1) - (∫ y, h_K K y ∂expShift1) ^ 2 := fun K => by
      set μK := ∫ y, h_K K y ∂expShift1
      have hc : Continuous (h_K K) :=
        Real.continuous_exp.comp (continuous_const.mul
          ((continuous_iff_continuousAt.mpr fun t => (hasDerivAt_psiK K t).continuousAt).comp
            (continuous_id.add continuous_const)))
      have hb : ∀ x, |h_K K x| ≤ Real.exp (α * (K + 1)) := fun x => by
        rw [abs_of_pos (Real.exp_pos _)]
        refine Real.exp_le_exp.mpr ?_
        have := (abs_le.mp (psiK_abs_le (Nat.cast_nonneg K) (x + 1))).2
        nlinarith
      have i1 : Integrable (h_K K) expShift1 :=
        Integrable.of_bound hc.aestronglyMeasurable (Real.exp (α * (K + 1)))
          (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hb x)
      have i2 : Integrable (fun x => (h_K K x) ^ 2) expShift1 :=
        Integrable.of_bound (hc.pow 2).aestronglyMeasurable ((Real.exp (α * (K + 1))) ^ 2)
          (ae_of_all _ fun x => by
            rw [Real.norm_eq_abs, abs_pow]
            exact pow_le_pow_left₀ (abs_nonneg _) (hb x) 2)
      have i21 : Integrable (fun x => (h_K K x) ^ 2 - (2 * μK) * h_K K x) expShift1 :=
        i2.sub (i1.const_mul _)
      have hsub : (fun x => (h_K K x - μK) ^ 2) =
          fun x => ((h_K K x) ^ 2 - (2 * μK) * h_K K x) + μK ^ 2 := by ext x; ring
      rw [hsub, integral_add i21 (integrable_const _),
        integral_sub i2 (i1.const_mul _), integral_const_mul, integral_const]
      simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
      change ∫ x, (h_K K x) ^ 2 ∂expShift1 - 2 * μK * μK + μK ^ 2 = _
      ring
    have hlim_var : Tendsto (fun K : ℕ => ∫ x, (h_K K x - ∫ y, h_K K y ∂expShift1) ^ 2 ∂expShift1)
        atTop (𝓝 (α ^ 2 / ((1 - 2 * α) * (1 - α) ^ 2))) := by
      simp_rw [hvar_eq]
      have h1 := hlim_m2.sub (hlim_m1.pow 2)
      have hEq : 1 / (1 - 2 * α) - (1 / (1 - α)) ^ 2 = α ^ 2 / ((1 - 2 * α) * (1 - α) ^ 2) := by
        have hne1 : 1 - 2 * α ≠ 0 := by linarith
        have hne2 : 1 - α ≠ 0 := by linarith
        field_simp; ring
      rwa [hEq] at h1
    have hvar_pos : 0 < α ^ 2 / ((1 - 2 * α) * (1 - α) ^ 2) := by
      have : 0 < 1 - 2 * α := by linarith
      have : 0 < 1 - α := by linarith
      positivity
    have hD2_pos : 0 < α ^ 2 / (1 - 2 * α) := by
      have : 0 < 1 - 2 * α := by linarith
      positivity
    -- Ratio √(π/2) * (σ_K / D_K) → √(π/2) / (1 - α)
    have hlim_ratio : Tendsto (fun K : ℕ =>
        Real.sqrt (Real.pi / 2) *
          (Real.sqrt (∫ x, (h_K K x - ∫ y, h_K K y ∂expShift1) ^ 2 ∂expShift1) /
            Real.sqrt (∫ x, (h'_K K x) ^ 2 ∂expShift1)))
        atTop (𝓝 (Real.sqrt (Real.pi / 2) / (1 - α))) := by
      have hnum := Real.continuous_sqrt.continuousAt.tendsto.comp hlim_var
      have hden := Real.continuous_sqrt.continuousAt.tendsto.comp hlim_D2
      have hdiv := hnum.div hden (Real.sqrt_pos.mpr hD2_pos).ne'
      have hmul := hdiv.const_mul (Real.sqrt (Real.pi / 2))
      have hEq : Real.sqrt (Real.pi / 2) *
          (Real.sqrt (α ^ 2 / ((1 - 2 * α) * (1 - α) ^ 2)) / Real.sqrt (α ^ 2 / (1 - 2 * α))) =
          Real.sqrt (Real.pi / 2) / (1 - α) := by
        have h1 : α ^ 2 / ((1 - 2 * α) * (1 - α) ^ 2) =
            (α ^ 2 / (1 - 2 * α)) * ((1 - α)⁻¹) ^ 2 := by
          have hne1 : 1 - 2 * α ≠ 0 := by linarith
          have hne2 : 1 - α ≠ 0 := by linarith
          field_simp
        rw [h1, Real.sqrt_mul hD2_pos.le, Real.sqrt_sq (inv_nonneg.mpr (by linarith))]
        have hne : Real.sqrt (α ^ 2 / (1 - 2 * α)) ≠ 0 := (Real.sqrt_pos.mpr hD2_pos).ne'
        field_simp
      rwa [hEq] at hmul
    -- For all sufficiently large K, σ_K > 0 and D_K > 0, so lifting applies!
    have hev_bound : ∀ᶠ K : ℕ in atTop,
        ENNReal.ofReal (Real.sqrt (Real.pi / 2) *
          (Real.sqrt (∫ x, (h_K K x - ∫ y, h_K K y ∂expShift1) ^ 2 ∂expShift1) /
            Real.sqrt (∫ x, (h'_K K x) ^ 2 ∂expShift1))) ≤ klsConstant := by
      have ev1 := hlim_var.eventually (lt_mem_nhds hvar_pos)
      have ev2 := hlim_D2.eventually (lt_mem_nhds hD2_pos)
      filter_upwards [ev1, ev2] with K hKv hKD
      have hd1 : ∀ x, HasDerivAt (h_K K) (h'_K K x) x := fun x => by
        have hpsi : HasDerivAt (fun t => psiK K (t + 1)) (psiK' K (x + 1)) x := by
          simpa only [Function.comp_def, id_eq, mul_one] using
            (hasDerivAt_psiK K (x + 1)).comp x ((hasDerivAt_id x).add_const 1)
        have hexp := (hpsi.const_mul α).exp
        convert hexp using 1; dsimp only [h'_K]; ring
      have hd2 : ∀ x, HasDerivAt (h'_K K) (h''_K K x) x := fun x => by
        have hpsi' : HasDerivAt (fun t => psiK' K (t + 1)) (psiK'' K (x + 1)) x := by
          simpa only [Function.comp_def, id_eq, mul_one] using
            (hasDerivAt_psiK' K (x + 1)).comp x ((hasDerivAt_id x).add_const 1)
        have hprod := (hpsi'.const_mul α).mul (hd1 x)
        convert hprod using 1; dsimp only [h'_K, h''_K]; ring
      let B := Real.exp (α * (K + 1))
      have hB : 0 ≤ B := (Real.exp_pos _).le
      have hBh : ∀ x, |h_K K x| ≤ B := fun x => by
        rw [abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr (by nlinarith [(abs_le.mp (psiK_abs_le (Nat.cast_nonneg K) (x + 1))).2])
      have hL' : ∀ x, |h'_K K x| ≤ α * B := fun x => by
        dsimp only [h'_K]
        rw [abs_mul, abs_mul, abs_of_pos hα0, abs_of_nonneg (psiK'_nonneg (Nat.cast_nonneg K) _),
          abs_of_pos (Real.exp_pos _)]
        have h1 : α * psiK' K (x + 1) ≤ α := by nlinarith [psiK'_le_one (K := K) (x + 1)]
        have h2 : Real.exp (α * psiK K (x + 1)) ≤ B := by simpa [h_K, abs_of_pos (Real.exp_pos _)] using hBh x
        exact mul_le_mul h1 h2 (Real.exp_pos _).le hα0.le
      have hM2 : ∀ x, |h''_K K x| ≤ (4 * α + α ^ 2) * B := fun x => by
        dsimp only [h''_K]
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        have h1 : |α * psiK'' K (x + 1) + (α * psiK' K (x + 1)) ^ 2| ≤ 4 * α + α ^ 2 := by
          calc _ ≤ |α * psiK'' K (x + 1)| + |(α * psiK' K (x + 1)) ^ 2| := abs_add_le _ _
            _ = α * |psiK'' K (x + 1)| + α ^ 2 * (psiK' K (x + 1)) ^ 2 := by
                rw [abs_mul, abs_of_pos hα0, mul_pow, abs_mul, abs_of_nonneg (sq_nonneg α),
                  abs_of_nonneg (sq_nonneg (psiK' K (x + 1)))]
            _ ≤ α * 4 + α ^ 2 * 1 := by
                have hp2 : (psiK' K (x + 1)) ^ 2 ≤ 1 := by
                  nlinarith [psiK'_nonneg (Nat.cast_nonneg K) (x + 1), psiK'_le_one (K := K) (x + 1)]
                nlinarith [psiK''_abs_le K (x + 1), hp2, sq_nonneg α]
            _ = 4 * α + α ^ 2 := by ring
        have h2 : Real.exp (α * psiK K (x + 1)) ≤ B := by simpa [h_K, abs_of_pos (Real.exp_pos _)] using hBh x
        exact mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
      have hlift := lifting_invCheegerConst_ge (ν := expShift1)
        hB (by positivity) (by positivity) hd1 hd2 hBh hL' hM2
        (Real.sqrt_pos.mpr hKv) (Real.sqrt_pos.mpr hKD)
      refine hlift.trans ?_
      refine iSup_le fun n => iSup_le fun hn => ?_
      exact le_iSup₂_of_le n hn
        (le_iSup₂_of_le (prodMeasureEuclid expShift1 n) (isLogConcave_expShift1_prod n)
          (le_iSup_of_le (isIsotropic_expShift1_prod n) (le_refl _)))
    exact le_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim_ratio) hev_bound
  -- Take α → (1/2)⁻
  have hlim_end : Tendsto (fun α : ℝ => ENNReal.ofReal (Real.sqrt (Real.pi / 2) / (1 - α)))
      (𝓝[<] (1 / 2 : ℝ)) (𝓝 (ENNReal.ofReal (Real.sqrt (2 * Real.pi)))) := by
    have hreal : Tendsto (fun α : ℝ => Real.sqrt (Real.pi / 2) / (1 - α))
        (𝓝[<] (1 / 2 : ℝ)) (𝓝 (Real.sqrt (Real.pi / 2) / (1 - 1 / 2))) :=
      (ContinuousAt.div continuousAt_const (continuousAt_const.sub continuousAt_id) (by norm_num)).tendsto.mono_left
        nhdsWithin_le_nhds
    have hEq : Real.sqrt (Real.pi / 2) / (1 - 1 / 2 : ℝ) = Real.sqrt (2 * Real.pi) := by
      have hpi := Real.pi_pos
      rw [Real.sqrt_div hpi.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hs2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp; nlinarith [hs2]
    rw [hEq] at hreal
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
  refine le_of_tendsto hlim_end ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1 / 2)] with α hα
  exact halpha α hα.1 hα.2

/-! ### 5. Centrally Symmetric Theorem: `klsConstantSym_ge_sqrt_pi` via Isotropic Laplace -/

/-- Isotropic 1D Laplace probability measure `(1 / √2) exp (-√2 |x|) dx`. -/
def laplace1 : Measure ℝ :=
  volume.withDensity (fun x => (Set.univ : Set ℝ).indicator
    (fun y => ENNReal.ofReal (Real.exp (-(Real.sqrt 2 * |y| + Real.log (Real.sqrt 2))))) x)

lemma laplace1_density_eq (y : ℝ) :
    Real.exp (-(Real.sqrt 2 * |y| + Real.log (Real.sqrt 2))) =
      (Real.sqrt 2)⁻¹ * Real.exp (-(Real.sqrt 2) * |y|) := by
  rw [neg_add, Real.exp_add, mul_comm, Real.exp_neg,
    Real.exp_log (Real.sqrt_pos.mpr (by norm_num)), neg_mul]

/-- Split any integral over `ℝ` into `Ioi 0` plus `Ioi 0` composed with negation. -/
lemma integral_univ_eq_Ioi_add_neg {f : ℝ → ℝ} (hf : Integrable f volume) :
    ∫ x : ℝ, f x = (∫ y in Set.Ioi (0 : ℝ), f y) + ∫ y in Set.Ioi (0 : ℝ), f (-y) := by
  have hunion : (Set.Iic (0 : ℝ)) ∪ Set.Ioi 0 = Set.univ := Set.Iic_union_Ioi
  have hdisj : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioi 0) := Set.Iic_disjoint_Ioi (le_refl 0)
  rw [← setIntegral_univ, ← hunion, setIntegral_union hdisj measurableSet_Ioi hf.integrableOn hf.integrableOn,
    add_comm]
  congr 1
  have hneg := MeasureTheory.integral_neg_eq_self
    (fun y : ℝ => (Set.Ioi (0 : ℝ)).indicator f y)
  have hEq : (fun y : ℝ => (Set.Ioi (0 : ℝ)).indicator f (-y)) =
      (Set.Iio (0 : ℝ)).indicator (fun y => f (-y)) := by
    ext y; by_cases hy : y < 0
    · rw [Set.indicator_of_mem (show -y ∈ Set.Ioi (0 : ℝ) by simp; linarith),
        Set.indicator_of_mem (show y ∈ Set.Iio (0 : ℝ) from hy)]
    · rw [Set.indicator_of_notMem (show -y ∉ Set.Ioi (0 : ℝ) by simp; linarith),
        Set.indicator_of_notMem (show y ∉ Set.Iio (0 : ℝ) from hy)]
  have hEq2 : ∫ y in Set.Iic (0 : ℝ), f y = ∫ y in Set.Iio (0 : ℝ), f y :=
    setIntegral_congr_set Iio_ae_eq_Iic.symm
  rw [hEq2, ← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi]
  have hswap := MeasureTheory.integral_neg_eq_self
    (fun y : ℝ => (Set.Iio (0 : ℝ)).indicator f y)
  rw [← hswap]
  congr 1; ext y
  by_cases hy : 0 < y
  · rw [Set.indicator_of_mem (show -y ∈ Set.Iio (0 : ℝ) by simp; linarith),
      Set.indicator_of_mem (show y ∈ Set.Ioi (0 : ℝ) from hy)]
  · rw [Set.indicator_of_notMem (show -y ∉ Set.Iio (0 : ℝ) by simp; linarith),
      Set.indicator_of_notMem (show y ∉ Set.Ioi (0 : ℝ) from hy)]

lemma integrable_univ_of_Ioi_neg {f : ℝ → ℝ}
    (hp : IntegrableOn f (Set.Ioi 0)) (hn : IntegrableOn (fun y => f (-y)) (Set.Ioi 0)) :
    Integrable f volume := by
  have h1 : Integrable ((Set.Ioi (0 : ℝ)).indicator (fun y => f (-y))) volume :=
    (integrable_indicator_iff measurableSet_Ioi).mpr hn
  have h2 := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_emb
    (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr h1
  have hEq : ((Set.Ioi (0 : ℝ)).indicator (fun y => f (-y))) ∘ ⇑(MeasurableEquiv.neg ℝ) =
      (Set.Iio (0 : ℝ)).indicator f := by
    ext x
    simp only [Function.comp_def, MeasurableEquiv.neg_apply]
    by_cases hx : x < 0
    · rw [Set.indicator_of_mem (show -x ∈ Set.Ioi (0 : ℝ) by simp; linarith),
        Set.indicator_of_mem (show x ∈ Set.Iio (0 : ℝ) from hx), neg_neg]
    · rw [Set.indicator_of_notMem (show -x ∉ Set.Ioi (0 : ℝ) by simp; linarith),
        Set.indicator_of_notMem (show x ∉ Set.Iio (0 : ℝ) from hx)]
  have hiio : IntegrableOn f (Set.Iio 0) :=
    (integrable_indicator_iff measurableSet_Iio).mp (by rwa [← hEq])
  have hiic : IntegrableOn f (Set.Iic 0) := hiio.congr_set_ae Iio_ae_eq_Iic.symm
  have hunion := hiic.union hp
  rwa [Set.Iic_union_Ioi, integrableOn_univ] at hunion

lemma isProbabilityMeasure_laplace1 : IsProbabilityMeasure laplace1 := by
  refine ⟨?_⟩
  unfold laplace1
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hEq : (fun x : ℝ => (Set.univ : Set ℝ).indicator
      (fun y => ENNReal.ofReal (Real.exp (-(Real.sqrt 2 * |y| + Real.log (Real.sqrt 2))))) x) =
      fun x => ENNReal.ofReal ((Real.sqrt 2)⁻¹ * Real.exp (-(Real.sqrt 2) * |x|)) := by
    ext x; rw [Set.indicator_univ, laplace1_density_eq]
  rw [hEq]
  have hint_pos : IntegrableOn (fun y : ℝ => (Real.sqrt 2)⁻¹ * Real.exp (-(Real.sqrt 2) * |y|)) (Set.Ioi 0) :=
    IntegrableOn.congr_fun ((exp_neg_integrableOn_Ioi 0 hs2).const_mul (Real.sqrt 2)⁻¹)
      (fun y hy => by rw [abs_of_pos hy]) measurableSet_Ioi
  have hint_neg : IntegrableOn (fun y : ℝ => (Real.sqrt 2)⁻¹ * Real.exp (-(Real.sqrt 2) * |-y|)) (Set.Ioi 0) := by
    simpa [abs_neg] using hint_pos
  have hint : Integrable (fun x : ℝ => (Real.sqrt 2)⁻¹ * Real.exp (-(Real.sqrt 2) * |x|)) volume :=
    integrable_univ_of_Ioi_neg hint_pos hint_neg
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => by positivity),
    integral_univ_eq_Ioi_add_neg hint]
  have hI : ∫ y in Set.Ioi (0 : ℝ), (Real.sqrt 2)⁻¹ * Real.exp (-(Real.sqrt 2) * |y|) = 1 / 2 := by
    have hcongr : ∫ y in Set.Ioi (0 : ℝ), (Real.sqrt 2)⁻¹ * Real.exp (-(Real.sqrt 2) * |y|) =
        ∫ y in Set.Ioi (0 : ℝ), (Real.sqrt 2)⁻¹ * Real.exp (-(Real.sqrt 2) * y) :=
      setIntegral_congr_fun measurableSet_Ioi fun y hy => by rw [abs_of_pos hy]
    rw [hcongr, integral_const_mul, integral_Ioi_exp_neg_mul hs2]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := hs2.ne'
    field_simp; nlinarith [hsq]
  have hI2 : ∫ y in Set.Ioi (0 : ℝ), (Real.sqrt 2)⁻¹ * Real.exp (-(Real.sqrt 2) * |-y|) = 1 / 2 := by
    simpa [abs_neg] using hI
  rw [hI, hI2]; norm_num

lemma laplace1_sym : laplace1.map (fun x : ℝ => -x) = laplace1 := by
  ext s hs
  rw [Measure.map_apply measurable_neg hs]
  unfold laplace1
  rw [withDensity_apply _ (hs.preimage measurable_neg), withDensity_apply _ hs]
  have hmp : MeasurePreserving (fun x : ℝ => -x) (volume : Measure ℝ) (volume : Measure ℝ) :=
    Measure.measurePreserving_neg volume
  have hme := (MeasurableEquiv.neg ℝ).measurableEmbedding
  rw [← hmp.setLIntegral_comp_preimage_emb hme _ s]
  congr 1; ext x; simp [abs_neg]

lemma integral_laplace1_eq {g : ℝ → ℝ} :
    ∫ x, g x ∂laplace1 =
      ∫ x : ℝ, g x * ((Real.sqrt 2)⁻¹ * Real.exp (-(Real.sqrt 2) * |x|)) := by
  let f : ℝ → ℝ≥0∞ := (Set.univ : Set ℝ).indicator
    (fun y => ENNReal.ofReal (Real.exp (-(Real.sqrt 2 * |y| + Real.log (Real.sqrt 2)))))
  have hf_meas : Measurable f :=
    (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      ((measurable_const.mul continuous_abs.measurable).add measurable_const).neg)).indicator MeasurableSet.univ
  have hf_lt : ∀ᵐ x ∂volume, f x < ⊤ := ae_of_all _ fun x => by simp [f]
  rw [laplace1, integral_withDensity_eq_integral_toReal_smul hf_meas hf_lt]
  congr 1; ext x
  dsimp only [f]
  rw [Set.indicator_univ, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul,
    laplace1_density_eq, mul_comm]

lemma integrable_laplace1_iff {g : ℝ → ℝ} :
    Integrable g laplace1 ↔
      Integrable (fun x : ℝ => g x * ((Real.sqrt 2)⁻¹ * Real.exp (-(Real.sqrt 2) * |x|))) volume := by
  let f : ℝ → ℝ≥0∞ := (Set.univ : Set ℝ).indicator
    (fun y => ENNReal.ofReal (Real.exp (-(Real.sqrt 2 * |y| + Real.log (Real.sqrt 2)))))
  have hf_meas : Measurable f :=
    (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      ((measurable_const.mul continuous_abs.measurable).add measurable_const).neg)).indicator MeasurableSet.univ
  have hf_lt : ∀ᵐ x ∂volume, f x < ⊤ := ae_of_all _ fun x => by simp [f]
  rw [laplace1, integrable_withDensity_iff_integrable_smul' hf_meas hf_lt]
  have hEq : (fun x : ℝ => (f x).toReal • g x) =
      fun x => g x * ((Real.sqrt 2)⁻¹ * Real.exp (-(Real.sqrt 2) * |x|)) := by
    ext x; dsimp only [f]
    rw [Set.indicator_univ, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul,
      laplace1_density_eq, mul_comm]
  rw [hEq]

lemma isLogConcave_laplace1_prod (n : ℕ) : IsLogConcave (prodMeasureEuclid laplace1 n) := by
  have : IsProbabilityMeasure laplace1 := isProbabilityMeasure_laplace1
  refine isLogConcave_prodMeasureEuclid
    (V1 := fun x : ℝ => Real.sqrt 2 * |x| + Real.log (Real.sqrt 2))
    MeasurableSet.univ convex_univ
    ((continuous_const.mul continuous_abs).add continuous_const).measurable ?_ laplace1 rfl n
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have habs : |a * x + b * y| ≤ a * |x| + b * |y| := by
    calc |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
      _ = a * |x| + b * |y| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have hs2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hmul : Real.sqrt 2 * |a * x + b * y| ≤ Real.sqrt 2 * (a * |x| + b * |y|) :=
    mul_le_mul_of_nonneg_left habs hs2
  have hlog : a * Real.log (Real.sqrt 2) + b * Real.log (Real.sqrt 2) = Real.log (Real.sqrt 2) := by
    linear_combination Real.log (Real.sqrt 2) * hab
  linarith

lemma isIsotropic_laplace1_prod (n : ℕ) : IsIsotropic (prodMeasureEuclid laplace1 n) := by
  have : IsProbabilityMeasure laplace1 := isProbabilityMeasure_laplace1
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have i1 : Integrable (fun x : ℝ => x * ((Real.sqrt 2)⁻¹ * Real.exp (-(Real.sqrt 2) * |x|))) volume := by
    refine integrable_univ_of_Ioi_neg ?_ ?_
    · exact IntegrableOn.congr_fun ((integrableOn_Ioi_mul_exp_neg_mul hs2).const_mul (Real.sqrt 2)⁻¹)
        (fun y hy => by rw [abs_of_pos hy]; ring) measurableSet_Ioi
    · exact IntegrableOn.congr_fun (((integrableOn_Ioi_mul_exp_neg_mul hs2).const_mul (Real.sqrt 2)⁻¹).neg)
        (fun y hy => by simp only [Pi.neg_apply]; rw [abs_neg, abs_of_pos hy]; ring) measurableSet_Ioi
  have i2 : Integrable (fun x : ℝ => x ^ 2 * ((Real.sqrt 2)⁻¹ * Real.exp (-(Real.sqrt 2) * |x|))) volume := by
    refine integrable_univ_of_Ioi_neg ?_ ?_
    · exact IntegrableOn.congr_fun ((integrableOn_Ioi_sq_mul_exp_neg_mul hs2).const_mul (Real.sqrt 2)⁻¹)
        (fun y hy => by rw [abs_of_pos hy]; ring) measurableSet_Ioi
    · exact IntegrableOn.congr_fun ((integrableOn_Ioi_sq_mul_exp_neg_mul hs2).const_mul (Real.sqrt 2)⁻¹)
        (fun y hy => by rw [abs_neg, abs_of_pos hy]; ring) measurableSet_Ioi
  refine isIsotropic_prodMeasureEuclid ?_ ?_ ?_ ?_ n
  · rwa [integrable_laplace1_iff]
  · rw [integral_laplace1_eq, integral_univ_eq_Ioi_add_neg i1]
    have hneg : ∫ y in Set.Ioi (0 : ℝ), -y * ((Real.sqrt 2)⁻¹ * Real.exp (-(Real.sqrt 2) * |-y|)) =
        -(∫ y in Set.Ioi (0 : ℝ), y * ((Real.sqrt 2)⁻¹ * Real.exp (-(Real.sqrt 2) * |y|))) := by
      rw [← integral_neg]; congr 1; ext y; rw [abs_neg]; ring
    rw [hneg, add_neg_cancel]
  · rwa [integrable_laplace1_iff]
  · rw [integral_laplace1_eq, integral_univ_eq_Ioi_add_neg i2]
    have hI : ∫ y in Set.Ioi (0 : ℝ), y ^ 2 * ((Real.sqrt 2)⁻¹ * Real.exp (-(Real.sqrt 2) * |y|)) = 1 / 2 := by
      have hcongr : ∫ y in Set.Ioi (0 : ℝ), y ^ 2 * ((Real.sqrt 2)⁻¹ * Real.exp (-(Real.sqrt 2) * |y|)) =
          ∫ y in Set.Ioi (0 : ℝ), (Real.sqrt 2)⁻¹ * (y ^ 2 * Real.exp (-(Real.sqrt 2) * y)) :=
        setIntegral_congr_fun measurableSet_Ioi fun y hy => by rw [abs_of_pos hy]; ring
      rw [hcongr, integral_const_mul, integral_Ioi_sq_mul_exp_neg_mul hs2]
      have hne : Real.sqrt 2 ≠ 0 := hs2.ne'
      have h3 : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by nlinarith [hsq2]
      field_simp; nlinarith [hsq2, h3]
    have hI2 : ∫ y in Set.Ioi (0 : ℝ), (-y) ^ 2 * ((Real.sqrt 2)⁻¹ * Real.exp (-(Real.sqrt 2) * |-y|)) = 1 / 2 := by
      simpa [neg_sq, abs_neg] using hI
    rw [hI, hI2]; norm_num

/-- Odd globally `C^2` truncated identity: `y` on `[-K, K]`, bounded by `K + 1/2`. -/
def psiOdd (K y : ℝ) : ℝ := if 0 ≤ y then psiK K y else -psiK K (-y)
def psiOdd' (K y : ℝ) : ℝ := if 0 ≤ y then psiK' K y else psiK' K (-y)
def psiOdd'' (K y : ℝ) : ℝ := if 0 ≤ y then psiK'' K y else -psiK'' K (-y)

lemma psiOdd_neg {K : ℝ} (hK : 0 ≤ K) (y : ℝ) : psiOdd K (-y) = -psiOdd K y := by
  unfold psiOdd
  by_cases hy : y = 0
  · subst hy; simp [psiK_eq_self (le_refl 0) hK]
  · by_cases hp : 0 ≤ y
    · have hlt : 0 < y := lt_of_le_of_ne hp (Ne.symm hy)
      simp [hp, not_le.mpr (neg_lt_zero.mpr hlt)]
    · push Not at hp
      simp [not_le.mpr hp, (neg_pos.mpr hp).le]

lemma psiOdd_eq_self {K y : ℝ} (hy : |y| ≤ K) : psiOdd K y = y := by
  unfold psiOdd
  by_cases hp : 0 ≤ y
  · rw [ite_eq_left_iff.mpr fun h => absurd hp h]
    exact psiK_eq_self hp (by rwa [abs_of_nonneg hp] at hy)
  · push Not at hp
    rw [ite_eq_right_iff.mpr fun h => absurd h (not_le.mpr hp),
      psiK_eq_self (by linarith) (by rw [abs_of_neg hp] at hy; exact hy)]
    ring

lemma psiOdd'_eq_one {K y : ℝ} (hy : |y| ≤ K) : psiOdd' K y = 1 := by
  unfold psiOdd'
  by_cases hp : 0 ≤ y
  · rw [ite_eq_left_iff.mpr fun h => absurd hp h]
    exact psiK'_eq_one hp (by rwa [abs_of_nonneg hp] at hy)
  · push Not at hp
    rw [ite_eq_right_iff.mpr fun h => absurd h (not_le.mpr hp)]
    exact psiK'_eq_one (by linarith) (by rw [abs_of_neg hp] at hy; exact hy)

lemma hasDerivAt_psiOdd {K : ℝ} (hK : 1 ≤ K) (y : ℝ) : HasDerivAt (psiOdd K) (psiOdd' K y) y := by
  by_cases hp : 0 < y
  · have hev : psiOdd K =ᶠ[𝓝 y] psiK K := by
      filter_upwards [eventually_gt_nhds hp] with t ht; simp [psiOdd, ht.le]
    rw [show psiOdd' K y = psiK' K y by simp [psiOdd', hp.le]]
    exact (hasDerivAt_psiK K y).congr_of_eventuallyEq hev
  · by_cases hn : y < 0
    · have hev : psiOdd K =ᶠ[𝓝 y] fun t => -psiK K (-t) := by
        filter_upwards [eventually_lt_nhds hn] with t ht; simp [psiOdd, not_le.mpr ht]
      rw [show psiOdd' K y = psiK' K (-y) by simp [psiOdd', not_le.mpr hn]]
      have h1 : HasDerivAt (fun t => psiK K (-t)) (-(psiK' K (-y))) y := by
        simpa only [Function.comp_def, mul_neg, mul_one] using
          (hasDerivAt_psiK K (-y)).comp y (hasDerivAt_neg y)
      have hd : HasDerivAt (fun t => -psiK K (-t)) (psiK' K (-y)) y := by
        simpa only [neg_one_mul, neg_neg] using h1.const_mul (-1)
      exact hd.congr_of_eventuallyEq hev
    · have hy0 : y = 0 := le_antisymm (not_lt.mp hp) (not_lt.mp hn)
      subst hy0
      have hev : psiOdd K =ᶠ[𝓝 0] id := by
        filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with t ht
        exact psiOdd_eq_self (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      rw [psiOdd'_eq_one (by simp; linarith)]
      exact (hasDerivAt_id 0).congr_of_eventuallyEq hev

lemma hasDerivAt_psiOdd' {K : ℝ} (hK : 1 ≤ K) (y : ℝ) : HasDerivAt (psiOdd' K) (psiOdd'' K y) y := by
  by_cases hp : 0 < y
  · have hev : psiOdd' K =ᶠ[𝓝 y] psiK' K := by
      filter_upwards [eventually_gt_nhds hp] with t ht; simp [psiOdd', ht.le]
    rw [show psiOdd'' K y = psiK'' K y by simp [psiOdd'', hp.le]]
    exact (hasDerivAt_psiK' K y).congr_of_eventuallyEq hev
  · by_cases hn : y < 0
    · have hev : psiOdd' K =ᶠ[𝓝 y] fun t => psiK' K (-t) := by
        filter_upwards [eventually_lt_nhds hn] with t ht; simp [psiOdd', not_le.mpr ht]
      rw [show psiOdd'' K y = -psiK'' K (-y) by simp [psiOdd'', not_le.mpr hn]]
      have hd : HasDerivAt (fun t => psiK' K (-t)) (-psiK'' K (-y)) y := by
        simpa only [Function.comp_def, mul_neg, mul_one] using
          (hasDerivAt_psiK' K (-y)).comp y (hasDerivAt_neg y)
      exact hd.congr_of_eventuallyEq hev
    · have hy0 : y = 0 := le_antisymm (not_lt.mp hp) (not_lt.mp hn)
      subst hy0
      have hev : psiOdd' K =ᶠ[𝓝 0] fun _ => (1 : ℝ) := by
        filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with t ht
        exact psiOdd'_eq_one (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      have h0 : psiOdd'' K 0 = 0 := by
        have hK0 : -K ≤ 0 := by linarith
        unfold psiOdd'' psiK'' smoothRamp''
        simp [hK0]
      rw [h0]
      exact (hasDerivAt_const 0 (1 : ℝ)).congr_of_eventuallyEq hev

lemma psiOdd_abs_le_abs {K : ℝ} (hK : 0 ≤ K) (y : ℝ) : |psiOdd K y| ≤ |y| := by
  unfold psiOdd
  by_cases hp : 0 ≤ y
  · rw [ite_eq_left_iff.mpr fun h => absurd hp h,
      abs_of_nonneg (psiK_bounds_nonneg hK hp).1, abs_of_nonneg hp]
    exact (psiK_bounds_nonneg hK hp).2.1
  · push Not at hp
    rw [ite_eq_right_iff.mpr fun h => absurd h (not_le.mpr hp),
      abs_neg, abs_of_nonneg (psiK_bounds_nonneg hK (by linarith)).1, abs_of_neg hp]
    exact (psiK_bounds_nonneg hK (by linarith)).2.1

lemma psiOdd_abs_le_const {K : ℝ} (hK : 0 ≤ K) (y : ℝ) : |psiOdd K y| ≤ K + 1 := by
  unfold psiOdd; split_ifs
  · exact psiK_abs_le hK y
  · rw [abs_neg]; exact psiK_abs_le hK (-y)

lemma psiOdd'_bounds {K : ℝ} (hK : 0 ≤ K) (y : ℝ) : 0 ≤ psiOdd' K y ∧ psiOdd' K y ≤ 1 := by
  unfold psiOdd'; split_ifs
  · exact ⟨psiK'_nonneg hK y, psiK'_le_one y⟩
  · exact ⟨psiK'_nonneg hK (-y), psiK'_le_one (-y)⟩

lemma psiOdd''_abs_le (K y : ℝ) : |psiOdd'' K y| ≤ 4 := by
  unfold psiOdd''; split_ifs
  · exact psiK''_abs_le K y
  · rw [abs_neg]; exact psiK''_abs_le K (-y)

lemma real_sinh_abs_le_exp (u : ℝ) : |Real.sinh u| ≤ Real.exp |u| := by
  rw [Real.sinh_eq]
  have h1 : Real.exp u ≤ Real.exp |u| := Real.exp_le_exp.mpr (le_abs_self u)
  have h2 : Real.exp (-u) ≤ Real.exp |u| := Real.exp_le_exp.mpr (neg_le_abs u)
  rw [abs_le]; constructor <;> linarith [Real.exp_pos u, Real.exp_pos (-u)]

lemma real_cosh_le_exp (u : ℝ) : Real.cosh u ≤ Real.exp |u| := by
  rw [Real.cosh_eq]
  have h1 : Real.exp u ≤ Real.exp |u| := Real.exp_le_exp.mpr (le_abs_self u)
  have h2 : Real.exp (-u) ≤ Real.exp |u| := Real.exp_le_exp.mpr (neg_le_abs u)
  linarith

theorem klsConstantSym_ge_sqrt_pi :
    ENNReal.ofReal (Real.sqrt Real.pi) ≤ klsConstantSym := by
  have : IsProbabilityMeasure laplace1 := isProbabilityMeasure_laplace1
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  -- For every α ∈ (0, √2 / 2), prove √(π / (2 * (1 - α²))) ≤ klsConstantSym
  have halpha : ∀ α : ℝ, 0 < α → α < Real.sqrt 2 / 2 →
      ENNReal.ofReal (Real.sqrt (Real.pi / 2) / Real.sqrt (1 - α ^ 2)) ≤ klsConstantSym :=
      fun α hα0 hα1 => by
    have hc_pos : 0 < Real.sqrt 2 - 2 * α := by linarith
    have hc_add : 0 < Real.sqrt 2 + 2 * α := by linarith
    have h1m2a : 0 < 1 - 2 * α ^ 2 := by nlinarith [hsq2]
    have h1ma : 0 < 1 - α ^ 2 := by linarith [sq_nonneg α]
    let h_K : ℕ → ℝ → ℝ := fun K x => Real.sinh (α * psiOdd (K + 1) x)
    let h'_K : ℕ → ℝ → ℝ := fun K x => α * psiOdd' (K + 1) x * Real.cosh (α * psiOdd (K + 1) x)
    let h''_K : ℕ → ℝ → ℝ := fun K x =>
      α * psiOdd'' (K + 1) x * Real.cosh (α * psiOdd (K + 1) x) +
        (α * psiOdd' (K + 1) x) ^ 2 * Real.sinh (α * psiOdd (K + 1) x)
    -- Every h_K is odd, so its mean under laplace1 is identically 0!
    have hmean_zero : ∀ K : ℕ, ∫ x, h_K K x ∂laplace1 = 0 := fun K => by
      have hK1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) K]
      have hodd : ∀ x, h_K K (-x) = -h_K K x := fun x => by
        dsimp only [h_K]; rw [psiOdd_neg (by linarith), mul_neg, Real.sinh_neg]
      have hsym := laplace1_sym
      have hc : Continuous (h_K K) :=
        Real.continuous_sinh.comp (continuous_const.mul
          (continuous_iff_continuousAt.mpr fun t => (hasDerivAt_psiOdd hK1 t).continuousAt))
      have hmap : ∫ x, h_K K x ∂laplace1 = ∫ x, h_K K (-x) ∂laplace1 := by
        conv_lhs => rw [← hsym]
        exact integral_map measurable_neg.aemeasurable hc.aestronglyMeasurable
      have hneg : ∫ x, h_K K (-x) ∂laplace1 = -(∫ x, h_K K x ∂laplace1) := by
        simp_rw [hodd]; exact integral_neg _
      linarith
    -- Domination function on ℝ: (1/√2) * exp (-(√2 - 2α) |x|)
    have hdom_int : Integrable (fun x : ℝ => (Real.sqrt 2)⁻¹ * Real.exp (-(Real.sqrt 2 - 2 * α) * |x|))
        volume := by
      refine integrable_univ_of_Ioi_neg ?_ ?_
      · exact IntegrableOn.congr_fun ((exp_neg_integrableOn_Ioi 0 hc_pos).const_mul (Real.sqrt 2)⁻¹)
          (fun y hy => by rw [abs_of_pos hy]) measurableSet_Ioi
      · exact IntegrableOn.congr_fun ((exp_neg_integrableOn_Ioi 0 hc_pos).const_mul (Real.sqrt 2)⁻¹)
          (fun y hy => by rw [abs_neg, abs_of_pos hy]) measurableSet_Ioi
    -- Exact limit of ∫ (h_K)^2 = α^2 / (1 - 2α^2)
    have hlim_var : Tendsto (fun K : ℕ => ∫ x, (h_K K x) ^ 2 ∂laplace1) atTop
        (𝓝 (α ^ 2 / (1 - 2 * α ^ 2))) := by
      simp_rw [integral_laplace1_eq]
      have htarget_int : Integrable (fun x : ℝ =>
          (Real.sinh (α * x)) ^ 2 * ((Real.sqrt 2)⁻¹ * Real.exp (-(Real.sqrt 2) * |x|))) volume := by
        refine hdom_int.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hs : (Real.sinh (α * x)) ^ 2 ≤ Real.exp (2 * α * |x|) := by
          calc (Real.sinh (α * x)) ^ 2 = |Real.sinh (α * x)| ^ 2 := (sq_abs _).symm
            _ ≤ (Real.exp |α * x|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (real_sinh_abs_le_exp _) 2
            _ = Real.exp (2 * α * |x|) := by
                rw [sq, ← Real.exp_add, abs_mul, abs_of_pos hα0]; congr 1; ring
        calc (Real.sinh (α * x)) ^ 2 * ((Real.sqrt 2)⁻¹ * Real.exp (-(Real.sqrt 2) * |x|))
            ≤ Real.exp (2 * α * |x|) * ((Real.sqrt 2)⁻¹ * Real.exp (-(Real.sqrt 2) * |x|)) :=
              mul_le_mul_of_nonneg_right hs (by positivity)
          _ = (Real.sqrt 2)⁻¹ * Real.exp (-(Real.sqrt 2 - 2 * α) * |x|) := by
              rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      have htarget : ∫ x : ℝ, (Real.sinh (α * x)) ^ 2 *
          ((Real.sqrt 2)⁻¹ * Real.exp (-(Real.sqrt 2) * |x|)) = α ^ 2 / (1 - 2 * α ^ 2) := by
        rw [integral_univ_eq_Ioi_add_neg htarget_int]
        have hpos : ∫ y in Set.Ioi (0 : ℝ), (Real.sinh (α * y)) ^ 2 *
            ((Real.sqrt 2)⁻¹ * Real.exp (-(Real.sqrt 2) * |y|)) =
            α ^ 2 / (2 * (1 - 2 * α ^ 2)) := by
          have hcongr : ∫ y in Set.Ioi (0 : ℝ), (Real.sinh (α * y)) ^ 2 *
              ((Real.sqrt 2)⁻¹ * Real.exp (-(Real.sqrt 2) * |y|)) =
              ∫ y in Set.Ioi (0 : ℝ), ((Real.sqrt 2)⁻¹ / 4) *
                ((Real.exp (-(Real.sqrt 2 - 2 * α) * y) + Real.exp (-(Real.sqrt 2 + 2 * α) * y)) -
                  2 * Real.exp (-(Real.sqrt 2) * y)) := by
            refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
            rw [abs_of_pos hy, Real.sinh_eq]
            have h1 : Real.exp (α * y) * Real.exp (α * y) * Real.exp (-(Real.sqrt 2) * y) =
                Real.exp (-(Real.sqrt 2 - 2 * α) * y) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
            have h2 : Real.exp (-(α * y)) * Real.exp (-(α * y)) * Real.exp (-(Real.sqrt 2) * y) =
                Real.exp (-(Real.sqrt 2 + 2 * α) * y) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
            have h3 : Real.exp (α * y) * Real.exp (-(α * y)) = 1 := by
              rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
            have hsq_s : ((Real.exp (α * y) - Real.exp (-(α * y))) / 2) ^ 2 =
                (Real.exp (α * y) * Real.exp (α * y) + Real.exp (-(α * y)) * Real.exp (-(α * y)) - 2) / 4 := by
              linear_combination (-(1 / 2) * h3)
            rw [hsq_s]
            linear_combination ((Real.sqrt 2)⁻¹ / 4) * (h1 + h2)
          have i12 : IntegrableOn (fun y : ℝ =>
              Real.exp (-(Real.sqrt 2 - 2 * α) * y) + Real.exp (-(Real.sqrt 2 + 2 * α) * y)) (Set.Ioi 0) :=
            (exp_neg_integrableOn_Ioi 0 hc_pos).add (exp_neg_integrableOn_Ioi 0 hc_add)
          rw [hcongr, integral_const_mul,
            integral_sub i12 ((exp_neg_integrableOn_Ioi 0 hs2).const_mul 2),
            integral_add (exp_neg_integrableOn_Ioi 0 hc_pos) (exp_neg_integrableOn_Ioi 0 hc_add),
            integral_const_mul, integral_Ioi_exp_neg_mul hc_pos, integral_Ioi_exp_neg_mul hc_add,
            integral_Ioi_exp_neg_mul hs2]
          have hne1 : Real.sqrt 2 - 2 * α ≠ 0 := hc_pos.ne'
          have hne2 : Real.sqrt 2 + 2 * α ≠ 0 := hc_add.ne'
          have hne3 : Real.sqrt 2 ≠ 0 := hs2.ne'
          have hne4 : 1 - 2 * α ^ 2 ≠ 0 := h1m2a.ne'
          have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          have h3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by nlinarith [hsq2]
          have h4 : Real.sqrt 2 ^ 4 = 4 := by nlinarith [hsq2]
          field_simp
          ring_nf
          simp only [h2, h4]
          ring
        have hneg : ∫ y in Set.Ioi (0 : ℝ), (Real.sinh (α * -y)) ^ 2 *
            ((Real.sqrt 2)⁻¹ * Real.exp (-(Real.sqrt 2) * |-y|)) =
            α ^ 2 / (2 * (1 - 2 * α ^ 2)) := by
          simpa [mul_neg, Real.sinh_neg, neg_sq, abs_neg] using hpos
        rw [hpos, hneg]
        have hne4 : 1 - 2 * α ^ 2 ≠ 0 := h1m2a.ne'
        field_simp; ring
      rw [← htarget]
      refine tendsto_integral_of_dominated_convergence
        (bound := fun x => (Real.sqrt 2)⁻¹ * Real.exp (-(Real.sqrt 2 - 2 * α) * |x|))
        ?_ hdom_int ?_ ?_
      · intro K
        have hK1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) K]
        have hc : Continuous (h_K K) :=
          Real.continuous_sinh.comp (continuous_const.mul
            (continuous_iff_continuousAt.mpr fun t => (hasDerivAt_psiOdd hK1 t).continuousAt))
        exact ((hc.pow 2).mul (continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_abs)))).aestronglyMeasurable
      · intro K
        refine ae_of_all _ fun x => ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hK0 : (0 : ℝ) ≤ (K : ℝ) + 1 := by positivity
        have hs : (h_K K x) ^ 2 ≤ Real.exp (2 * α * |x|) := by
          calc (Real.sinh (α * psiOdd (K + 1) x)) ^ 2
              = |Real.sinh (α * psiOdd (K + 1) x)| ^ 2 := (sq_abs _).symm
            _ ≤ (Real.exp |α * psiOdd (K + 1) x|) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) (real_sinh_abs_le_exp _) 2
            _ = Real.exp (2 * α * |psiOdd (K + 1) x|) := by
                rw [sq, ← Real.exp_add, abs_mul, abs_of_pos hα0]; congr 1; ring
            _ ≤ Real.exp (2 * α * |x|) :=
                Real.exp_le_exp.mpr (by nlinarith [psiOdd_abs_le_abs hK0 x])
        calc (h_K K x) ^ 2 * ((Real.sqrt 2)⁻¹ * Real.exp (-(Real.sqrt 2) * |x|))
            ≤ Real.exp (2 * α * |x|) * ((Real.sqrt 2)⁻¹ * Real.exp (-(Real.sqrt 2) * |x|)) :=
              mul_le_mul_of_nonneg_right hs (by positivity)
          _ = (Real.sqrt 2)⁻¹ * Real.exp (-(Real.sqrt 2 - 2 * α) * |x|) := by
              rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      · refine ae_of_all _ fun x => ?_
        have hev : ∀ᶠ K : ℕ in atTop,
            (h_K K x) ^ 2 * ((Real.sqrt 2)⁻¹ * Real.exp (-(Real.sqrt 2) * |x|)) =
            (Real.sinh (α * x)) ^ 2 * ((Real.sqrt 2)⁻¹ * Real.exp (-(Real.sqrt 2) * |x|)) := by
          filter_upwards [eventually_ge_atTop (Nat.ceil |x|)] with K hK
          have hxK : |x| ≤ (K : ℝ) + 1 :=
            (Nat.le_ceil |x|).trans (by linarith [show (Nat.ceil |x| : ℝ) ≤ (K : ℝ) by exact_mod_cast hK])
          simp only [h_K, psiOdd_eq_self hxK]
        exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
    -- Exact limit of ∫ (h'_K)^2 = α^2 * (1 - α^2) / (1 - 2α^2)
    have hlim_D2 : Tendsto (fun K : ℕ => ∫ x, (h'_K K x) ^ 2 ∂laplace1) atTop
        (𝓝 (α ^ 2 * (1 - α ^ 2) / (1 - 2 * α ^ 2))) := by
      simp_rw [integral_laplace1_eq]
      have htarget_int : Integrable (fun x : ℝ =>
          (α * Real.cosh (α * x)) ^ 2 * ((Real.sqrt 2)⁻¹ * Real.exp (-(Real.sqrt 2) * |x|))) volume := by
        refine (hdom_int.const_mul (α ^ 2)).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hc : (Real.cosh (α * x)) ^ 2 ≤ Real.exp (2 * α * |x|) := by
          calc (Real.cosh (α * x)) ^ 2
              ≤ (Real.exp |α * x|) ^ 2 := pow_le_pow_left₀ (Real.cosh_pos _).le (real_cosh_le_exp _) 2
            _ = Real.exp (2 * α * |x|) := by
                rw [sq, ← Real.exp_add, abs_mul, abs_of_pos hα0]; congr 1; ring
        calc (α * Real.cosh (α * x)) ^ 2 * ((Real.sqrt 2)⁻¹ * Real.exp (-(Real.sqrt 2) * |x|))
            = α ^ 2 * ((Real.cosh (α * x)) ^ 2 * ((Real.sqrt 2)⁻¹ * Real.exp (-(Real.sqrt 2) * |x|))) := by ring
          _ ≤ α ^ 2 * (Real.exp (2 * α * |x|) * ((Real.sqrt 2)⁻¹ * Real.exp (-(Real.sqrt 2) * |x|))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc (by positivity)) (sq_nonneg α)
          _ = α ^ 2 * ((Real.sqrt 2)⁻¹ * Real.exp (-(Real.sqrt 2 - 2 * α) * |x|)) := by
              rw [mul_left_comm (Real.exp _), ← Real.exp_add]; congr 3; ring
      have htarget : ∫ x : ℝ, (α * Real.cosh (α * x)) ^ 2 *
          ((Real.sqrt 2)⁻¹ * Real.exp (-(Real.sqrt 2) * |x|)) =
          α ^ 2 * (1 - α ^ 2) / (1 - 2 * α ^ 2) := by
        rw [integral_univ_eq_Ioi_add_neg htarget_int]
        have hpos : ∫ y in Set.Ioi (0 : ℝ), (α * Real.cosh (α * y)) ^ 2 *
            ((Real.sqrt 2)⁻¹ * Real.exp (-(Real.sqrt 2) * |y|)) =
            α ^ 2 * (1 - α ^ 2) / (2 * (1 - 2 * α ^ 2)) := by
          have hcongr : ∫ y in Set.Ioi (0 : ℝ), (α * Real.cosh (α * y)) ^ 2 *
              ((Real.sqrt 2)⁻¹ * Real.exp (-(Real.sqrt 2) * |y|)) =
              ∫ y in Set.Ioi (0 : ℝ), (α ^ 2 * (Real.sqrt 2)⁻¹ / 4) *
                ((Real.exp (-(Real.sqrt 2 - 2 * α) * y) + Real.exp (-(Real.sqrt 2 + 2 * α) * y)) +
                  2 * Real.exp (-(Real.sqrt 2) * y)) := by
            refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
            rw [abs_of_pos hy, Real.cosh_eq]
            have h1 : Real.exp (α * y) * Real.exp (α * y) * Real.exp (-(Real.sqrt 2) * y) =
                Real.exp (-(Real.sqrt 2 - 2 * α) * y) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
            have h2 : Real.exp (-(α * y)) * Real.exp (-(α * y)) * Real.exp (-(Real.sqrt 2) * y) =
                Real.exp (-(Real.sqrt 2 + 2 * α) * y) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
            have h3 : Real.exp (α * y) * Real.exp (-(α * y)) = 1 := by
              rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
            have hsq_c : ((Real.exp (α * y) + Real.exp (-(α * y))) / 2) ^ 2 =
                (Real.exp (α * y) * Real.exp (α * y) + Real.exp (-(α * y)) * Real.exp (-(α * y)) + 2) / 4 := by
              linear_combination (1 / 2) * h3
            rw [mul_pow, hsq_c]
            linear_combination (α ^ 2 * (Real.sqrt 2)⁻¹ / 4) * (h1 + h2)
          have i12 : IntegrableOn (fun y : ℝ =>
              Real.exp (-(Real.sqrt 2 - 2 * α) * y) + Real.exp (-(Real.sqrt 2 + 2 * α) * y)) (Set.Ioi 0) :=
            (exp_neg_integrableOn_Ioi 0 hc_pos).add (exp_neg_integrableOn_Ioi 0 hc_add)
          rw [hcongr, integral_const_mul,
            integral_add i12 ((exp_neg_integrableOn_Ioi 0 hs2).const_mul 2),
            integral_add (exp_neg_integrableOn_Ioi 0 hc_pos) (exp_neg_integrableOn_Ioi 0 hc_add),
            integral_const_mul, integral_Ioi_exp_neg_mul hc_pos, integral_Ioi_exp_neg_mul hc_add,
            integral_Ioi_exp_neg_mul hs2]
          have hne1 : Real.sqrt 2 - 2 * α ≠ 0 := hc_pos.ne'
          have hne2 : Real.sqrt 2 + 2 * α ≠ 0 := hc_add.ne'
          have hne3 : Real.sqrt 2 ≠ 0 := hs2.ne'
          have hne4 : 1 - 2 * α ^ 2 ≠ 0 := h1m2a.ne'
          have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          have h3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by nlinarith [hsq2]
          have h4 : Real.sqrt 2 ^ 4 = 4 := by nlinarith [hsq2]
          have hpair : 1 / (Real.sqrt 2 - 2 * α) + 1 / (Real.sqrt 2 + 2 * α) =
              Real.sqrt 2 / (1 - 2 * α ^ 2) := by
            field_simp [hne1, hne2, hne4]
            ring_nf
            rw [h3]
            ring
          rw [hpair]
          have hne4' : 1 - α ^ 2 * 2 ≠ 0 := by rw [mul_comm]; exact hne4
          field_simp [hne3, hne4, hne4']
          ring_nf
          simp only [h2]
          ring
        have hneg : ∫ y in Set.Ioi (0 : ℝ), (α * Real.cosh (α * -y)) ^ 2 *
            ((Real.sqrt 2)⁻¹ * Real.exp (-(Real.sqrt 2) * |-y|)) =
            α ^ 2 * (1 - α ^ 2) / (2 * (1 - 2 * α ^ 2)) := by
          simpa [mul_neg, Real.cosh_neg, abs_neg] using hpos
        rw [hpos, hneg]
        have hne4 : 1 - 2 * α ^ 2 ≠ 0 := h1m2a.ne'
        field_simp; ring
      rw [← htarget]
      refine tendsto_integral_of_dominated_convergence
        (bound := fun x => α ^ 2 * ((Real.sqrt 2)⁻¹ * Real.exp (-(Real.sqrt 2 - 2 * α) * |x|)))
        ?_ (hdom_int.const_mul (α ^ 2)) ?_ ?_
      · intro K
        have hK1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) K]
        have hc1 : Continuous (psiOdd (K + 1)) :=
          continuous_iff_continuousAt.mpr fun t => (hasDerivAt_psiOdd hK1 t).continuousAt
        have hc2 : Continuous (psiOdd' (K + 1)) :=
          continuous_iff_continuousAt.mpr fun t => (hasDerivAt_psiOdd' hK1 t).continuousAt
        have hc' : Continuous (h'_K K) :=
          (continuous_const.mul hc2).mul (Real.continuous_cosh.comp (continuous_const.mul hc1))
        exact ((hc'.pow 2).mul (continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_abs)))).aestronglyMeasurable
      · intro K
        refine ae_of_all _ fun x => ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hK0 : (0 : ℝ) ≤ (K : ℝ) + 1 := by positivity
        have hp' : (psiOdd' (K + 1) x) ^ 2 ≤ 1 := by
          obtain ⟨h1, h2⟩ := psiOdd'_bounds hK0 x; nlinarith
        have hc : (Real.cosh (α * psiOdd (K + 1) x)) ^ 2 ≤ Real.exp (2 * α * |x|) := by
          calc (Real.cosh (α * psiOdd (K + 1) x)) ^ 2
              ≤ (Real.exp |α * psiOdd (K + 1) x|) ^ 2 :=
                pow_le_pow_left₀ (Real.cosh_pos _).le (real_cosh_le_exp _) 2
            _ = Real.exp (2 * α * |psiOdd (K + 1) x|) := by
                rw [sq, ← Real.exp_add, abs_mul, abs_of_pos hα0]; congr 1; ring
            _ ≤ Real.exp (2 * α * |x|) :=
                Real.exp_le_exp.mpr (by nlinarith [psiOdd_abs_le_abs hK0 x])
        have hstep : (h'_K K x) ^ 2 ≤ α ^ 2 * Real.exp (2 * α * |x|) := by
          dsimp only [h'_K]
          have : (α * psiOdd' (K + 1) x * Real.cosh (α * psiOdd (K + 1) x)) ^ 2 =
              α ^ 2 * ((psiOdd' (K + 1) x) ^ 2 * (Real.cosh (α * psiOdd (K + 1) x)) ^ 2) := by ring
          rw [this]
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg α)
          calc (psiOdd' (K + 1) x) ^ 2 * (Real.cosh (α * psiOdd (K + 1) x)) ^ 2
              ≤ 1 * Real.exp (2 * α * |x|) := mul_le_mul hp' hc (sq_nonneg _) zero_le_one
            _ = Real.exp (2 * α * |x|) := one_mul _
        calc (h'_K K x) ^ 2 * ((Real.sqrt 2)⁻¹ * Real.exp (-(Real.sqrt 2) * |x|))
            ≤ (α ^ 2 * Real.exp (2 * α * |x|)) * ((Real.sqrt 2)⁻¹ * Real.exp (-(Real.sqrt 2) * |x|)) :=
              mul_le_mul_of_nonneg_right hstep (by positivity)
          _ = α ^ 2 * ((Real.sqrt 2)⁻¹ * Real.exp (-(Real.sqrt 2 - 2 * α) * |x|)) := by
              rw [mul_assoc, mul_left_comm (Real.exp _), ← Real.exp_add]; congr 3; ring
      · refine ae_of_all _ fun x => ?_
        have hev : ∀ᶠ K : ℕ in atTop,
            (h'_K K x) ^ 2 * ((Real.sqrt 2)⁻¹ * Real.exp (-(Real.sqrt 2) * |x|)) =
            (α * Real.cosh (α * x)) ^ 2 * ((Real.sqrt 2)⁻¹ * Real.exp (-(Real.sqrt 2) * |x|)) := by
          filter_upwards [eventually_ge_atTop (Nat.ceil |x|)] with K hK
          have hxK : |x| ≤ (K : ℝ) + 1 :=
            (Nat.le_ceil |x|).trans (by linarith [show (Nat.ceil |x| : ℝ) ≤ (K : ℝ) by exact_mod_cast hK])
          simp only [h'_K, psiOdd_eq_self hxK, psiOdd'_eq_one hxK, mul_one]
        exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
    -- Ratio limit: √(π/2) * (σ_K / D_K) → √(π/2) / √(1 - α²)
    have hvar_pos : 0 < α ^ 2 / (1 - 2 * α ^ 2) := by positivity
    have hD2_pos : 0 < α ^ 2 * (1 - α ^ 2) / (1 - 2 * α ^ 2) := by positivity
    have hlim_ratio : Tendsto (fun K : ℕ =>
        Real.sqrt (Real.pi / 2) *
          (Real.sqrt (∫ x, (h_K K x) ^ 2 ∂laplace1) /
            Real.sqrt (∫ x, (h'_K K x) ^ 2 ∂laplace1)))
        atTop (𝓝 (Real.sqrt (Real.pi / 2) / Real.sqrt (1 - α ^ 2))) := by
      have hnum := Real.continuous_sqrt.continuousAt.tendsto.comp hlim_var
      have hden := Real.continuous_sqrt.continuousAt.tendsto.comp hlim_D2
      have hmul := (hnum.div hden (Real.sqrt_pos.mpr hD2_pos).ne').const_mul (Real.sqrt (Real.pi / 2))
      have hEq : Real.sqrt (Real.pi / 2) *
          (Real.sqrt (α ^ 2 / (1 - 2 * α ^ 2)) / Real.sqrt (α ^ 2 * (1 - α ^ 2) / (1 - 2 * α ^ 2))) =
          Real.sqrt (Real.pi / 2) / Real.sqrt (1 - α ^ 2) := by
        have h1 : α ^ 2 * (1 - α ^ 2) / (1 - 2 * α ^ 2) =
            (α ^ 2 / (1 - 2 * α ^ 2)) * (1 - α ^ 2) := by ring
        rw [h1, Real.sqrt_mul hvar_pos.le]
        have hne1 : Real.sqrt (α ^ 2 / (1 - 2 * α ^ 2)) ≠ 0 := (Real.sqrt_pos.mpr hvar_pos).ne'
        have hne2 : Real.sqrt (1 - α ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1ma).ne'
        field_simp
      rwa [hEq] at hmul
    -- Apply lifting for all large K
    have hev_bound : ∀ᶠ K : ℕ in atTop,
        ENNReal.ofReal (Real.sqrt (Real.pi / 2) *
          (Real.sqrt (∫ x, (h_K K x) ^ 2 ∂laplace1) /
            Real.sqrt (∫ x, (h'_K K x) ^ 2 ∂laplace1))) ≤ klsConstantSym := by
      have ev1 := hlim_var.eventually (lt_mem_nhds hvar_pos)
      have ev2 := hlim_D2.eventually (lt_mem_nhds hD2_pos)
      filter_upwards [ev1, ev2] with K hKv hKD
      have hK1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) K]
      have hK0 : (0 : ℝ) ≤ (K : ℝ) + 1 := by linarith
      have hd1 : ∀ x, HasDerivAt (h_K K) (h'_K K x) x := fun x => by
        have h1 := ((hasDerivAt_psiOdd hK1 x).const_mul α).sinh
        convert h1 using 1; dsimp only [h'_K]; ring
      have hd2 : ∀ x, HasDerivAt (h'_K K) (h''_K K x) x := fun x => by
        have h1 := (hasDerivAt_psiOdd' hK1 x).const_mul α
        have h2 := ((hasDerivAt_psiOdd hK1 x).const_mul α).cosh
        convert h1.mul h2 using 1; dsimp only [h''_K]; ring
      let B := Real.exp (α * (K + 2))
      have hB : 0 ≤ B := (Real.exp_pos _).le
      have hpsi_bd : ∀ x, |α * psiOdd (K + 1) x| ≤ α * (K + 2) := fun x => by
        rw [abs_mul, abs_of_pos hα0]
        have := psiOdd_abs_le_const hK0 x
        nlinarith
      have hBh : ∀ x, |h_K K x| ≤ B := fun x =>
        (real_sinh_abs_le_exp _).trans (Real.exp_le_exp.mpr (hpsi_bd x))
      have hL' : ∀ x, |h'_K K x| ≤ α * B := fun x => by
        dsimp only [h'_K]
        obtain ⟨hp0, hp1⟩ := psiOdd'_bounds hK0 x
        rw [abs_mul, abs_mul, abs_of_pos hα0, abs_of_nonneg hp0, abs_of_pos (Real.cosh_pos _)]
        exact mul_le_mul (by nlinarith) ((real_cosh_le_exp _).trans (Real.exp_le_exp.mpr (hpsi_bd x)))
          (Real.cosh_pos _).le hα0.le
      have hM2 : ∀ x, |h''_K K x| ≤ (4 * α + α ^ 2) * B := fun x => by
        dsimp only [h''_K]
        obtain ⟨hp0, hp1⟩ := psiOdd'_bounds hK0 x
        have hc : Real.cosh (α * psiOdd (K + 1) x) ≤ B :=
          (real_cosh_le_exp _).trans (Real.exp_le_exp.mpr (hpsi_bd x))
        have hs : |Real.sinh (α * psiOdd (K + 1) x)| ≤ B := hBh x
        calc _ ≤ |α * psiOdd'' (K + 1) x * Real.cosh (α * psiOdd (K + 1) x)| +
                  |(α * psiOdd' (K + 1) x) ^ 2 * Real.sinh (α * psiOdd (K + 1) x)| := abs_add_le _ _
          _ ≤ (4 * α) * B + α ^ 2 * B := by
              refine add_le_add ?_ ?_
              · rw [abs_mul, abs_mul, abs_of_pos hα0, abs_of_pos (Real.cosh_pos _)]
                exact mul_le_mul (by nlinarith [psiOdd''_abs_le (K + 1) x]) hc
                  (Real.cosh_pos _).le (by positivity)
              · rw [abs_mul, mul_pow, abs_mul, abs_of_nonneg (sq_nonneg α), abs_of_nonneg (sq_nonneg _)]
                have hp2 : (psiOdd' (K + 1) x) ^ 2 ≤ 1 := by nlinarith [hp0, hp1]
                exact mul_le_mul (by nlinarith [hp2, sq_nonneg α]) hs (abs_nonneg _) (sq_nonneg α)
          _ = (4 * α + α ^ 2) * B := by ring
      have hlift := lifting_invCheegerConst_ge (ν := laplace1)
        hB (by positivity) (by positivity) hd1 hd2 hBh hL' hM2
        (by simpa [hmean_zero K] using Real.sqrt_pos.mpr hKv) (Real.sqrt_pos.mpr hKD)
      simp only [hmean_zero K, sub_zero] at hlift
      refine hlift.trans ?_
      refine iSup_le fun n => iSup_le fun hn => ?_
      exact le_iSup₂_of_le n hn
        (le_iSup₂_of_le (prodMeasureEuclid laplace1 n) (isLogConcave_laplace1_prod n)
          (le_iSup₂_of_le (isIsotropic_laplace1_prod n)
            (isCentrallySymmetric_prodMeasureEuclid laplace1_sym n) (le_refl _)))
    exact le_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim_ratio) hev_bound
  -- Take α → (√2 / 2)⁻
  have hlim_end : Tendsto (fun α : ℝ => ENNReal.ofReal (Real.sqrt (Real.pi / 2) / Real.sqrt (1 - α ^ 2)))
      (𝓝[<] (Real.sqrt 2 / 2)) (𝓝 (ENNReal.ofReal (Real.sqrt Real.pi))) := by
    have hval : 1 - (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by nlinarith [hsq2]
    have hreal : Tendsto (fun α : ℝ => Real.sqrt (Real.pi / 2) / Real.sqrt (1 - α ^ 2))
        (𝓝[<] (Real.sqrt 2 / 2)) (𝓝 (Real.sqrt (Real.pi / 2) / Real.sqrt (1 - (Real.sqrt 2 / 2) ^ 2))) := by
      have hden_ne : Real.sqrt (1 - (Real.sqrt 2 / 2) ^ 2) ≠ 0 := by
        rw [hval]; exact (Real.sqrt_pos.mpr (by norm_num)).ne'
      refine (ContinuousAt.div continuousAt_const
        (Real.continuous_sqrt.continuousAt.comp (continuousAt_const.sub (continuousAt_id.pow 2)))
        hden_ne).tendsto.mono_left nhdsWithin_le_nhds
    have hEq : Real.sqrt (Real.pi / 2) / Real.sqrt (1 - (Real.sqrt 2 / 2) ^ 2) = Real.sqrt Real.pi := by
      rw [hval, Real.sqrt_div Real.pi_pos.le, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one]
      have hne : Real.sqrt 2 ≠ 0 := hs2.ne'
      field_simp
    rw [hEq] at hreal
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
  refine le_of_tendsto hlim_end ?_
  filter_upwards [Ioo_mem_nhdsLT (by positivity : (0 : ℝ) < Real.sqrt 2 / 2)] with α hα
  exact halpha α hα.1 hα.2

end Optim.KLS
