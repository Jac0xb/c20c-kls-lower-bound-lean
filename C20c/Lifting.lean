module

public import C20c.Defs
public import C20c.Lindeberg
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# General CLT / Lindeberg Lifting Lemma (Poincaré Ratio → Inverse Cheeger Constant)

Proves the master theorem: for any 1D probability measure `ν` and any bounded `C^2` test function
`h : ℝ → ℝ` with bounded `h', h''`, `σ_h > 0`, and `D_h > 0`, the product measures
`μ_n = ν^{⊗ n}` on `EuclideanSpace ℝ (Fin n)` satisfy

  `ENNReal.ofReal (Real.sqrt (Real.pi / 2) * (σ_h / D_h)) ≤ ⨆ n ≥ 1, invCheegerConst μ_n`.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Optim.KLS

/-! ### 1. Product Measure on `EuclideanSpace ℝ (Fin n)` and Level Sets -/

/-- The `n`-fold product probability measure `ν^{⊗ n}` pushed forward to
`EuclideanSpace ℝ (Fin n)` via `MeasurableEquiv.toLp 2`. -/
noncomputable def prodMeasureEuclid (ν : Measure ℝ) (n : ℕ) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  (Measure.pi fun _ : Fin n => ν).map (MeasurableEquiv.toLp 2 (Fin n → ℝ))

lemma isProbabilityMeasure_prodMeasureEuclid (ν : Measure ℝ) [IsProbabilityMeasure ν] (n : ℕ) :
    IsProbabilityMeasure (prodMeasureEuclid ν n) := by
  unfold prodMeasureEuclid
  infer_instance

/-- Additive test function `G_n(x) = ∑ i, h (x i)` on `EuclideanSpace ℝ (Fin n)`. -/
def sumTest {n : ℕ} (h : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, h (x i)

/-- Euclidean gradient norm `|∇ G_n(x)|₂ = √(∑ i, (h' (x i))²)` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def gradNorm {n : ℕ} (h' : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt (∑ i : Fin n, (h' (x i)) ^ 2)

/-- Sublevel set `A_t = {x | G_n(x) ≤ t}`. -/
def sublevel {n : ℕ} (h : ℝ → ℝ) (t : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | sumTest h x ≤ t}

/-- Taylor shell `B_{t, ε} = {x | t < G_n(x) ≤ t + ε * |∇ G_n(x)|₂ + (M / 2) * ε²}`. -/
def taylorShell {n : ℕ} (h h' : ℝ → ℝ) (M t ε : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | t < sumTest h x ∧ sumTest h x ≤ t + ε * gradNorm h' x + M / 2 * ε ^ 2}

lemma measurable_sumTest {n : ℕ} {h : ℝ → ℝ} (hh : Continuous h) :
    Measurable (sumTest (n := n) h) := by
  unfold sumTest
  exact Finset.measurable_sum _ fun i _ => hh.measurable.comp (PiLp.continuous_apply 2 _ i).measurable

lemma measurable_gradNorm {n : ℕ} {h' : ℝ → ℝ} (hh' : Continuous h') :
    Measurable (gradNorm (n := n) h') := by
  unfold gradNorm
  exact Real.continuous_sqrt.measurable.comp <|
    Finset.measurable_sum _ fun i _ =>
      (hh'.measurable.comp (PiLp.continuous_apply 2 _ i).measurable).pow_const 2

lemma measurableSet_sublevel {n : ℕ} {h : ℝ → ℝ} (hh : Continuous h) (t : ℝ) :
    MeasurableSet (sublevel (n := n) h t) :=
  measurableSet_le (measurable_sumTest hh) measurable_const

/-! ### 2. Step 1A: Quadratic Taylor Inclusion `(A_t)_ε \ A_t ⊆ B_{t, ε}` -/

lemma quad_taylor_1d {h h' h'' : ℝ → ℝ} {M : ℝ}
    (hd1 : ∀ x, HasDerivAt h (h' x) x)
    (hd2 : ∀ x, HasDerivAt h' (h'' x) x)
    (hM2 : ∀ x, |h'' x| ≤ M) (a b : ℝ) :
    |h b - h a - h' a * (b - a)| ≤ M / 2 * (b - a) ^ 2 := by
  have hlip : ∀ x y, |h' y - h' x| ≤ M * |y - x| := fun x y => by
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := h') (f' := h'') (s := Set.univ) (C := M)
      (fun z _ => (hd2 z).hasDerivWithinAt) (fun z _ => by simpa [Real.norm_eq_abs] using hM2 z)
      convex_univ (mem_univ x) (mem_univ y)
    simpa [Real.norm_eq_abs] using hmv
  have hcont_r : Continuous (fun s : ℝ => h' (a + s) - h' a) :=
    ((continuous_iff_continuousAt.mpr fun x => (hd2 x).continuousAt).comp
      (continuous_const.add continuous_id)).sub continuous_const
  let r : ℝ → ℝ := fun s => h (a + s) - h a - h' a * s
  have hdr : ∀ s, HasDerivAt r (h' (a + s) - h' a) s := fun s => by
    have h1 : HasDerivAt (fun t => h (a + t)) (h' (a + s)) s := by
      simpa only [Function.comp_def, mul_one] using (hd1 (a + s)).comp s ((hasDerivAt_id s).const_add a)
    have h2 : HasDerivAt (fun t => h a) 0 s := hasDerivAt_const s _
    have h3 : HasDerivAt (fun t => h' a * t) (h' a) s := by
      simpa using (hasDerivAt_id s).const_mul (h' a)
    have := (h1.sub h2).sub h3
    convert this using 1; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := b - a)
    (fun s _ => hdr s) (hcont_r.intervalIntegrable 0 (b - a))
  have hr0 : r 0 = 0 := by simp [r]
  have hrba : r (b - a) = h b - h a - h' a * (b - a) := by simp [r]
  rw [hr0, sub_zero, hrba] at hftc
  rw [← hftc]
  set u := b - a
  by_cases hu : 0 ≤ u
  · calc |∫ s in (0 : ℝ)..u, (h' (a + s) - h' a)|
        ≤ ∫ s in (0 : ℝ)..u, |h' (a + s) - h' a| := by
          simpa [Real.norm_eq_abs] using
            intervalIntegral.norm_integral_le_integral_norm (f := fun s => h' (a + s) - h' a) hu
      _ ≤ ∫ s in (0 : ℝ)..u, (M * s) := by
          refine intervalIntegral.integral_mono_on hu (hcont_r.abs.intervalIntegrable _ _)
            ((continuous_id.const_mul M).intervalIntegrable _ _) fun s hs => ?_
          simpa [add_sub_cancel_left, abs_of_nonneg hs.1] using hlip a (a + s)
      _ = M / 2 * u ^ 2 := by
          rw [intervalIntegral.integral_const_mul, integral_id]; ring
  · push Not at hu
    rw [intervalIntegral.integral_symm, abs_neg]
    calc |∫ s in u..(0 : ℝ), (h' (a + s) - h' a)|
        ≤ ∫ s in u..(0 : ℝ), |h' (a + s) - h' a| := by
          simpa [Real.norm_eq_abs] using
            intervalIntegral.norm_integral_le_integral_norm (f := fun s => h' (a + s) - h' a) hu.le
      _ ≤ ∫ s in u..(0 : ℝ), (M * (-s)) := by
          refine intervalIntegral.integral_mono_on hu.le (hcont_r.abs.intervalIntegrable _ _)
            ((continuous_id.neg.const_mul M).intervalIntegrable _ _) fun s hs => ?_
          simpa [add_sub_cancel_left, abs_of_nonpos hs.2] using hlip a (a + s)
      _ = M / 2 * u ^ 2 := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_neg, integral_id]; ring

lemma sumTest_taylor_lower {n : ℕ} {h h' h'' : ℝ → ℝ} {M : ℝ}
    (hd1 : ∀ x, HasDerivAt h (h' x) x)
    (hd2 : ∀ x, HasDerivAt h' (h'' x) x)
    (hM2 : ∀ x, |h'' x| ≤ M)
    (x y : EuclideanSpace ℝ (Fin n)) :
    sumTest h x ≤ sumTest h y + gradNorm h' x * dist y x + M / 2 * (dist y x) ^ 2 := by
  have hcoord : ∀ i : Fin n,
      h (x i) ≤ h (y i) - h' (x i) * (y i - x i) + M / 2 * (y i - x i) ^ 2 := fun i => by
    have ht := (abs_le.mp (quad_taylor_1d hd1 hd2 hM2 (x i) (y i))).1
    linarith
  have hsum : sumTest h x ≤ sumTest h y - ∑ i : Fin n, h' (x i) * (y i - x i) +
      M / 2 * ∑ i : Fin n, (y i - x i) ^ 2 := by
    unfold sumTest
    calc ∑ i : Fin n, h (x i)
        ≤ ∑ i : Fin n, (h (y i) - h' (x i) * (y i - x i) + M / 2 * (y i - x i) ^ 2) :=
          Finset.sum_le_sum fun i _ => hcoord i
      _ = ∑ i : Fin n, h (y i) - ∑ i : Fin n, h' (x i) * (y i - x i) +
            M / 2 * ∑ i : Fin n, (y i - x i) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hdist_sq : ∑ i : Fin n, (y i - x i) ^ 2 = (dist y x) ^ 2 := by
    rw [dist_eq_norm, PiLp.norm_sq_eq_of_L2]
    congr 1; ext i; simp [Real.norm_eq_abs, sq_abs]
  have hcs : -(∑ i : Fin n, h' (x i) * (y i - x i)) ≤ gradNorm h' x * dist y x := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin n => h' (x i))
      (fun i : Fin n => y i - x i)
    rw [hdist_sq] at hsq
    have hgn_sq : (gradNorm h' x) ^ 2 = ∑ i : Fin n, (h' (x i)) ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
    rw [← hgn_sq] at hsq
    have hnn : 0 ≤ gradNorm h' x * dist y x := mul_nonneg (Real.sqrt_nonneg _) dist_nonneg
    have habs : |∑ i : Fin n, h' (x i) * (y i - x i)| ≤ gradNorm h' x * dist y x := by
      rw [← sq_le_sq₀ (abs_nonneg _) hnn, sq_abs, mul_pow]
      exact hsq
    linarith [(abs_le.mp habs).1]
  rw [hdist_sq] at hsum
  linarith

lemma cthickening_diff_subset_taylorShell {n : ℕ} {h h' h'' : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hd1 : ∀ x, HasDerivAt h (h' x) x)
    (hd2 : ∀ x, HasDerivAt h' (h'' x) x)
    (hM2 : ∀ x, |h'' x| ≤ M) (t ε : ℝ) (hε : 0 < ε) :
    Metric.cthickening ε (sublevel (n := n) h t) \ sublevel (n := n) h t ⊆
      taylorShell (n := n) h h' M t ε := by
  intro x ⟨hx_thick, hx_not⟩
  refine ⟨lt_of_not_ge hx_not, ?_⟩
  -- For every η > 0, there exists y ∈ sublevel h t with dist y x < ε + η.
  have hbound : ∀ η : ℝ, 0 < η →
      sumTest h x ≤ t + (ε + η) * gradNorm h' x + M / 2 * (ε + η) ^ 2 := fun η hη => by
    have hlt : Metric.infEDist x (sublevel h t) < ENNReal.ofReal (ε + η) := by
      have hle : Metric.infEDist x (sublevel h t) ≤ ENNReal.ofReal ε := hx_thick
      exact lt_of_le_of_lt hle (ENNReal.ofReal_lt_ofReal_iff (by linarith) |>.mpr (by linarith))
    obtain ⟨y, hy_mem, hy_dist⟩ := (Metric.infEDist_lt_iff).mp hlt
    have hdist_lt : dist y x < ε + η := by
      rw [dist_comm, ← ENNReal.ofReal_lt_ofReal_iff (by linarith), ← edist_dist]
      exact hy_dist
    have htl := sumTest_taylor_lower hd1 hd2 hM2 x y
    have hyt : sumTest h y ≤ t := hy_mem
    have hgn_nn : 0 ≤ gradNorm h' x := Real.sqrt_nonneg _
    have hd_nn : 0 ≤ dist y x := dist_nonneg
    have h1 : gradNorm h' x * dist y x ≤ (ε + η) * gradNorm h' x := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right hdist_lt.le hgn_nn
    have h2 : M / 2 * (dist y x) ^ 2 ≤ M / 2 * (ε + η) ^ 2 := by
      have hsq : (dist y x) ^ 2 ≤ (ε + η) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_left hsq (by linarith)
    linarith
  -- Let η → 0⁺ via continuity
  have hlim : Tendsto (fun η : ℝ => t + (ε + η) * gradNorm h' x + M / 2 * (ε + η) ^ 2)
      (𝓝[>] 0) (𝓝 (t + (ε + 0) * gradNorm h' x + M / 2 * (ε + 0) ^ 2)) :=
    ((continuous_const.add ((continuous_const.add continuous_id).mul continuous_const)).add
      (continuous_const.mul ((continuous_const.add continuous_id).pow 2))).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hge : sumTest h x ≤ t + (ε + 0) * gradNorm h' x + M / 2 * (ε + 0) ^ 2 :=
    ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun η hη => hbound η hη)
  simpa using hge

/-! ### 3. Step 1B: Fatou–Tonelli–DCT Level-Set Averaging -/

lemma gradNorm_le {n : ℕ} {h' : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L) (hL' : ∀ x, |h' x| ≤ L)
    (x : EuclideanSpace ℝ (Fin n)) :
    gradNorm h' x ≤ L * Real.sqrt n := by
  unfold gradNorm
  have hsum : ∑ i : Fin n, (h' (x i)) ^ 2 ≤ (n : ℝ) * L ^ 2 := by
    calc ∑ i : Fin n, (h' (x i)) ^ 2
        ≤ ∑ _i : Fin n, L ^ 2 := Finset.sum_le_sum fun i _ => by
          rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (h' (x i)), hL' (x i)]) (hL' (x i))
      _ = (n : ℝ) * L ^ 2 := by simp
  calc Real.sqrt (∑ i : Fin n, (h' (x i)) ^ 2)
      ≤ Real.sqrt ((n : ℝ) * L ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt (L ^ 2 * (n : ℝ)) := by ring_nf
    _ = L * Real.sqrt n := by rw [Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL]

lemma exists_level_minkowskiBoundary_le {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure μ]
    {h h' h'' : ℝ → ℝ} {L M : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hd1 : ∀ x, HasDerivAt h (h' x) x)
    (hd2 : ∀ x, HasDerivAt h' (h'' x) x)
    (hL' : ∀ x, |h' x| ≤ L) (hM2 : ∀ x, |h'' x| ≤ M)
    {a b : ℝ} (hab : a < b) :
    ∃ t ∈ Set.Icc a b,
      minkowskiBoundary μ (sublevel h t) ≤
        ENNReal.ofReal ((b - a)⁻¹ *
          ∫ x, (Set.Icc a b).indicator (fun _ => (1 : ℝ)) (sumTest h x) * gradNorm h' x ∂μ) := by
  have hch : Continuous h := continuous_iff_continuousAt.mpr fun x => (hd1 x).continuousAt
  have hch' : Continuous h' := continuous_iff_continuousAt.mpr fun x => (hd2 x).continuousAt
  -- Define g_k(t) = (k+1) * μ (taylorShell h h' M t (k+1)⁻¹) and g(t) = liminf_k g_k(t).
  let ε : ℕ → ℝ := fun k => ((k + 1 : ℕ) : ℝ)⁻¹
  have hε_pos : ∀ k, 0 < ε k := fun k => inv_pos.mpr (by positivity)
  let g_k : ℕ → ℝ → ℝ≥0∞ := fun k t =>
    ((k + 1 : ℕ) : ℝ≥0∞) * μ (taylorShell h h' M t (ε k))
  let g : ℝ → ℝ≥0∞ := fun t => Filter.liminf (fun k => g_k k t) atTop
  -- 1. Pointwise bound: minkowskiBoundary μ (sublevel h t) ≤ g t
  have hmb_le : ∀ t : ℝ, minkowskiBoundary μ (sublevel h t) ≤ g t := fun t => by
    unfold minkowskiBoundary g
    have htend : Tendsto ε atTop (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall hε_pos)
      exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    calc Filter.liminf (fun r : ℝ => (μ (Metric.cthickening r (sublevel h t)) - μ (sublevel h t)) /
              ENNReal.ofReal r) (𝓝[>] 0)
        ≤ Filter.liminf (fun k : ℕ => (μ (Metric.cthickening (ε k) (sublevel h t)) - μ (sublevel h t)) /
              ENNReal.ofReal (ε k)) atTop :=
          htend.liminf_le_liminf_comp
      _ ≤ Filter.liminf (fun k : ℕ => g_k k t) atTop := by
          refine Filter.liminf_le_liminf (Eventually.of_forall fun k => ?_)
          have hdiff : μ (Metric.cthickening (ε k) (sublevel h t)) - μ (sublevel h t) ≤
              μ (Metric.cthickening (ε k) (sublevel h t) \ sublevel h t) := by
            rw [tsub_le_iff_right]
            calc μ (Metric.cthickening (ε k) (sublevel h t))
                ≤ μ ((Metric.cthickening (ε k) (sublevel h t) \ sublevel h t) ∪ sublevel h t) :=
                  measure_mono fun x hx => by by_cases h' : x ∈ sublevel h t <;> [exact Or.inr h'; exact Or.inl ⟨hx, h'⟩]
              _ ≤ μ (Metric.cthickening (ε k) (sublevel h t) \ sublevel h t) + μ (sublevel h t) :=
                  measure_union_le _ _
          have hshell := measure_mono (μ := μ) (cthickening_diff_subset_taylorShell hM hd1 hd2 hM2 t (ε k) (hε_pos k))
          have hinv : (ENNReal.ofReal (ε k))⁻¹ = ((k + 1 : ℕ) : ℝ≥0∞) := by
            rw [← ENNReal.ofReal_inv_of_pos (hε_pos k)]
            dsimp only [ε]
            rw [inv_inv, ENNReal.ofReal_natCast]
          rw [div_eq_mul_inv, hinv, mul_comm]
          have h12 : μ (Metric.cthickening (ε k) (sublevel h t)) - μ (sublevel h t) ≤
              μ (taylorShell h h' M t (ε k)) := hdiff.trans hshell
          dsimp only [g_k]
          gcongr
  -- 2. Joint measurability of shell and Tonelli + Fatou bound on ∫⁻ t in Icc a b, g t
  have hmeas_shell : ∀ k, MeasurableSet {p : ℝ × EuclideanSpace ℝ (Fin n) |
      p.2 ∈ taylorShell h h' M p.1 (ε k)} := fun k => by
    have mG : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin n) => sumTest h p.2) :=
      (measurable_sumTest hch).comp measurable_snd
    have mN : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin n) => gradNorm h' p.2) :=
      (measurable_gradNorm hch').comp measurable_snd
    exact (measurableSet_lt measurable_fst mG).inter
      (measurableSet_le mG ((measurable_fst.add (measurable_const.mul mN)).add measurable_const))
  have hmeas_mu : ∀ k, Measurable (fun t => μ (taylorShell h h' M t (ε k))) := fun k => by
    have hEq : (fun t => μ (taylorShell h h' M t (ε k))) =
        fun t => ∫⁻ x, {p : ℝ × EuclideanSpace ℝ (Fin n) |
          p.2 ∈ taylorShell h h' M p.1 (ε k)}.indicator (fun _ => 1) (t, x) ∂μ := by
      ext t
      have hind : (fun x : EuclideanSpace ℝ (Fin n) =>
          {p : ℝ × EuclideanSpace ℝ (Fin n) | p.2 ∈ taylorShell h h' M p.1 (ε k)}.indicator
            (fun _ => (1 : ℝ≥0∞)) (t, x)) =
          (taylorShell h h' M t (ε k)).indicator (fun _ => (1 : ℝ≥0∞)) := by
        ext x; by_cases hx : x ∈ taylorShell h h' M t (ε k) <;> simp [hx]
      have hms : MeasurableSet (taylorShell h h' M t (ε k)) :=
        (hmeas_shell k).preimage (measurable_const.prodMk measurable_id)
      rw [hind, lintegral_indicator hms]
      simp
    rw [hEq]
    exact Measurable.lintegral_prod_right' (measurable_const.indicator (hmeas_shell k))
  have hmeas_gk : ∀ k, Measurable (g_k k) := fun k => measurable_const.mul (hmeas_mu k)
  let F : ℕ → EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun k x =>
    ({x : EuclideanSpace ℝ (Fin n) | a < sumTest h x ∧
        sumTest h x ≤ b + ε k * (L * Real.sqrt n) + M / 2 * (ε k) ^ 2}).indicator
      (fun y => ENNReal.ofReal (gradNorm h' y + M / 2 * ε k)) x
  let F_lim : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun x =>
    ({x : EuclideanSpace ℝ (Fin n) | a < sumTest h x ∧ sumTest h x ≤ b}).indicator
      (fun y => ENNReal.ofReal (gradNorm h' y)) x
  have hstep_k : ∀ k, ∫⁻ t in Set.Icc a b, g_k k t ∂volume ≤ ∫⁻ x, F k x ∂μ := fun k => by
    have hton : ∫⁻ t in Set.Icc a b, μ (taylorShell h h' M t (ε k)) ∂volume =
        ∫⁻ x, (volume.restrict (Set.Icc a b)) {t : ℝ | x ∈ taylorShell h h' M t (ε k)} ∂μ := by
      let chi : ℝ → EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun t x =>
        {p : ℝ × EuclideanSpace ℝ (Fin n) | p.2 ∈ taylorShell h h' M p.1 (ε k)}.indicator
          (fun _ => (1 : ℝ≥0∞)) (t, x)
      have h1 : ∀ t, μ (taylorShell h h' M t (ε k)) = ∫⁻ x, chi t x ∂μ := fun t => by
        have hind : chi t = (taylorShell h h' M t (ε k)).indicator (fun _ => (1 : ℝ≥0∞)) := by
          ext x; dsimp only [chi]; by_cases hx : x ∈ taylorShell h h' M t (ε k) <;> simp [hx]
        have hms : MeasurableSet (taylorShell h h' M t (ε k)) :=
          (hmeas_shell k).preimage (measurable_const.prodMk measurable_id)
        rw [hind, lintegral_indicator hms]
        simp
      have hchi_meas : AEMeasurable (Function.uncurry chi) ((volume.restrict (Set.Icc a b)).prod μ) := by
        have : Function.uncurry chi =
            {p : ℝ × EuclideanSpace ℝ (Fin n) | p.2 ∈ taylorShell h h' M p.1 (ε k)}.indicator
              (fun _ => (1 : ℝ≥0∞)) := by ext ⟨t, x⟩; rfl
        rw [this]
        exact (measurable_const.indicator (hmeas_shell k)).aemeasurable
      simp_rw [h1]
      rw [lintegral_lintegral_swap hchi_meas]
      congr 1; ext x
      have hind2 : (fun t => chi t x) =
          {t : ℝ | x ∈ taylorShell h h' M t (ε k)}.indicator (fun _ => (1 : ℝ≥0∞)) := by
        ext t; dsimp only [chi]; by_cases ht : x ∈ taylorShell h h' M t (ε k) <;> simp [ht]
      have hmt : MeasurableSet {t : ℝ | x ∈ taylorShell h h' M t (ε k)} :=
        (hmeas_shell k).preimage (measurable_id.prodMk measurable_const)
      rw [hind2, lintegral_indicator hmt]
      simp
    calc ∫⁻ t in Set.Icc a b, g_k k t ∂volume
        = ((k + 1 : ℕ) : ℝ≥0∞) * ∫⁻ t in Set.Icc a b, μ (taylorShell h h' M t (ε k)) ∂volume :=
          lintegral_const_mul _ (hmeas_mu k)
      _ = ∫⁻ x, ((k + 1 : ℕ) : ℝ≥0∞) *
            (volume.restrict (Set.Icc a b)) {t : ℝ | x ∈ taylorShell h h' M t (ε k)} ∂μ := by
          rw [hton, ← lintegral_const_mul']
          exact ENNReal.natCast_ne_top _
      _ ≤ ∫⁻ x, F k x ∂μ := by
          refine lintegral_mono fun x => ?_
          set r := ε k * gradNorm h' x + M / 2 * (ε k) ^ 2
          have hset : {t : ℝ | x ∈ taylorShell h h' M t (ε k)} = Set.Ico (sumTest h x - r) (sumTest h x) := by
            ext t; simp only [Set.mem_ofPred_eq, taylorShell, mem_Ico]; dsimp only [r]
            constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
          rw [hset, Measure.restrict_apply measurableSet_Ico]
          by_cases hx : x ∈ {x : EuclideanSpace ℝ (Fin n) | a < sumTest h x ∧
              sumTest h x ≤ b + ε k * (L * Real.sqrt n) + M / 2 * (ε k) ^ 2}
          · rw [show F k x = ENNReal.ofReal (gradNorm h' x + M / 2 * ε k) from
              Set.indicator_of_mem hx _]
            have hvol : volume (Set.Ico (sumTest h x - r) (sumTest h x) ∩ Set.Icc a b) ≤
                ENNReal.ofReal r := by
              calc volume (Set.Ico (sumTest h x - r) (sumTest h x) ∩ Set.Icc a b)
                  ≤ volume (Set.Ico (sumTest h x - r) (sumTest h x)) := measure_mono inter_subset_left
                _ = ENNReal.ofReal r := by rw [Real.volume_Ico]; ring_nf
            have hmul : ((k + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal r =
                ENNReal.ofReal (gradNorm h' x + M / 2 * ε k) := by
              rw [← ENNReal.ofReal_natCast (k + 1), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
              congr 1
              have hkpos : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
              dsimp only [r, ε]
              field_simp
            exact (by gcongr : _ ≤ ((k + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal r).trans_eq hmul
          · have hempty : Set.Ico (sumTest h x - r) (sumTest h x) ∩ Set.Icc a b = ∅ := by
              ext t
              simp only [mem_inter_iff, mem_Ico, mem_Icc, mem_empty_iff_false, iff_false, not_and]
              intro ⟨h1, h2⟩ h3 h4
              have hr_le : r ≤ ε k * (L * Real.sqrt n) + M / 2 * (ε k) ^ 2 := by
                have := gradNorm_le hL hL' x
                have := (hε_pos k).le
                dsimp only [r]; nlinarith
              exact hx ⟨by linarith, by linarith⟩
            rw [hempty, measure_empty, mul_zero]
            exact zero_le
  -- 3. Apply Fatou + DCT as k → ∞
  have hdct : Tendsto (fun k => ∫⁻ x, F k x ∂μ) atTop (𝓝 (∫⁻ x, F_lim x ∂μ)) := by
    refine tendsto_lintegral_of_dominated_convergence
      (bound := fun _ => ENNReal.ofReal (L * Real.sqrt n + M / 2)) ?_ ?_ ?_ ?_
    · intro k
      refine Measurable.indicator (ENNReal.measurable_ofReal.comp ((measurable_gradNorm hch').add measurable_const)) ?_
      exact (measurableSet_lt measurable_const (measurable_sumTest hch)).inter
        (measurableSet_le (measurable_sumTest hch) measurable_const)
    · intro k
      refine ae_of_all _ fun x => ?_
      dsimp only [F]
      by_cases hx : x ∈ {x : EuclideanSpace ℝ (Fin n) | a < sumTest h x ∧
          sumTest h x ≤ b + ε k * (L * Real.sqrt n) + M / 2 * (ε k) ^ 2}
      · rw [Set.indicator_of_mem hx]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 := gradNorm_le hL hL' x
        have h2 : ε k ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos k)
        nlinarith
      · rw [Set.indicator_of_notMem hx]; exact zero_le
    · simp
    · refine ae_of_all _ fun x => ?_
      by_cases hxa : a < sumTest h x
      · by_cases hxb : sumTest h x ≤ b
        · have hev : ∀ k, F k x = ENNReal.ofReal (gradNorm h' x + M / 2 * ε k) := fun k => by
            have hnn : 0 ≤ ε k * (L * Real.sqrt n) + M / 2 * (ε k) ^ 2 := by
              have := (hε_pos k).le; positivity
            have hmem : x ∈ {y : EuclideanSpace ℝ (Fin n) | a < sumTest h y ∧
                sumTest h y ≤ b + ε k * (L * Real.sqrt n) + M / 2 * (ε k) ^ 2} := ⟨hxa, by linarith⟩
            exact Set.indicator_of_mem hmem _
          simp_rw [hev]
          have hmem_lim : x ∈ {y : EuclideanSpace ℝ (Fin n) | a < sumTest h y ∧ sumTest h y ≤ b} :=
            ⟨hxa, hxb⟩
          rw [show F_lim x = ENNReal.ofReal (gradNorm h' x) from Set.indicator_of_mem hmem_lim _]
          have hε0 : Tendsto ε atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
          have hlim_r : Tendsto (fun k => gradNorm h' x + M / 2 * ε k) atTop (𝓝 (gradNorm h' x + M / 2 * 0)) :=
            tendsto_const_nhds.add (tendsto_const_nhds.mul hε0)
          simpa only [Function.comp_def, mul_zero, add_zero] using
            ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim_r
        · push Not at hxb
          rw [show F_lim x = 0 from Set.indicator_of_notMem (fun h => not_lt.mpr h.2 hxb) _]
          have hε0 : Tendsto (fun k => ε k * (L * Real.sqrt n) + M / 2 * (ε k) ^ 2) atTop (𝓝 0) := by
            have h0 : Tendsto ε atTop (𝓝 0) :=
              tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
            simpa using (h0.mul_const (L * Real.sqrt n)).add ((h0.pow 2).const_mul (M / 2))
          have hev : ∀ᶠ k in atTop, F k x = 0 := by
            filter_upwards [hε0.eventually (gt_mem_nhds (sub_pos.mpr hxb))] with k hk
            exact Set.indicator_of_notMem (fun h => by linarith [h.2]) _
          exact tendsto_const_nhds.congr' (hev.mono fun k hk => hk.symm)
      · have hev : ∀ k, F k x = 0 := fun k => Set.indicator_of_notMem (fun h => hxa h.1) _
        simp_rw [hev]
        rw [show F_lim x = 0 from Set.indicator_of_notMem (fun h => hxa h.1) _]
        exact tendsto_const_nhds
  have hint_g : ∫⁻ t in Set.Icc a b, g t ∂volume ≤ ∫⁻ x, F_lim x ∂μ := by
    calc ∫⁻ t in Set.Icc a b, g t ∂volume
        ≤ Filter.liminf (fun k => ∫⁻ t in Set.Icc a b, g_k k t ∂volume) atTop :=
          lintegral_liminf_le hmeas_gk
      _ ≤ Filter.liminf (fun k => ∫⁻ x, F k x ∂μ) atTop :=
          Filter.liminf_le_liminf (Eventually.of_forall hstep_k)
      _ = ∫⁻ x, F_lim x ∂μ := hdct.liminf_eq
  -- 4. Compare ∫⁻ F_lim to Bochner integral over Icc a b and average on [a, b]
  set I_real := ∫ x, (Set.Icc a b).indicator (fun _ => (1 : ℝ)) (sumTest h x) * gradNorm h' x ∂μ
  have hI_nonneg : 0 ≤ I_real := integral_nonneg fun x => by
    refine mul_nonneg ?_ (Real.sqrt_nonneg _)
    by_cases hx : sumTest h x ∈ Set.Icc a b <;> simp [hx]
  have hI_int : Integrable (fun x => (Set.Icc a b).indicator (fun _ => (1 : ℝ)) (sumTest h x) * gradNorm h' x) μ := by
    refine Integrable.of_bound ?_ (L * Real.sqrt n) ?_
    · exact (((measurable_const.indicator measurableSet_Icc).comp (measurable_sumTest hch)).mul
        (measurable_gradNorm hch')).aestronglyMeasurable
    · filter_upwards with x
      rw [Real.norm_eq_abs, abs_mul]
      have h1 : |(Set.Icc a b).indicator (fun _ => (1 : ℝ)) (sumTest h x)| ≤ 1 := by
        by_cases hx : sumTest h x ∈ Set.Icc a b <;> simp [hx]
      have h2 : |gradNorm h' x| ≤ L * Real.sqrt n := by
        rw [abs_of_nonneg (by unfold gradNorm; exact Real.sqrt_nonneg _)]; exact gradNorm_le hL hL' x
      calc _ ≤ 1 * (L * Real.sqrt n) := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
        _ = L * Real.sqrt n := one_mul _
  have hF_le_I : ∫⁻ x, F_lim x ∂μ ≤ ENNReal.ofReal I_real := by
    rw [ofReal_integral_eq_lintegral_ofReal hI_int (ae_of_all _ fun x =>
      mul_nonneg (by by_cases hx : sumTest h x ∈ Set.Icc a b <;> simp [hx]) (Real.sqrt_nonneg _))]
    refine lintegral_mono fun x => ?_
    dsimp only [F_lim]
    by_cases hx : x ∈ {y : EuclideanSpace ℝ (Fin n) | a < sumTest h y ∧ sumTest h y ≤ b}
    · have hI : sumTest h x ∈ Set.Icc a b := ⟨hx.1.le, hx.2⟩
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hI, one_mul]
    · rw [Set.indicator_of_notMem hx]; exact zero_le
  have havg : ∫⁻ t in Set.Icc a b, g t ∂volume ≤ ENNReal.ofReal I_real := hint_g.trans hF_le_I
  -- Pigeonhole on [a, b]: if ∀ t ∈ Icc a b, R < g t then (b - a) * R < ∫⁻ g, contradiction
  set R := ENNReal.ofReal ((b - a)⁻¹ * I_real)
  by_contra hno
  push Not at hno
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hvol_pos : (0 : ℝ≥0∞) < volume (Set.Icc a b) := by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_pos.mpr hba_pos
  have hvol_ne_top : volume (Set.Icc a b) ≠ ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  -- Since g t > R for all t ∈ Icc a b, the union ⋃ m, {t ∈ Icc a b | g t ≥ R + 1/(m+1)} covers Icc a b
  have hR_ne_top : R ≠ ⊤ := ENNReal.ofReal_ne_top
  have hcover : Set.Icc a b ⊆ ⋃ m : ℕ, {t ∈ Set.Icc a b | R + ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ g t} := by
    intro t ht
    have hgt : R < g t := lt_of_lt_of_le (hno t ht) (hmb_le t)
    have hsub_pos : 0 < g t - R := tsub_pos_of_lt hgt
    obtain ⟨m, hm⟩ : ∃ m : ℕ, ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ g t - R := by
      by_cases htop : g t - R = ⊤
      · exact ⟨0, htop ▸ le_top⟩
      · have hr_pos : 0 < (g t - R).toReal := ENNReal.toReal_pos hsub_pos.ne' htop
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt hr_pos
        refine ⟨m, ?_⟩
        rw [← ENNReal.ofReal_toReal htop, show ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / ((m : ℝ) + 1)) by
          rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity),
            ENNReal.ofReal_add (Nat.cast_nonneg m) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
          norm_cast]
        exact ENNReal.ofReal_le_ofReal hm.le
    refine Set.mem_iUnion.mpr ⟨m, ht, ?_⟩
    calc R + ((m + 1 : ℕ) : ℝ≥0∞)⁻¹
        ≤ R + (g t - R) := add_le_add (le_refl R) hm
      _ = g t := add_tsub_cancel_of_le hgt.le
  have hex_m : ∃ m : ℕ, 0 < volume {t ∈ Set.Icc a b | R + ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ g t} := by
    by_contra hall
    push Not at hall
    have hzero : volume (Set.Icc a b) = 0 := by
      refine le_antisymm ?_ zero_le
      calc volume (Set.Icc a b)
          ≤ volume (⋃ m : ℕ, {t ∈ Set.Icc a b | R + ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ g t}) := measure_mono hcover
        _ ≤ ∑' m : ℕ, volume {t ∈ Set.Icc a b | R + ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ g t} := measure_iUnion_le _
        _ = 0 := by
            have h0 : ∀ m : ℕ, volume {t ∈ Set.Icc a b | R + ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ g t} = 0 :=
              fun m => le_antisymm (hall m) zero_le
            simp_rw [h0]
            simp
    exact hvol_pos.ne' hzero
  obtain ⟨m, hm_pos⟩ := hex_m
  set S_m := {t ∈ Set.Icc a b | R + ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ g t}
  have hmeas_g : Measurable g := Measurable.liminf hmeas_gk
  have hmeas_Sm : MeasurableSet S_m :=
    measurableSet_Icc.inter (measurableSet_le measurable_const hmeas_g)
  have hlower : volume (Set.Icc a b) * R + volume S_m * ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤
      ∫⁻ t in Set.Icc a b, g t ∂volume := by
    have h1 : ∀ t ∈ Set.Icc a b,
        R + S_m.indicator (fun _ => ((m + 1 : ℕ) : ℝ≥0∞)⁻¹) t ≤ g t := fun t ht => by
      by_cases htm : t ∈ S_m
      · rw [Set.indicator_of_mem htm]; exact htm.2
      · rw [Set.indicator_of_notMem htm, add_zero]; exact (hno t ht).le.trans (hmb_le t)
    have hL1 : ∫⁻ _t in Set.Icc a b, R ∂volume = volume (Set.Icc a b) * R := by
      rw [setLIntegral_const, mul_comm]
    have hL2 : ∫⁻ t in Set.Icc a b, S_m.indicator (fun _ => ((m + 1 : ℕ) : ℝ≥0∞)⁻¹) t ∂volume =
        volume S_m * ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
      rw [lintegral_indicator hmeas_Sm, Measure.restrict_restrict hmeas_Sm,
        inter_eq_left.mpr (fun _ h => h.1), setLIntegral_const, mul_comm]
    calc volume (Set.Icc a b) * R + volume S_m * ((m + 1 : ℕ) : ℝ≥0∞)⁻¹
        = ∫⁻ _t in Set.Icc a b, R ∂volume +
            ∫⁻ t in Set.Icc a b, S_m.indicator (fun _ => ((m + 1 : ℕ) : ℝ≥0∞)⁻¹) t ∂volume := by
          rw [hL1, hL2]
      _ = ∫⁻ t in Set.Icc a b, (R + S_m.indicator (fun _ => ((m + 1 : ℕ) : ℝ≥0∞)⁻¹) t) ∂volume :=
          (lintegral_add_left measurable_const _).symm
      _ ≤ ∫⁻ t in Set.Icc a b, g t ∂volume := setLIntegral_mono' measurableSet_Icc h1
  have hprod : volume (Set.Icc a b) * R = ENNReal.ofReal I_real := by
    rw [Real.volume_Icc, ← ENNReal.ofReal_mul hba_pos.le]
    congr 1; field_simp
  rw [hprod] at hlower
  have hpos_term : (0 : ℝ≥0∞) < volume S_m * ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
    ENNReal.mul_pos hm_pos.ne' (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
  have hstrict : ENNReal.ofReal I_real < ENNReal.ofReal I_real + volume S_m * ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
    ENNReal.lt_add_right ENNReal.ofReal_ne_top hpos_term.ne'
  exact not_lt.mpr havg (lt_of_lt_of_le hstrict hlower)

/-! ### 4. Step 2 & Step 3: Elementary Cauchy–Schwarz + Lindeberg Master Lifting Theorem -/

lemma integral_indicator_one_eq_toReal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (hs : MeasurableSet s) :
    ∫ x, s.indicator (fun _ => (1 : ℝ)) x ∂μ = (μ s).toReal := by
  have h1 : (fun _ : α => (1 : ℝ)) = 1 := rfl
  rw [h1, integral_indicator_one hs, Measure.real]

lemma integral_comp_indicator_one_eq_toReal {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {f : α → β} {s : Set β} (hf : Measurable f) (hs : MeasurableSet s) :
    ∫ x, s.indicator (fun _ => (1 : ℝ)) (f x) ∂μ = (μ (f ⁻¹' s)).toReal := by
  have hEq : (fun x => s.indicator (fun _ => (1 : ℝ)) (f x)) =
      (f ⁻¹' s).indicator (fun _ => (1 : ℝ)) := by
    ext x; by_cases hx : f x ∈ s <;> simp [hx]
  rw [hEq, integral_indicator_one_eq_toReal (hs.preimage hf)]

lemma real_cauchy_schwarz_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u v : α → ℝ}
    (hu2 : Integrable (fun x => (u x) ^ 2) μ) (hv2 : Integrable (fun x => (v x) ^ 2) μ)
    (huv : Integrable (fun x => u x * v x) μ) :
    ∫ x, u x * v x ∂μ ≤ Real.sqrt (∫ x, (u x) ^ 2 ∂μ) * Real.sqrt (∫ x, (v x) ^ 2 ∂μ) := by
  set A := ∫ x, (u x) ^ 2 ∂μ
  set B := ∫ x, (v x) ^ 2 ∂μ
  have hA : 0 ≤ A := integral_nonneg fun x => sq_nonneg _
  have hB : 0 ≤ B := integral_nonneg fun x => sq_nonneg _
  -- For every c > 0, ∫ u v ≤ (c/2) A + (1/(2c)) B
  have hamgm : ∀ c : ℝ, 0 < c → ∫ x, u x * v x ∂μ ≤ c / 2 * A + (2 * c)⁻¹ * B := fun c hc => by
    have hpt : ∀ x, u x * v x ≤ c / 2 * (u x) ^ 2 + (2 * c)⁻¹ * (v x) ^ 2 := fun x => by
      have hsq : 0 ≤ (c * u x - v x) ^ 2 := sq_nonneg _
      have : c / 2 * (u x) ^ 2 + (2 * c)⁻¹ * (v x) ^ 2 - u x * v x =
          (2 * c)⁻¹ * (c * u x - v x) ^ 2 := by field_simp; ring
      have hpos : 0 ≤ (2 * c)⁻¹ * (c * u x - v x) ^ 2 := mul_nonneg (by positivity) hsq
      linarith
    calc ∫ x, u x * v x ∂μ
        ≤ ∫ x, (c / 2 * (u x) ^ 2 + (2 * c)⁻¹ * (v x) ^ 2) ∂μ :=
          integral_mono huv ((hu2.const_mul _).add (hv2.const_mul _)) hpt
      _ = c / 2 * A + (2 * c)⁻¹ * B := by
          rw [integral_add (hu2.const_mul _) (hv2.const_mul _), integral_const_mul, integral_const_mul]
  by_cases hA0 : A = 0
  · have hle0 : ∫ x, u x * v x ∂μ ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      rw [zero_add]
      have h1 := hamgm (B / (2 * ε) + 1) (by positivity)
      rw [hA0, mul_zero, zero_add] at h1
      have h2 : (2 * (B / (2 * ε) + 1))⁻¹ * B ≤ ε := by
        rw [inv_mul_le_iff₀ (by positivity)]
        have hεne : ε ≠ 0 := hε.ne'
        have hmul : 2 * (B / (2 * ε) + 1) * ε = B + 2 * ε := by field_simp
        linarith
      exact h1.trans h2
    have hnn : 0 ≤ Real.sqrt A * Real.sqrt B := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    linarith
  · by_cases hB0 : B = 0
    · have hle0 : ∫ x, u x * v x ∂μ ≤ 0 := by
        refine le_of_forall_pos_le_add fun ε hε => ?_
        rw [zero_add]
        have h1 := hamgm (ε / A) (div_pos hε (lt_of_le_of_ne hA (Ne.symm hA0)))
        rw [hB0, mul_zero, add_zero] at h1
        have h2 : ε / A / 2 * A ≤ ε := by
          have : ε / A / 2 * A = ε / 2 := by field_simp
          linarith
        exact h1.trans h2
      have hnn : 0 ≤ Real.sqrt A * Real.sqrt B := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      linarith
    · have hAp : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have hBp : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
      have hc : 0 < Real.sqrt B / Real.sqrt A := div_pos (Real.sqrt_pos.mpr hBp) (Real.sqrt_pos.mpr hAp)
      have h1 := hamgm (Real.sqrt B / Real.sqrt A) hc
      have heq : Real.sqrt B / Real.sqrt A / 2 * A + (2 * (Real.sqrt B / Real.sqrt A))⁻¹ * B =
          Real.sqrt A * Real.sqrt B := by
        have hAs : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt hA
        have hBs : Real.sqrt B * Real.sqrt B = B := Real.mul_self_sqrt hB
        have hAne : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hAp).ne'
        have hBne : Real.sqrt B ≠ 0 := (Real.sqrt_pos.mpr hBp).ne'
        field_simp
        nlinarith [hAs, hBs]
      linarith

/-- Helper: Lindeberg quantitative comparison for standardized sums `∑ i, (h (x i) - μ_h) / (σ_h √n)`
against `gaussianReal 0 1`. -/
lemma lindeberg_standardized_bound {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {h : ℝ → ℝ} {B : ℝ} (hch : Continuous h) (hBh : ∀ x, |h x| ≤ B)
    (hσ_pos : 0 < Real.sqrt (∫ x, (h x - ∫ y, h y ∂ν) ^ 2 ∂ν))
    {φ φ' φ'' : ℝ → ℝ} {C3 : ℝ} (hφ : HasCubicTaylor φ φ' φ'' C3)
    (n : ℕ) (hn : 1 ≤ n) :
    let μ_h := ∫ y, h y ∂ν
    let σ_h := Real.sqrt (∫ x, (h x - μ_h) ^ 2 ∂ν)
    let K3 := ((2 * B) / σ_h) ^ 3 + ∫ z, |z| ^ 3 ∂(gaussianReal 0 1)
    |(∫ x : Fin n → ℝ, φ ((∑ i : Fin n, h (x i) - n * μ_h) / (σ_h * Real.sqrt n))
        ∂(Measure.pi fun _ => ν)) -
      ∫ z, φ z ∂(gaussianReal 0 1)| ≤
        C3 / 6 * K3 / Real.sqrt n := by
  intro μ_h σ_h K3
  have hσ_ne : σ_h ≠ 0 := hσ_pos.ne'
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsqn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  let g : ℝ → ℝ := fun x => (h x - μ_h) / (σ_h * Real.sqrt n)
  have hg_meas : Measurable g :=
    ((hch.measurable.sub measurable_const).div_const _)
  have hμh_le : |μ_h| ≤ B := by
    calc |∫ y, h y ∂ν| ≤ ∫ y, |h y| ∂ν := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm h
      _ ≤ ∫ _y, B ∂ν := integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
          (integrable_const B) (ae_of_all _ hBh)
      _ = B := by simp [measureReal_def]
  have hg_bdd : ∀ x, |g x| ≤ (2 * B) / (σ_h * Real.sqrt n) := fun x => by
    dsimp only [g]
    rw [abs_div, abs_of_pos (mul_pos hσ_pos hsqn_pos)]
    exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (by linarith [hBh x, hμh_le]))
      (mul_pos hσ_pos hsqn_pos).le
  let ρ₁ := ν.map g
  let vn : ℝ≥0 := (n : ℝ≥0)⁻¹
  let ρ₂ := gaussianReal 0 vn
  have hg_int1 : Integrable g ν :=
    Integrable.of_bound hg_meas.aestronglyMeasurable ((2 * B) / (σ_h * Real.sqrt n))
      (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hg_bdd x)
  have hg_int2 : Integrable (fun x => (g x) ^ 2) ν :=
    Integrable.of_bound (hg_meas.pow_const 2).aestronglyMeasurable (((2 * B) / (σ_h * Real.sqrt n)) ^ 2)
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hg_bdd x) 2)
  have hg_int3 : Integrable (fun x => |g x| ^ 3) ν :=
    Integrable.of_bound ((continuous_abs.measurable.comp hg_meas).pow_const 3).aestronglyMeasurable (((2 * B) / (σ_h * Real.sqrt n)) ^ 3)
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hg_bdd x) 3)
  have h1_1 : Integrable (fun w : ℝ => w) ρ₁ :=
    (integrable_map_measure (by fun_prop) hg_meas.aemeasurable).mpr hg_int1
  have h1_2 : Integrable (fun w : ℝ => w ^ 2) ρ₁ :=
    (integrable_map_measure (by fun_prop) hg_meas.aemeasurable).mpr hg_int2
  have h1_3 : Integrable (fun w : ℝ => |w| ^ 3) ρ₁ :=
    (integrable_map_measure (by fun_prop) hg_meas.aemeasurable).mpr hg_int3
  have hh_int : Integrable h ν :=
    Integrable.of_bound hch.measurable.aestronglyMeasurable B
      (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hBh x)
  have hm1 : ∫ w, w ∂ρ₁ = 0 := by
    rw [integral_map hg_meas.aemeasurable (by fun_prop)]
    dsimp only [g]
    rw [integral_div, integral_sub hh_int (integrable_const μ_h)]
    simp [measureReal_def, μ_h]
  have hv1 : ∫ w, w ^ 2 ∂ρ₁ = (vn : ℝ) := by
    rw [integral_map hg_meas.aemeasurable (by fun_prop)]
    have hsq_eq : (fun x => (g x) ^ 2) = fun x => (h x - μ_h) ^ 2 / (σ_h ^ 2 * (n : ℝ)) := by
      ext x; dsimp only [g]; rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    rw [hsq_eq, integral_div]
    have hσ_sq : σ_h ^ 2 = ∫ x, (h x - μ_h) ^ 2 ∂ν :=
      Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
    rw [← hσ_sq]
    have hσ2_ne : σ_h ^ 2 ≠ 0 := pow_ne_zero 2 hσ_ne
    simp only [vn, NNReal.coe_inv, NNReal.coe_natCast]
    field_simp
  have h3_1 : ∫ w, |w| ^ 3 ∂ρ₁ ≤ ((2 * B) / σ_h) ^ 3 * (Real.sqrt n)⁻¹ ^ 3 := by
    rw [integral_map hg_meas.aemeasurable (by fun_prop)]
    calc ∫ x, |g x| ^ 3 ∂ν
        ≤ ∫ _x, ((2 * B) / (σ_h * Real.sqrt n)) ^ 3 ∂ν :=
          integral_mono_of_nonneg (ae_of_all _ fun _ => by positivity) (integrable_const _)
            (ae_of_all _ fun x => pow_le_pow_left₀ (abs_nonneg _) (hg_bdd x) 3)
      _ = ((2 * B) / σ_h) ^ 3 * (Real.sqrt n)⁻¹ ^ 3 := by
          simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
          rw [div_mul_eq_div_div, div_eq_mul_inv, mul_pow]
  have htel := lindeberg_telescope
    h1_1 hm1 h1_2 hv1 h1_3
    (integrable_id_gaussianReal vn) (integral_id_gaussianReal)
    (integrable_sq_gaussianReal vn) (integral_sq_gaussianReal vn)
    (integrable_abs_cube_gaussianReal vn) hφ n 0
  have hL_eq : (convOp ρ₁)^[n] φ 0 =
      ∫ x : Fin n → ℝ, φ ((∑ i : Fin n, h (x i) - n * μ_h) / (σ_h * Real.sqrt n))
        ∂(Measure.pi fun _ => ν) := by
    rw [convOp_iterate_eq_pi hg_meas hφ.cont_f hφ.bdd_f n 0]
    congr 1; ext x; congr 1
    simp only [zero_add, g, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hR_eq : (convOp ρ₂)^[n] φ 0 = ∫ z, φ z ∂(gaussianReal 0 1) := by
    rw [convOp_iterate_gaussianReal vn hφ.cont_f hφ.bdd_f n 0]
    have hnv : n • vn = 1 := by
      ext; simp only [nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_inv,
        NNReal.coe_one, vn]
      exact mul_inv_cancel₀ hn_pos.ne'
    rw [hnv]
    simp only [zero_add]
  rw [hL_eq, hR_eq] at htel
  have h3_2 := integral_abs_cube_gaussianReal_scaled n
  have hcomb : (n : ℝ) * (C3 / 6 * (∫ w, |w| ^ 3 ∂ρ₁ + ∫ w, |w| ^ 3 ∂ρ₂)) ≤
      C3 / 6 * K3 / Real.sqrt n := by
    have hsum3 : ∫ w, |w| ^ 3 ∂ρ₁ + ∫ w, |w| ^ 3 ∂ρ₂ ≤ K3 * (Real.sqrt n)⁻¹ ^ 3 := by
      dsimp only [ρ₂, vn] at h3_2 ⊢
      rw [h3_2]
      dsimp only [K3]
      linarith
    have hmul : (n : ℝ) * (Real.sqrt n)⁻¹ ^ 3 = (Real.sqrt n)⁻¹ := by
      have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
      have hne : Real.sqrt n ≠ 0 := hsqn_pos.ne'
      field_simp
      nlinarith
    calc (n : ℝ) * (C3 / 6 * (∫ w, |w| ^ 3 ∂ρ₁ + ∫ w, |w| ^ 3 ∂ρ₂))
        ≤ (n : ℝ) * (C3 / 6 * (K3 * (Real.sqrt n)⁻¹ ^ 3)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum3 (by linarith [hφ.nonneg_C3]))
            (Nat.cast_nonneg n)
      _ = C3 / 6 * K3 * ((n : ℝ) * (Real.sqrt n)⁻¹ ^ 3) := by ring
      _ = C3 / 6 * K3 / Real.sqrt n := by rw [hmul, ← div_eq_mul_inv]
  exact htel.trans hcomb

/-- **Master CLT / Lindeberg Lifting Theorem:**
For any 1D probability measure `ν` and any globally bounded `C^2` test function `h : ℝ → ℝ`
with bounded `h', h''`, positive variance `σ_h² > 0`, and positive Dirichlet energy `D_h² > 0`,
the `n`-fold product measures `prodMeasureEuclid ν n` satisfy
  `√(π / 2) * (σ_h / D_h) ≤ ⨆ n ≥ 1, invCheegerConst (prodMeasureEuclid ν n)`. -/
theorem lifting_invCheegerConst_ge {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {h h' h'' : ℝ → ℝ} {B L M : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hd1 : ∀ x, HasDerivAt h (h' x) x)
    (hd2 : ∀ x, HasDerivAt h' (h'' x) x)
    (hBh : ∀ x, |h x| ≤ B) (hL' : ∀ x, |h' x| ≤ L) (hM2 : ∀ x, |h'' x| ≤ M)
    (hσ_pos : 0 < Real.sqrt (∫ x, (h x - ∫ y, h y ∂ν) ^ 2 ∂ν))
    (hD_pos : 0 < Real.sqrt (∫ x, (h' x) ^ 2 ∂ν)) :
    let μ_h := ∫ y, h y ∂ν
    let σ_h := Real.sqrt (∫ x, (h x - μ_h) ^ 2 ∂ν)
    let D_h := Real.sqrt (∫ x, (h' x) ^ 2 ∂ν)
    ENNReal.ofReal (Real.sqrt (Real.pi / 2) * (σ_h / D_h)) ≤
      ⨆ (n : ℕ) (_ : 1 ≤ n), invCheegerConst (prodMeasureEuclid ν n) := by
  intro μ_h σ_h D_h
  have hch : Continuous h := continuous_iff_continuousAt.mpr fun x => (hd1 x).continuousAt
  have hch' : Continuous h' := continuous_iff_continuousAt.mpr fun x => (hd2 x).continuousAt
  -- Show that for every ε > 0, there exists n ≥ 1 with cheegerConst (prodMeasureEuclid ν n) ≤ ofReal (target_inv + ε)
  set C_target := Real.sqrt (2 / Real.pi) * (D_h / σ_h)
  have hCt_pos : 0 < C_target := by
    have : 0 < Real.sqrt (2 / Real.pi) := Real.sqrt_pos.mpr (div_pos (by norm_num) Real.pi_pos)
    exact mul_pos this (div_pos hD_pos hσ_pos)
  suffices hcheeg : ∀ ε : ℝ, 0 < ε →
      ∃ n : ℕ, 1 ≤ n ∧ cheegerConst (prodMeasureEuclid ν n) ≤ ENNReal.ofReal (C_target + ε) by
    have hinv_le : ∀ ε : ℝ, 0 < ε →
        ENNReal.ofReal (C_target + ε)⁻¹ ≤
          ⨆ (n : ℕ) (_ : 1 ≤ n), invCheegerConst (prodMeasureEuclid ν n) := fun ε hε => by
      obtain ⟨n, hn, hcn⟩ := hcheeg ε hε
      calc ENNReal.ofReal (C_target + ε)⁻¹
          = (ENNReal.ofReal (C_target + ε))⁻¹ := ENNReal.ofReal_inv_of_pos (by linarith)
        _ ≤ (cheegerConst (prodMeasureEuclid ν n))⁻¹ := ENNReal.inv_le_inv.mpr hcn
        _ = invCheegerConst (prodMeasureEuclid ν n) := rfl
        _ ≤ ⨆ (m : ℕ) (_ : 1 ≤ m), invCheegerConst (prodMeasureEuclid ν m) :=
          le_iSup₂_of_le n hn (le_refl _)
    have hlim : Tendsto (fun ε : ℝ => ENNReal.ofReal (C_target + ε)⁻¹) (𝓝[>] 0)
        (𝓝 (ENNReal.ofReal (Real.sqrt (Real.pi / 2) * (σ_h / D_h)))) := by
      have hC_inv : C_target⁻¹ = Real.sqrt (Real.pi / 2) * (σ_h / D_h) := by
        dsimp only [C_target]
        rw [mul_inv, inv_div, ← Real.sqrt_inv, inv_div]
      rw [← hC_inv]
      have hreal : Tendsto (fun ε : ℝ => (C_target + ε)⁻¹) (𝓝[>] 0) (𝓝 C_target⁻¹) := by
        have hc : ContinuousAt (fun ε : ℝ => (C_target + ε)⁻¹) 0 :=
          (continuousAt_const.add continuousAt_id).inv₀ (by
            simp only [Pi.add_apply, id_eq, add_zero]
            exact hCt_pos.ne')
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
    exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall hinv_le)
  -- Main quantitative construction for fixed ε > 0
  intro ε hε
  -- Choose small α ∈ (0, 1/4) and δ > 0 so that
  --   ((1 + 2α) / √(2π)) * D_h / (σ_h * (1/2 - (1 + α)*δ / √(2π))) < C_target + ε
  have h2pi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hratio_lim : Tendsto (fun u : ℝ =>
      (D_h / σ_h) * ((1 + 3 * u) / Real.sqrt (2 * Real.pi)) /
        (1 / 2 - (1 + 2 * u) * u / Real.sqrt (2 * Real.pi)))
      (𝓝[>] 0) (𝓝 C_target) := by
    have hlim_eq : (D_h / σ_h) * ((1 + 3 * 0) / Real.sqrt (2 * Real.pi)) /
        (1 / 2 - (1 + 2 * 0) * 0 / Real.sqrt (2 * Real.pi)) = C_target := by
      dsimp only [C_target]
      have hsq : 2 / Real.sqrt (2 * Real.pi) = Real.sqrt (2 / Real.pi) := by
        have hpi := Real.pi_pos
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
        have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        have hs2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        have hspine : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
        field_simp
        nlinarith [hs2]
      calc (D_h / σ_h) * ((1 + 3 * 0) / Real.sqrt (2 * Real.pi)) /
            (1 / 2 - (1 + 2 * 0) * 0 / Real.sqrt (2 * Real.pi))
          = (D_h / σ_h) * (2 / Real.sqrt (2 * Real.pi)) := by ring
        _ = Real.sqrt (2 / Real.pi) * (D_h / σ_h) := by rw [hsq, mul_comm]
    rw [← hlim_eq]
    have hden_ne : (1 / 2 - (1 + 2 * (0 : ℝ)) * 0 / Real.sqrt (2 * Real.pi)) ≠ 0 := by norm_num
    refine ContinuousAt.tendsto ?_ |>.mono_left nhdsWithin_le_nhds
    exact (ContinuousAt.div
      (continuousAt_const.mul ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).div_const _))
      (continuousAt_const.sub (((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).mul continuousAt_id).div_const _))
      hden_ne)
  -- Pick u > 0 small enough
  have hu_ex : ∃ u : ℝ, 0 < u ∧ u < 1 / 8 ∧
      (1 + 2 * u) * u / Real.sqrt (2 * Real.pi) < 1 / 4 ∧
      (D_h / σ_h) * ((1 + 3 * u) / Real.sqrt (2 * Real.pi)) /
        (1 / 2 - (1 + 2 * u) * u / Real.sqrt (2 * Real.pi)) < C_target + ε / 2 := by
    have h1 : ∀ᶠ u in 𝓝[>] (0 : ℝ), u < 1 / 8 :=
      (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 8)).filter_mono nhdsWithin_le_nhds
    have h2 : ∀ᶠ u in 𝓝[>] (0 : ℝ), (1 + 2 * u) * u / Real.sqrt (2 * Real.pi) < 1 / 4 := by
      have ht : Tendsto (fun u : ℝ => (1 + 2 * u) * u / Real.sqrt (2 * Real.pi)) (𝓝[>] 0) (𝓝 0) := by
        have hc : ContinuousAt (fun u : ℝ => (1 + 2 * u) * u / Real.sqrt (2 * Real.pi)) 0 :=
          ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).mul continuousAt_id).div_const _
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      exact ht.eventually (gt_mem_nhds (by norm_num))
    have h3 : ∀ᶠ u in 𝓝[>] (0 : ℝ),
        (D_h / σ_h) * ((1 + 3 * u) / Real.sqrt (2 * Real.pi)) /
          (1 / 2 - (1 + 2 * u) * u / Real.sqrt (2 * Real.pi)) < C_target + ε / 2 :=
      hratio_lim.eventually (gt_mem_nhds (by linarith))
    have h4 : ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < u := self_mem_nhdsWithin
    obtain ⟨u, hu4, hu1, hu2, hu3⟩ := (h4.and (h1.and (h2.and h3))).exists
    exact ⟨u, hu4, hu1, hu2, hu3⟩
  obtain ⟨u, hu_pos, hu_small, hmass_margin, hratio_lt⟩ := hu_ex
  -- Set δ = u, η = u^2 (so δ + 2η = u(1 + 2u), δ + η = u(1 + u), etc.)
  set δ := u
  set η := u * u
  have hδ_pos : 0 < δ := hu_pos
  have hη_pos : 0 < η := mul_pos hu_pos hu_pos
  -- Now pick explicit smooth test functions with HasCubicTaylor
  obtain ⟨b1', b1'', hb1⟩ := bumpUpper_hasCubicTaylor δ η
  obtain ⟨b2', b2'', hb2⟩ := bumpUpper_hasCubicTaylor (δ + η) η
  obtain ⟨sL', sL'', hsL⟩ := stepLeftLower_hasCubicTaylor δ η
  obtain ⟨sR', sR'', hsR⟩ := stepRightLower_hasCubicTaylor δ η
  set K3 := ((2 * B) / σ_h) ^ 3 + ∫ z, |z| ^ 3 ∂(gaussianReal 0 1)
  have hK3_nn : 0 ≤ K3 := by
    have : 0 ≤ ∫ z, |z| ^ 3 ∂(gaussianReal 0 1) := integral_nonneg fun _ => by positivity
    positivity
  set C_err := (|η⁻¹| ^ 3 * 60 + |η⁻¹| ^ 3 * 60) / 6 * K3
  have hCerr_nn : 0 ≤ C_err := by positivity
  -- Pick β > 0 tiny so adding β to numerator and subtracting β from denominator stays < C_target + ε
  set num0 := 2 * (δ + 2 * η) / Real.sqrt (2 * Real.pi)
  set den0 := 1 / 2 - (δ + η) / Real.sqrt (2 * Real.pi)
  have hden0_pos : 1 / 4 < den0 := by
    dsimp only [den0, δ, η]
    have : (u + u * u) / Real.sqrt (2 * Real.pi) ≤ (1 + 2 * u) * u / Real.sqrt (2 * Real.pi) :=
      div_le_div_of_nonneg_right (by nlinarith) h2pi_pos.le
    linarith
  have hnum0_ratio : (D_h / (2 * δ * σ_h)) * num0 / den0 < C_target + ε / 2 := by
    have h1 : (D_h / (2 * δ * σ_h)) * num0 =
        (D_h / σ_h) * ((1 + 2 * u) / Real.sqrt (2 * Real.pi)) := by
      have hu_ne : u ≠ 0 := hu_pos.ne'
      have hσ_ne : σ_h ≠ 0 := hσ_pos.ne'
      have hpi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := h2pi_pos.ne'
      dsimp only [num0, δ, η]; field_simp
    have h2 : (D_h / σ_h) * ((1 + 2 * u) / Real.sqrt (2 * Real.pi)) ≤
        (D_h / σ_h) * ((1 + 3 * u) / Real.sqrt (2 * Real.pi)) := by
      have : 0 ≤ D_h / σ_h := (div_pos hD_pos hσ_pos).le
      gcongr; linarith
    have h3 : 1 / 2 - (1 + 2 * u) * u / Real.sqrt (2 * Real.pi) ≤ den0 := by
      dsimp only [den0, δ, η]
      have : (u + u * u) / Real.sqrt (2 * Real.pi) ≤ (1 + 2 * u) * u / Real.sqrt (2 * Real.pi) :=
        div_le_div_of_nonneg_right (by nlinarith) h2pi_pos.le
      linarith
    have h3_pos : 0 < 1 / 2 - (1 + 2 * u) * u / Real.sqrt (2 * Real.pi) := by linarith
    rw [h1]
    calc (D_h / σ_h) * ((1 + 2 * u) / Real.sqrt (2 * Real.pi)) / den0
        ≤ (D_h / σ_h) * ((1 + 3 * u) / Real.sqrt (2 * Real.pi)) /
            (1 / 2 - (1 + 2 * u) * u / Real.sqrt (2 * Real.pi)) := by
          exact div_le_div₀ (by positivity) h2 h3_pos h3
      _ < C_target + ε / 2 := hratio_lt
  -- Choose β > 0 small enough
  have hβ_ex : ∃ β : ℝ, 0 < β ∧ β < den0 / 2 ∧
      (D_h / (2 * δ * σ_h)) * (num0 + β) / (den0 - β) < C_target + ε := by
    have hcont_β : Tendsto (fun β : ℝ => (D_h / (2 * δ * σ_h)) * (num0 + β) / (den0 - β))
        (𝓝[>] 0) (𝓝 ((D_h / (2 * δ * σ_h)) * (num0 + 0) / (den0 - 0))) := by
      refine ContinuousAt.tendsto ?_ |>.mono_left nhdsWithin_le_nhds
      exact ContinuousAt.div
        (continuousAt_const.mul (continuousAt_const.add continuousAt_id))
        (continuousAt_const.sub continuousAt_id) (by linarith)
    simp only [add_zero, sub_zero] at hcont_β
    have h1 : ∀ᶠ β in 𝓝[>] (0 : ℝ), 0 < β := self_mem_nhdsWithin
    have h2 : ∀ᶠ β in 𝓝[>] (0 : ℝ), β < den0 / 2 :=
      (eventually_lt_nhds (by linarith : (0 : ℝ) < den0 / 2)).filter_mono nhdsWithin_le_nhds
    have h3 : ∀ᶠ β in 𝓝[>] (0 : ℝ), (D_h / (2 * δ * σ_h)) * (num0 + β) / (den0 - β) < C_target + ε :=
      hcont_β.eventually (gt_mem_nhds (by linarith))
    obtain ⟨β, h1', h2', h3'⟩ := (h1.and (h2.and h3)).exists
    exact ⟨β, h1', h2', h3'⟩
  obtain ⟨β, hβ_pos, hβ_small, hβ_bound⟩ := hβ_ex
  -- Choose n ≥ 2 large enough that:
  --  (i)   C_err / √(n - 1) ≤ β  (hence also C_err / √n ≤ β)
  --  (ii)  2 * B / (σ_h * √n) ≤ η / 2
  --  (iii) √(n / (n - 1)) * (δ + η / 2) ≤ δ + η
  have hμh_le : |μ_h| ≤ B := by
    calc |∫ y, h y ∂ν| ≤ ∫ y, |h y| ∂ν := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm h
      _ ≤ ∫ _y, B ∂ν := integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
          (integrable_const B) (ae_of_all _ hBh)
      _ = B := by simp [measureReal_def]
  have hn_ex : ∃ n : ℕ, 2 ≤ n ∧
      C_err / Real.sqrt ((n - 1 : ℕ) : ℝ) ≤ β ∧
      2 * B / (σ_h * Real.sqrt n) ≤ η / 2 ∧
      Real.sqrt ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) * (δ + η / 2) ≤ δ + η := by
    have ht1 : Tendsto (fun n : ℕ => C_err / Real.sqrt ((n - 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
      have : Tendsto (fun n : ℕ => Real.sqrt ((n - 1 : ℕ) : ℝ)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat 1))
      exact tendsto_const_nhds.div_atTop this
    have ht2 : Tendsto (fun n : ℕ => 2 * B / (σ_h * Real.sqrt n)) atTop (𝓝 0) := by
      have : Tendsto (fun n : ℕ => σ_h * Real.sqrt n) atTop atTop :=
        Filter.Tendsto.const_mul_atTop hσ_pos (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      exact tendsto_const_nhds.div_atTop this
    have ht3 : Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) * (δ + η / 2))
        atTop (𝓝 (1 * (δ + η / 2))) := by
      have hdiv : Tendsto (fun n : ℕ => (n : ℝ) / ((n - 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
        have h1 : ∀ᶠ n : ℕ in atTop, (n : ℝ) / ((n - 1 : ℕ) : ℝ) = 1 + ((n - 1 : ℕ) : ℝ)⁻¹ := by
          filter_upwards [eventually_ge_atTop 2] with n hn
          have hnm : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
            simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ n)
          have hne : ((n - 1 : ℕ) : ℝ) ≠ 0 := by
            rw [hnm]
            have h2n : (2 : ℝ) ≤ n := by exact_mod_cast hn
            linarith
          rw [hnm] at hne ⊢
          field_simp; ring
        refine Tendsto.congr' (h1.mono fun _ h => h.symm) ?_
        have h0 : Tendsto (fun n : ℕ => ((n - 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat 1))
        simpa using tendsto_const_nhds.add h0
      have hsq := (Real.continuous_sqrt.continuousAt.tendsto.comp hdiv).mul_const (δ + η / 2)
      simpa using hsq
    have e0 : ∀ᶠ n : ℕ in atTop, 2 ≤ n := eventually_ge_atTop 2
    have e1 : ∀ᶠ n : ℕ in atTop, C_err / Real.sqrt ((n - 1 : ℕ) : ℝ) ≤ β :=
      (ht1.eventually (gt_mem_nhds hβ_pos)).mono fun _ h => h.le
    have e2 : ∀ᶠ n : ℕ in atTop, 2 * B / (σ_h * Real.sqrt n) ≤ η / 2 :=
      (ht2.eventually (gt_mem_nhds (by positivity))).mono fun _ h => h.le
    have e3 : ∀ᶠ n : ℕ in atTop, Real.sqrt ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) * (δ + η / 2) ≤ δ + η :=
      (ht3.eventually (gt_mem_nhds (by linarith))).mono fun _ h => h.le
    obtain ⟨n, hn0, hn1, hn2, hn3⟩ := (e0.and (e1.and (e2.and e3))).exists
    exact ⟨n, hn0, hn1, hn2, hn3⟩
  obtain ⟨n, hn2, hCerr_le, hshift_le, hratio_n_le⟩ := hn_ex
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsqn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hCerr_n_le : C_err / Real.sqrt n ≤ β := by
    calc C_err / Real.sqrt n
        ≤ C_err / Real.sqrt ((n - 1 : ℕ) : ℝ) := by
          refine div_le_div_of_nonneg_left hCerr_nn (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))) ?_
          exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le n 1)
      _ ≤ β := hCerr_le
  -- Now work on μ_n = prodMeasureEuclid ν n
  set μ_n := prodMeasureEuclid ν n
  have : IsProbabilityMeasure μ_n := isProbabilityMeasure_prodMeasureEuclid ν n
  set a_n := (n : ℝ) * μ_h - δ * σ_h * Real.sqrt n
  set b_n := (n : ℝ) * μ_h + δ * σ_h * Real.sqrt n
  have hab : a_n < b_n := by
    have : 0 < δ * σ_h * Real.sqrt n := by positivity
    dsimp only [a_n, b_n]; linarith
  have hba_eq : b_n - a_n = 2 * δ * σ_h * Real.sqrt n := by dsimp only [a_n, b_n]; ring
  -- Apply Step 1 averaging to get t_n ∈ [a_n, b_n]
  obtain ⟨t_n, ht_mem, ht_mb⟩ :=
    exists_level_minkowskiBoundary_le μ_n hL hM hd1 hd2 hL' hM2 hab
  -- Bridge integrals on μ_n to Measure.pi
  let π_n := Measure.pi (fun _ : Fin n => ν)
  let toE := MeasurableEquiv.toLp 2 (Fin n → ℝ)
  have hmp_map : μ_n = π_n.map toE := rfl
  -- Standardized sum Z_n(x) = (∑ i, h(x i) - n μ_h) / (σ_h √n)
  let Z_n : (Fin n → ℝ) → ℝ := fun x => (∑ i : Fin n, h (x i) - n * μ_h) / (σ_h * Real.sqrt n)
  have hZ_meas : Measurable Z_n :=
    (((Finset.measurable_sum _ fun i _ => hch.measurable.comp (measurable_pi_apply i)).sub measurable_const).div_const _)
  have hI_iff : ∀ x : Fin n → ℝ,
      (∑ i : Fin n, h (x i) ∈ Set.Icc a_n b_n) ↔ (Z_n x ∈ Set.Icc (-δ) δ) := fun x => by
    simp only [Set.mem_Icc, Z_n, a_n, b_n]
    have hp : 0 < σ_h * Real.sqrt n := mul_pos hσ_pos hsqn_pos
    rw [le_div_iff₀ hp, div_le_iff₀ hp]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  -- Bound 1: μ_n (G_n ∈ I_n) ≤ num0 + β
  have hprob_In : (π_n {x | ∑ i, h (x i) ∈ Set.Icc a_n b_n}).toReal ≤ num0 + β := by
    have h1 : (π_n {x | ∑ i, h (x i) ∈ Set.Icc a_n b_n}).toReal =
        ∫ x, (Set.Icc (-δ) δ).indicator (fun _ => (1 : ℝ)) (Z_n x) ∂π_n := by
      have hset : {x : Fin n → ℝ | ∑ i, h (x i) ∈ Set.Icc a_n b_n} = Z_n ⁻¹' Set.Icc (-δ) δ := by
        ext x; exact hI_iff x
      rw [hset, integral_comp_indicator_one_eq_toReal hZ_meas measurableSet_Icc]
    have h2 : ∫ x, (Set.Icc (-δ) δ).indicator (fun _ => (1 : ℝ)) (Z_n x) ∂π_n ≤
        ∫ x, bumpUpper δ η (Z_n x) ∂π_n := by
      refine integral_mono ?_ ?_ (fun x => indicator_le_bumpUpper hδ_pos.le hη_pos (Z_n x))
      · exact ((integrable_const (1 : ℝ)).indicator (measurableSet_Icc.preimage hZ_meas))
      · exact Integrable.of_bound (hb1.cont_f.measurable.comp hZ_meas).aestronglyMeasurable 1
          (ae_of_all _ fun x => by
            rw [Real.norm_eq_abs, abs_of_nonneg (bumpUpper_nonneg hδ_pos.le hη_pos _)]
            exact bumpUpper_le_one δ η _)
    have h3 := lindeberg_standardized_bound hch hBh hσ_pos hb1 n hn1
    have h4 : ∫ z, bumpUpper δ η z ∂(gaussianReal 0 1) ≤ num0 := by
      have hle_ind : ∫ z, bumpUpper δ η z ∂(gaussianReal 0 1) ≤
          ∫ z, (Set.Icc (-(δ + η)) (δ + η)).indicator (fun _ => (1 : ℝ)) z ∂(gaussianReal 0 1) := by
        refine integral_mono ?_ ((integrable_const (1 : ℝ)).indicator measurableSet_Icc)
          (fun z => bumpUpper_le_indicator hδ_pos.le hη_pos z)
        exact Integrable.of_bound hb1.cont_f.measurable.aestronglyMeasurable 1
          (ae_of_all _ fun z => by
            rw [Real.norm_eq_abs, abs_of_nonneg (bumpUpper_nonneg hδ_pos.le hη_pos _)]
            exact bumpUpper_le_one δ η _)
      rw [integral_indicator_one_eq_toReal measurableSet_Icc] at hle_ind
      have hcc := gaussianReal_std_Icc_le (-(δ + η)) (δ + η) (by linarith)
      have hsub_le : ((δ + η) - -(δ + η)) / Real.sqrt (2 * Real.pi) ≤ num0 := by
        dsimp only [num0]; refine div_le_div_of_nonneg_right ?_ h2pi_pos.le; linarith
      exact hle_ind.trans (hcc.trans hsub_le)
    rw [h1]
    have h3_u := (abs_le.mp h3).2
    have h3_le : (|η⁻¹| ^ 3 * 60 + |η⁻¹| ^ 3 * 60) / 6 * K3 / Real.sqrt n ≤ β := hCerr_n_le
    linarith
  -- Bound 2: (1/n) * ∫ 1_{G_n ∈ I_n} * (gradNorm)^2 ∂μ_n ≤ D_h² * (num0 + β)
  have hgrad_sq_bound :
      ∫ x, (Set.Icc a_n b_n).indicator (fun _ => (1 : ℝ)) (sumTest h x) * (gradNorm h' x) ^ 2 ∂μ_n ≤
        (n : ℝ) * (D_h ^ 2 * (num0 + β)) := by
    have hsq_eq : ∀ x : EuclideanSpace ℝ (Fin n),
        (Set.Icc a_n b_n).indicator (fun _ => (1 : ℝ)) (sumTest h x) * (gradNorm h' x) ^ 2 =
        ∑ i : Fin n, (Set.Icc a_n b_n).indicator (fun _ => (1 : ℝ)) (sumTest h x) * (h' (x i)) ^ 2 := fun x => by
      rw [← Finset.mul_sum]
      congr 1
      exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    simp_rw [hsq_eq]
    have hint_i : ∀ i : Fin n,
        Integrable (fun x : EuclideanSpace ℝ (Fin n) =>
          (Set.Icc a_n b_n).indicator (fun _ => (1 : ℝ)) (sumTest h x) * (h' (x i)) ^ 2) μ_n := fun i => by
      refine Integrable.of_bound ?_ (L ^ 2) ?_
      · exact (((measurable_const.indicator measurableSet_Icc).comp (measurable_sumTest hch)).mul
          ((hch'.measurable.comp (PiLp.continuous_apply 2 _ i).measurable).pow_const 2)).aestronglyMeasurable
      · filter_upwards with x
        rw [Real.norm_eq_abs, abs_mul]
        have h1 : |(Set.Icc a_n b_n).indicator (fun _ => (1 : ℝ)) (sumTest h x)| ≤ 1 := by
          by_cases hx : sumTest h x ∈ Set.Icc a_n b_n <;> simp [hx]
        have h2 : |(h' (x i)) ^ 2| ≤ L ^ 2 := by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hL' _) 2
        calc _ ≤ 1 * L ^ 2 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
          _ = L ^ 2 := one_mul _
    rw [integral_finsetSum _ fun i _ => hint_i i]
    -- Bound each coordinate term i by D_h² * (num0 + β)
    have hcoord_bound : ∀ i : Fin n,
        ∫ x, (Set.Icc a_n b_n).indicator (fun _ => (1 : ℝ)) (sumTest h x) * (h' (x i)) ^ 2 ∂μ_n ≤
          D_h ^ 2 * (num0 + β) := fun i => by
      -- Pull back from EuclideanSpace to Fin n → ℝ
      rw [hmp_map, integral_map toE.measurable.aemeasurable (hint_i i).aestronglyMeasurable]
      -- Split coordinate i from the remaining m = n - 1 coordinates
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hm1 : 1 ≤ m := by omega
      have hmp_split := (MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => ν) i).symm
      rw [← hmp_split.integral_comp']
      -- On (y, z) ∈ ℝ × (Fin m → ℝ), sum_all = h y + ∑ j, h (z j)
      let Z_m : (Fin m → ℝ) → ℝ := fun z => (∑ j : Fin m, h (z j) - m * μ_h) / (σ_h * Real.sqrt m)
      have hZm_meas : Measurable Z_m :=
        (((Finset.measurable_sum _ fun j _ => hch.measurable.comp (measurable_pi_apply j)).sub measurable_const).div_const _)
      -- Uniform inclusion: if h y + ∑ j, h (z j) ∈ [a_{m+1}, b_{m+1}] then Z_m z ∈ [-(δ+η), δ+η]
      have hunif : ∀ (y : ℝ) (z : Fin m → ℝ),
          (Set.Icc a_n b_n).indicator (fun _ => (1 : ℝ)) (h y + ∑ j : Fin m, h (z j)) ≤
            (Set.Icc (-(δ + η)) (δ + η)).indicator (fun _ => (1 : ℝ)) (Z_m z) := fun y z => by
        by_cases hmem : h y + ∑ j : Fin m, h (z j) ∈ Set.Icc a_n b_n
        · rw [Set.indicator_of_mem hmem]
          have hz_mem : Z_m z ∈ Set.Icc (-(δ + η)) (δ + η) := by
            have hdiff_abs : |∑ j : Fin m, h (z j) - m * μ_h| ≤
                δ * σ_h * Real.sqrt (m + 1 : ℕ) + 2 * B := by
              have hhy : |h y - μ_h| ≤ 2 * B := (abs_sub _ _).trans (by linarith [hBh y, hμh_le])
              have htot : |h y + ∑ j : Fin m, h (z j) - ((m + 1 : ℕ) : ℝ) * μ_h| ≤
                  δ * σ_h * Real.sqrt (m + 1 : ℕ) := by
                rw [abs_le]; constructor <;> linarith [hmem.1, hmem.2]
              have hsplit_eq : ∑ j : Fin m, h (z j) - m * μ_h =
                  (h y + ∑ j : Fin m, h (z j) - ((m + 1 : ℕ) : ℝ) * μ_h) - (h y - μ_h) := by
                push_cast; ring
              rw [hsplit_eq]
              exact (abs_sub _ _).trans (add_le_add htot hhy)
            have hsq_m_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
            have hdiv : |Z_m z| ≤ Real.sqrt (((m + 1 : ℕ) : ℝ) / (m : ℝ)) * (δ + η / 2) := by
              dsimp only [Z_m]
              rw [abs_div, abs_of_pos (mul_pos hσ_pos hsq_m_pos)]
              have hstep1 : |∑ j : Fin m, h (z j) - m * μ_h| / (σ_h * Real.sqrt m) ≤
                  (δ * σ_h * Real.sqrt (m + 1 : ℕ) + 2 * B) / (σ_h * Real.sqrt m) :=
                div_le_div_of_nonneg_right hdiff_abs (mul_pos hσ_pos hsq_m_pos).le
              have h2B : 2 * B ≤ (η / 2) * (σ_h * Real.sqrt (m + 1 : ℕ)) := by
                rwa [div_le_iff₀ (mul_pos hσ_pos hsqn_pos)] at hshift_le
              have hstep2 : (δ * σ_h * Real.sqrt (m + 1 : ℕ) + 2 * B) / (σ_h * Real.sqrt m) ≤
                  ((δ + η / 2) * (σ_h * Real.sqrt (m + 1 : ℕ))) / (σ_h * Real.sqrt m) :=
                div_le_div_of_nonneg_right (by linarith) (mul_pos hσ_pos hsq_m_pos).le
              have hstep3 : ((δ + η / 2) * (σ_h * Real.sqrt (m + 1 : ℕ))) / (σ_h * Real.sqrt m) =
                  Real.sqrt (((m + 1 : ℕ) : ℝ) / (m : ℝ)) * (δ + η / 2) := by
                rw [Real.sqrt_div (Nat.cast_nonneg _)]
                have hne1 : σ_h ≠ 0 := hσ_pos.ne'
                have hne2 : Real.sqrt m ≠ 0 := hsq_m_pos.ne'
                field_simp
              exact hstep1.trans (hstep2.trans_eq hstep3)
            have hnm_eq : ((m + 1 - 1 : ℕ) : ℝ) = (m : ℝ) := by simp
            rw [hnm_eq] at hratio_n_le
            exact abs_le.mp (hdiv.trans hratio_n_le)
          rw [Set.indicator_of_mem hz_mem]
        · rw [Set.indicator_of_notMem hmem]
          exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
      -- Simplify composition with piFinSuccAbove and bound by product of integrals
      have hsimp : ∀ p : ℝ × (Fin m → ℝ),
          (Set.Icc a_n b_n).indicator (fun _ => (1 : ℝ))
            (sumTest h (toE ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm p))) *
            (h' ((toE ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm p)) i)) ^ 2 =
          (Set.Icc a_n b_n).indicator (fun _ => (1 : ℝ)) (h p.1 + ∑ j : Fin m, h (p.2 j)) *
            (h' p.1) ^ 2 := fun ⟨y, z⟩ => by
        simp only [sumTest, toE, MeasurableEquiv.coe_toLp, WithLp.ofLp_toLp,
          MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk]
        have hsum_ins : ∑ k : Fin (m + 1), h (Fin.insertNth (α := fun _ => ℝ) i y z k) =
            h y + ∑ j : Fin m, h (z j) := by
          rw [Fin.sum_univ_succAbove _ i]
          simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
        rw [hsum_ins, Fin.insertNth_apply_same]
      simp_rw [hsimp]
      have hdom : ∀ p : ℝ × (Fin m → ℝ),
          (Set.Icc a_n b_n).indicator (fun _ => (1 : ℝ)) (h p.1 + ∑ j : Fin m, h (p.2 j)) * (h' p.1) ^ 2 ≤
          (h' p.1) ^ 2 * bumpUpper (δ + η) η (Z_m p.2) := fun ⟨y, z⟩ => by
        calc _ ≤ (Set.Icc (-(δ + η)) (δ + η)).indicator (fun _ => (1 : ℝ)) (Z_m z) * (h' y) ^ 2 :=
              mul_le_mul_of_nonneg_right (hunif y z) (sq_nonneg _)
          _ ≤ bumpUpper (δ + η) η (Z_m z) * (h' y) ^ 2 :=
              mul_le_mul_of_nonneg_right (indicator_le_bumpUpper (by linarith) hη_pos (Z_m z)) (sq_nonneg _)
          _ = (h' y) ^ 2 * bumpUpper (δ + η) η (Z_m z) := mul_comm _ _
      have hint_lhs : Integrable (fun p : ℝ × (Fin m → ℝ) =>
          (Set.Icc a_n b_n).indicator (fun _ => (1 : ℝ)) (h p.1 + ∑ j : Fin m, h (p.2 j)) * (h' p.1) ^ 2)
          (ν.prod (Measure.pi fun _ : Fin m => ν)) := by
        refine Integrable.of_bound ?_ (L ^ 2) ?_
        · refine (((measurable_const.indicator measurableSet_Icc).comp
            ((hch.measurable.comp measurable_fst).add
              (Finset.measurable_sum _ fun j _ => hch.measurable.comp ((measurable_pi_apply j).comp measurable_snd)))).mul
            ((hch'.measurable.comp measurable_fst).pow_const 2)).aestronglyMeasurable
        · filter_upwards with ⟨y, z⟩
          rw [Real.norm_eq_abs, abs_mul]
          have h1 : |(Set.Icc a_n b_n).indicator (fun _ => (1 : ℝ)) (h y + ∑ j, h (z j))| ≤ 1 := by
            by_cases hm : h y + ∑ j, h (z j) ∈ Set.Icc a_n b_n <;> simp [hm]
          have h2 : |(h' y) ^ 2| ≤ L ^ 2 := by
            rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hL' y) 2
          calc _ ≤ 1 * L ^ 2 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
            _ = L ^ 2 := one_mul _
      have hint_rhs : Integrable (fun p : ℝ × (Fin m → ℝ) =>
          (h' p.1) ^ 2 * bumpUpper (δ + η) η (Z_m p.2))
          (ν.prod (Measure.pi fun _ : Fin m => ν)) := by
        exact Integrable.mul_prod
          (f := fun y : ℝ => (h' y) ^ 2) (g := fun z : Fin m → ℝ => bumpUpper (δ + η) η (Z_m z))
          (Integrable.of_bound (hch'.measurable.pow_const 2).aestronglyMeasurable (L ^ 2)
            (ae_of_all _ fun y => by rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hL' y) 2))
          (Integrable.of_bound (hb2.cont_f.measurable.comp hZm_meas).aestronglyMeasurable 1
            (ae_of_all _ fun z => by
              rw [Real.norm_eq_abs, abs_of_nonneg (bumpUpper_nonneg (by linarith) hη_pos _)]
              exact bumpUpper_le_one (δ + η) η _))
      have hprod_eq : ∫ p : ℝ × (Fin m → ℝ), (h' p.1) ^ 2 * bumpUpper (δ + η) η (Z_m p.2)
          ∂(ν.prod (Measure.pi fun _ : Fin m => ν)) =
          (∫ y, (h' y) ^ 2 ∂ν) * ∫ z : Fin m → ℝ, bumpUpper (δ + η) η (Z_m z) ∂(Measure.pi fun _ => ν) :=
        integral_prod_mul (fun y => (h' y) ^ 2) (fun z => bumpUpper (δ + η) η (Z_m z))
      have hD_sq : ∫ y, (h' y) ^ 2 ∂ν = D_h ^ 2 :=
        (Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)).symm
      have hlind_m := lindeberg_standardized_bound hch hBh hσ_pos hb2 m hm1
      have hgauss_m : ∫ z, bumpUpper (δ + η) η z ∂(gaussianReal 0 1) ≤ num0 := by
        have hle_ind : ∫ z, bumpUpper (δ + η) η z ∂(gaussianReal 0 1) ≤
            ∫ z, (Set.Icc (-(δ + 2 * η)) (δ + 2 * η)).indicator (fun _ => (1 : ℝ)) z ∂(gaussianReal 0 1) := by
          refine integral_mono ?_ ((integrable_const (1 : ℝ)).indicator measurableSet_Icc) (fun z => ?_)
          · exact Integrable.of_bound hb2.cont_f.measurable.aestronglyMeasurable 1
              (ae_of_all _ fun z => by
                rw [Real.norm_eq_abs, abs_of_nonneg (bumpUpper_nonneg (by linarith) hη_pos _)]
                exact bumpUpper_le_one (δ + η) η _)
          · have hEq : Set.Icc (-(δ + 2 * η)) (δ + 2 * η) = Set.Icc (-((δ + η) + η)) ((δ + η) + η) := by
              congr 1 <;> ring
            rw [hEq]
            exact bumpUpper_le_indicator (by linarith) hη_pos z
        rw [integral_indicator_one_eq_toReal measurableSet_Icc] at hle_ind
        have hcc := gaussianReal_std_Icc_le (-(δ + 2 * η)) (δ + 2 * η) (by linarith)
        have heq_n : ((δ + 2 * η) - -(δ + 2 * η)) / Real.sqrt (2 * Real.pi) = num0 := by
          dsimp only [num0]; ring
        rw [heq_n] at hcc
        exact hle_ind.trans hcc
      have hCerr_m : (|η⁻¹| ^ 3 * 60 + |η⁻¹| ^ 3 * 60) / 6 * K3 / Real.sqrt m ≤ β := by
        simpa only [C_err, Nat.add_sub_cancel] using hCerr_le
      have hzm_le : ∫ z : Fin m → ℝ, bumpUpper (δ + η) η (Z_m z) ∂(Measure.pi fun _ => ν) ≤ num0 + β := by
        linarith [(abs_le.mp hlind_m).2, hgauss_m, hCerr_m]
      calc ∫ p : ℝ × (Fin m → ℝ),
            (Set.Icc a_n b_n).indicator (fun _ => (1 : ℝ)) (h p.1 + ∑ j : Fin m, h (p.2 j)) * (h' p.1) ^ 2
            ∂(ν.prod (Measure.pi fun _ : Fin m => ν))
          ≤ ∫ p : ℝ × (Fin m → ℝ), (h' p.1) ^ 2 * bumpUpper (δ + η) η (Z_m p.2)
              ∂(ν.prod (Measure.pi fun _ : Fin m => ν)) := integral_mono hint_lhs hint_rhs hdom
        _ = D_h ^ 2 * ∫ z : Fin m → ℝ, bumpUpper (δ + η) η (Z_m z) ∂(Measure.pi fun _ => ν) := by
            rw [hprod_eq, hD_sq]
        _ ≤ D_h ^ 2 * (num0 + β) := mul_le_mul_of_nonneg_left hzm_le (sq_nonneg _)
    calc ∑ i : Fin n, ∫ x, (Set.Icc a_n b_n).indicator (fun _ => (1 : ℝ)) (sumTest h x) * (h' (x i)) ^ 2 ∂μ_n
        ≤ ∑ _i : Fin n, (D_h ^ 2 * (num0 + β)) := Finset.sum_le_sum fun i _ => hcoord_bound i
      _ = (n : ℝ) * (D_h ^ 2 * (num0 + β)) := by simp
  -- Combine Bound 1 & Bound 2 with Cauchy–Schwarz!
  have hmb_real :
      (b_n - a_n)⁻¹ * ∫ x, (Set.Icc a_n b_n).indicator (fun _ => (1 : ℝ)) (sumTest h x) * gradNorm h' x ∂μ_n ≤
        (D_h / (2 * δ * σ_h)) * (num0 + β) := by
    let u_fn : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun x => (Set.Icc a_n b_n).indicator (fun _ => (1 : ℝ)) (sumTest h x)
    let v_fn : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun x => (Set.Icc a_n b_n).indicator (fun _ => (1 : ℝ)) (sumTest h x) * gradNorm h' x
    have hu_sq : ∀ x, (u_fn x) ^ 2 = u_fn x := fun x => by
      dsimp only [u_fn]; by_cases hx : sumTest h x ∈ Set.Icc a_n b_n <;> simp [hx]
    have hv_sq : ∀ x, (v_fn x) ^ 2 = u_fn x * (gradNorm h' x) ^ 2 := fun x => by
      dsimp only [u_fn, v_fn]; rw [mul_pow, hu_sq x]
    have huv_eq : ∀ x, u_fn x * v_fn x = v_fn x := fun x => by
      dsimp only [u_fn, v_fn]; rw [← mul_assoc, ← sq, hu_sq x]
    have hu_nn : ∀ x, 0 ≤ u_fn x := fun x => by
      dsimp only [u_fn]; by_cases hx : sumTest h x ∈ Set.Icc a_n b_n <;> simp [hx]
    have hv_nn : ∀ x, 0 ≤ v_fn x := fun x => mul_nonneg (hu_nn x) (Real.sqrt_nonneg _)
    have hint_u : Integrable u_fn μ_n :=
      (integrable_const (1 : ℝ)).indicator (measurableSet_Icc.preimage (measurable_sumTest hch))
    have hint_v : Integrable v_fn μ_n := by
      refine Integrable.of_bound ?_ (L * Real.sqrt n) ?_
      · exact (((measurable_const.indicator measurableSet_Icc).comp (measurable_sumTest hch)).mul
          (measurable_gradNorm hch')).aestronglyMeasurable
      · filter_upwards with x
        rw [Real.norm_eq_abs, abs_of_nonneg (hv_nn x)]
        have h1 : u_fn x ≤ 1 := by dsimp only [u_fn]; by_cases hx : sumTest h x ∈ Set.Icc a_n b_n <;> simp [hx]
        calc u_fn x * gradNorm h' x ≤ 1 * (L * Real.sqrt n) :=
              mul_le_mul h1 (gradNorm_le hL hL' x) (Real.sqrt_nonneg _) zero_le_one
          _ = L * Real.sqrt n := one_mul _
    have hint_v2 : Integrable (fun x => (v_fn x) ^ 2) μ_n := by
      refine Integrable.of_bound ?_ ((L * Real.sqrt n) ^ 2) ?_
      · exact ((((measurable_const.indicator measurableSet_Icc).comp (measurable_sumTest hch)).mul
          (measurable_gradNorm hch')).pow_const 2).aestronglyMeasurable
      · filter_upwards with x
        rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg (hv_nn x)]
        have h1 : u_fn x ≤ 1 := by dsimp only [u_fn]; by_cases hx : sumTest h x ∈ Set.Icc a_n b_n <;> simp [hx]
        exact pow_le_pow_left₀ (hv_nn x) (by
          calc u_fn x * gradNorm h' x ≤ 1 * (L * Real.sqrt n) :=
                mul_le_mul h1 (gradNorm_le hL hL' x) (Real.sqrt_nonneg _) zero_le_one
            _ = L * Real.sqrt n := one_mul _) 2
    have hcs := real_cauchy_schwarz_integral (u := u_fn) (v := v_fn)
      (by simpa only [hu_sq] using hint_u) hint_v2 (by simpa only [huv_eq] using hint_v)
    simp_rw [huv_eq, hu_sq, hv_sq] at hcs
    have hu_int_eq : ∫ x, u_fn x ∂μ_n = (π_n {x | ∑ i, h (x i) ∈ Set.Icc a_n b_n}).toReal := by
      rw [hmp_map, integral_map toE.measurable.aemeasurable hint_u.aestronglyMeasurable]
      have hsum_meas : Measurable (fun x : Fin n → ℝ => ∑ i : Fin n, h (x i)) :=
        Finset.measurable_sum _ fun i _ => hch.measurable.comp (measurable_pi_apply i)
      have hEq : (fun x : Fin n → ℝ => u_fn (toE x)) =
          fun x : Fin n → ℝ => (Set.Icc a_n b_n).indicator (fun _ => (1 : ℝ)) (∑ i : Fin n, h (x i)) := by
        ext x; rfl
      rw [hEq, integral_comp_indicator_one_eq_toReal hsum_meas measurableSet_Icc]
      rfl
    rw [hu_int_eq] at hcs
    have hnum_nn : 0 ≤ num0 + β := by
      have : 0 ≤ num0 := by dsimp only [num0]; positivity
      linarith
    have hsqrt_prod :
        Real.sqrt ((π_n {x | ∑ i, h (x i) ∈ Set.Icc a_n b_n}).toReal) *
          Real.sqrt (∫ x, u_fn x * (gradNorm h' x) ^ 2 ∂μ_n) ≤
        Real.sqrt (num0 + β) * Real.sqrt ((n : ℝ) * (D_h ^ 2 * (num0 + β))) :=
      mul_le_mul (Real.sqrt_le_sqrt hprob_In) (Real.sqrt_le_sqrt hgrad_sq_bound)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hsimp_rhs :
        Real.sqrt (num0 + β) * Real.sqrt ((n : ℝ) * (D_h ^ 2 * (num0 + β))) =
        Real.sqrt n * D_h * (num0 + β) := by
      rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_mul (sq_nonneg D_h),
        Real.sqrt_sq hD_pos.le]
      have h1 : Real.sqrt (num0 + β) * (Real.sqrt n * (D_h * Real.sqrt (num0 + β))) =
          Real.sqrt n * D_h * (Real.sqrt (num0 + β) * Real.sqrt (num0 + β)) := by ring
      rw [h1, Real.mul_self_sqrt hnum_nn]
    have hmul_inv : (b_n - a_n)⁻¹ * (Real.sqrt n * D_h * (num0 + β)) =
        (D_h / (2 * δ * σ_h)) * (num0 + β) := by
      rw [hba_eq]
      have hne1 : Real.sqrt n ≠ 0 := hsqn_pos.ne'
      have hne2 : δ ≠ 0 := hδ_pos.ne'
      have hne3 : σ_h ≠ 0 := hσ_pos.ne'
      field_simp
    calc (b_n - a_n)⁻¹ * ∫ x, v_fn x ∂μ_n
        ≤ (b_n - a_n)⁻¹ * (Real.sqrt n * D_h * (num0 + β)) :=
          mul_le_mul_of_nonneg_left (hcs.trans (hsqrt_prod.trans_eq hsimp_rhs))
            (inv_nonneg.mpr (sub_pos.mpr hab).le)
      _ = (D_h / (2 * δ * σ_h)) * (num0 + β) := hmul_inv
  have hmb_tn : minkowskiBoundary μ_n (sublevel h t_n) ≤
      ENNReal.ofReal ((D_h / (2 * δ * σ_h)) * (num0 + β)) :=
    ht_mb.trans (ENNReal.ofReal_le_ofReal hmb_real)
  -- Bound 3 (Mass lower bounds): μ_n (A_{t_n}) ≥ den0 - β and 1 - μ_n (A_{t_n}) ≥ den0 - β
  have hmass_L : ENNReal.ofReal (den0 - β) ≤ μ_n (sublevel h t_n) := by
    have hsub : sublevel (n := n) h a_n ⊆ sublevel (n := n) h t_n := fun x hx => le_trans hx ht_mem.1
    have h1 : μ_n (sublevel h a_n) = π_n {x | Z_n x ≤ -δ} := by
      rw [hmp_map, Measure.map_apply toE.measurable (measurableSet_sublevel hch a_n)]
      congr 1; ext x
      simp only [mem_preimage, sublevel, sumTest, toE, MeasurableEquiv.coe_toLp,
        Set.mem_ofPred_eq, Z_n, a_n]
      rw [div_le_iff₀ (mul_pos hσ_pos hsqn_pos)]
      constructor <;> intro h1 <;> linarith
    have h2 : (π_n {x | Z_n x ≤ -δ}).toReal =
        ∫ x, (Set.Iic (-δ)).indicator (fun _ => (1 : ℝ)) (Z_n x) ∂π_n := by
      rw [integral_comp_indicator_one_eq_toReal hZ_meas measurableSet_Iic]; rfl
    have h3 : ∫ x, stepLeftLower δ η (Z_n x) ∂π_n ≤
        ∫ x, (Set.Iic (-δ)).indicator (fun _ => (1 : ℝ)) (Z_n x) ∂π_n := by
      refine integral_mono ?_ ((integrable_const (1 : ℝ)).indicator (measurableSet_Iic.preimage hZ_meas))
        (fun x => stepLeftLower_le_indicator hη_pos (Z_n x))
      exact Integrable.of_bound (hsL.cont_f.measurable.comp hZ_meas).aestronglyMeasurable 1
        (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (by unfold stepLeftLower; linarith [quinticStep_le_one (η⁻¹ * Z_n x + (δ + η) * η⁻¹)])]
          unfold stepLeftLower; linarith [quinticStep_nonneg (η⁻¹ * Z_n x + (δ + η) * η⁻¹)])
    have h4 := lindeberg_standardized_bound hch hBh hσ_pos hsL n hn1
    have h5 : den0 ≤ ∫ z, stepLeftLower δ η z ∂(gaussianReal 0 1) := by
      have hle_ind : ∫ z, (Set.Iic (-(δ + η))).indicator (fun _ => (1 : ℝ)) z ∂(gaussianReal 0 1) ≤
          ∫ z, stepLeftLower δ η z ∂(gaussianReal 0 1) := by
        refine integral_mono ((integrable_const (1 : ℝ)).indicator measurableSet_Iic) ?_
          (fun z => indicator_le_stepLeftLower hη_pos z)
        exact Integrable.of_bound hsL.cont_f.measurable.aestronglyMeasurable 1
          (ae_of_all _ fun z => by
            rw [Real.norm_eq_abs, abs_of_nonneg (by unfold stepLeftLower; linarith [quinticStep_le_one (η⁻¹ * z + (δ + η) * η⁻¹)])]
            unfold stepLeftLower; linarith [quinticStep_nonneg (η⁻¹ * z + (δ + η) * η⁻¹)])
      rw [integral_indicator_one_eq_toReal measurableSet_Iic] at hle_ind
      exact (gaussianReal_std_Iic_neg_ge (δ + η) (by linarith)).trans hle_ind
    have hC_sL : (|η⁻¹| ^ 3 * 60) / 6 * K3 / Real.sqrt n ≤ β := by
      have : |η⁻¹| ^ 3 * 60 ≤ |η⁻¹| ^ 3 * 60 + |η⁻¹| ^ 3 * 60 := le_add_of_nonneg_right (by positivity)
      calc (|η⁻¹| ^ 3 * 60) / 6 * K3 / Real.sqrt n
          ≤ C_err / Real.sqrt n := by
            dsimp only [C_err]; gcongr
        _ ≤ β := hCerr_n_le
    have hreal_ge : den0 - β ≤ (π_n {x | Z_n x ≤ -δ}).toReal := by
      linarith [(abs_le.mp h4).1, h3, h2, h5, hC_sL]
    calc ENNReal.ofReal (den0 - β)
        ≤ ENNReal.ofReal (π_n {x | Z_n x ≤ -δ}).toReal := ENNReal.ofReal_le_ofReal hreal_ge
      _ = π_n {x | Z_n x ≤ -δ} := ENNReal.ofReal_toReal (measure_ne_top _ _)
      _ = μ_n (sublevel h a_n) := h1.symm
      _ ≤ μ_n (sublevel h t_n) := measure_mono hsub
  have hmass_R : ENNReal.ofReal (den0 - β) ≤ 1 - μ_n (sublevel h t_n) := by
    have hsub : (sublevel (n := n) h b_n)ᶜ ⊆ (sublevel (n := n) h t_n)ᶜ :=
      Set.compl_subset_compl.mpr fun x hx => le_trans hx ht_mem.2
    have hcompl : 1 - μ_n (sublevel h t_n) = μ_n (sublevel h t_n)ᶜ := by
      rw [measure_compl (measurableSet_sublevel hch t_n) (measure_ne_top _ _), measure_univ]
    have h1 : μ_n (sublevel h b_n)ᶜ = π_n {x | δ < Z_n x} := by
      rw [hmp_map, Measure.map_apply toE.measurable (measurableSet_sublevel hch b_n).compl]
      congr 1; ext x
      simp only [mem_preimage, mem_compl_iff, sublevel, sumTest, toE, MeasurableEquiv.coe_toLp,
        Set.mem_ofPred_eq, not_le, Z_n, b_n]
      rw [lt_div_iff₀ (mul_pos hσ_pos hsqn_pos)]
      constructor <;> intro h1 <;> linarith
    have h2 : (π_n {x | δ < Z_n x}).toReal =
        ∫ x, (Set.Ioi δ).indicator (fun _ => (1 : ℝ)) (Z_n x) ∂π_n := by
      rw [integral_comp_indicator_one_eq_toReal hZ_meas measurableSet_Ioi]; rfl
    have h3 : ∫ x, stepRightLower δ η (Z_n x) ∂π_n ≤
        ∫ x, (Set.Ioi δ).indicator (fun _ => (1 : ℝ)) (Z_n x) ∂π_n := by
      refine integral_mono ?_ ((integrable_const (1 : ℝ)).indicator (measurableSet_Ioi.preimage hZ_meas))
        (fun x => stepRightLower_le_indicator hη_pos (Z_n x))
      exact Integrable.of_bound (hsR.cont_f.measurable.comp hZ_meas).aestronglyMeasurable 1
        (ae_of_all _ fun x => by
          unfold stepRightLower
          rw [Real.norm_eq_abs, abs_of_nonneg (quinticStep_nonneg _)]
          exact quinticStep_le_one _)
    have h4 := lindeberg_standardized_bound hch hBh hσ_pos hsR n hn1
    have h5 : den0 ≤ ∫ z, stepRightLower δ η z ∂(gaussianReal 0 1) := by
      have hle_ind : ∫ z, (Set.Ici (δ + η)).indicator (fun _ => (1 : ℝ)) z ∂(gaussianReal 0 1) ≤
          ∫ z, stepRightLower δ η z ∂(gaussianReal 0 1) := by
        refine integral_mono ((integrable_const (1 : ℝ)).indicator measurableSet_Ici) ?_
          (fun z => indicator_le_stepRightLower hη_pos z)
        exact Integrable.of_bound hsR.cont_f.measurable.aestronglyMeasurable 1
          (ae_of_all _ fun z => by
            unfold stepRightLower
            rw [Real.norm_eq_abs, abs_of_nonneg (quinticStep_nonneg _)]
            exact quinticStep_le_one _)
      rw [integral_indicator_one_eq_toReal measurableSet_Ici] at hle_ind
      exact (gaussianReal_std_Ici_ge (δ + η) (by linarith)).trans hle_ind
    have hC_sR : (|η⁻¹| ^ 3 * 60) / 6 * K3 / Real.sqrt n ≤ β := by
      have : |η⁻¹| ^ 3 * 60 ≤ |η⁻¹| ^ 3 * 60 + |η⁻¹| ^ 3 * 60 := le_add_of_nonneg_right (by positivity)
      calc (|η⁻¹| ^ 3 * 60) / 6 * K3 / Real.sqrt n
          ≤ C_err / Real.sqrt n := by dsimp only [C_err]; gcongr
        _ ≤ β := hCerr_n_le
    have hreal_ge : den0 - β ≤ (π_n {x | δ < Z_n x}).toReal := by
      linarith [(abs_le.mp h4).1, h3, h2, h5, hC_sR]
    rw [hcompl]
    calc ENNReal.ofReal (den0 - β)
        ≤ ENNReal.ofReal (π_n {x | δ < Z_n x}).toReal := ENNReal.ofReal_le_ofReal hreal_ge
      _ = π_n {x | δ < Z_n x} := ENNReal.ofReal_toReal (measure_ne_top _ _)
      _ = μ_n (sublevel h b_n)ᶜ := h1.symm
      _ ≤ μ_n (sublevel h t_n)ᶜ := measure_mono hsub
  -- Combine into cheegerConst μ_n ≤ ofReal (C_target + ε)
  have hden_pos : 0 < den0 - β := by linarith
  have hA_pos : 0 < μ_n (sublevel h t_n) :=
    lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hden_pos) hmass_L
  have hA_lt1 : μ_n (sublevel h t_n) < 1 := by
    have h1m_pos : 0 < 1 - μ_n (sublevel h t_n) :=
      lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hden_pos) hmass_R
    exact tsub_pos_iff_lt.mp h1m_pos
  refine ⟨n, hn1, ?_⟩
  calc cheegerConst μ_n
      ≤ minkowskiBoundary μ_n (sublevel h t_n) / min (μ_n (sublevel h t_n)) (1 - μ_n (sublevel h t_n)) :=
        iInf₂_le_of_le (sublevel h t_n) (measurableSet_sublevel hch t_n)
          (iInf₂_le_of_le hA_pos hA_lt1 (le_refl _))
    _ ≤ ENNReal.ofReal ((D_h / (2 * δ * σ_h)) * (num0 + β)) / ENNReal.ofReal (den0 - β) := by
        exact ENNReal.div_le_div hmb_tn (le_min hmass_L hmass_R)
    _ = ENNReal.ofReal ((D_h / (2 * δ * σ_h)) * (num0 + β) / (den0 - β)) := by
        rw [← ENNReal.ofReal_div_of_pos hden_pos]
    _ ≤ ENNReal.ofReal (C_target + ε) := ENNReal.ofReal_le_ofReal hβ_bound.le

end Optim.KLS
