module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Challenge: Explicit Lower Bounds for the KLS Constant (`C_20c`)

This file formalizes the exact definitions of the Kannan–Lovász–Simonovits (KLS) constant
`C_20c` from `teorth/optimizationproblems` (`constants/20c.md`):

- Ambient space: `EuclideanSpace ℝ (Fin n)` with its canonical Euclidean (`ℓ₂`) distance
  and Lebesgue measure `volume`.
- `IsLogConcave μ`: probability measure with density `x ↦ 1_S(x) * exp (-V x)` for a
  measurable convex domain `S` and measurable convex potential `V` on `S`.
- `IsIsotropic μ`: probability measure with barycenter `0` and covariance matrix `I_n`.
- `minkowskiBoundary μ A`: outer Minkowski boundary measure
  `liminf_{ε → 0⁺} (μ (Metric.cthickening ε A) - μ A) / ε`.
- `cheegerConst μ`: infimum of `minkowskiBoundary μ A / min (μ A) (1 - μ A)` over all
  Borel sets `A` with `0 < μ A < 1`.
- `invCheegerConst μ := (cheegerConst μ)⁻¹` in `ℝ≥0∞`.
- `klsConstant := ⨆ n ≥ 1, ⨆ μ isotropic log-concave on ℝⁿ, invCheegerConst μ`.

## Main Statements

1. `unifIso1_admissible_and_nondegenerate`: Calibration / non-degeneracy check showing the
   1D isotropic uniform measure on `(-√3, √3)` is admissible and has `invCheegerConst ≤ √3 < ⊤`.
2. `klsConstant_ge_sqrt_two_pi`: `√(2π) ≤ C_20c` (`≈ 2.50662827`, improving `√3 ≈ 1.7320508`).
3. `klsConstantSym_ge_sqrt_pi`: `√π ≤ C_20c^sym` (`≈ 1.77245385 > √3`) even among centrally
   symmetric isotropic log-concave probability measures.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Optim.KLS

/-- A Borel probability measure `μ` on `EuclideanSpace ℝ (Fin n)` is *log-concave* if it has
density `x ↦ 1_S(x) * exp (-V x)` with respect to Lebesgue measure `volume`, for some measurable
convex effective domain `S` and measurable function `V` that is convex on `S`. -/
def IsLogConcave {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsProbabilityMeasure μ ∧
  ∃ (S : Set (EuclideanSpace ℝ (Fin n))) (V : EuclideanSpace ℝ (Fin n) → ℝ),
    MeasurableSet S ∧ Convex ℝ S ∧ Measurable V ∧ ConvexOn ℝ S V ∧
    μ = volume.withDensity
      (fun x => S.indicator (fun y => ENNReal.ofReal (Real.exp (-V y))) x)

/-- A Borel probability measure `μ` on `EuclideanSpace ℝ (Fin n)` is *isotropic* if all first and
second coordinate moments are integrable, its barycenter is `0`, and its covariance matrix is
the identity `I_n`. -/
def IsIsotropic {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsProbabilityMeasure μ ∧
  (∀ i : Fin n, Integrable (fun x : EuclideanSpace ℝ (Fin n) => x i) μ) ∧
  (∀ i : Fin n, ∫ x, x i ∂μ = 0) ∧
  (∀ i j : Fin n, Integrable (fun x : EuclideanSpace ℝ (Fin n) => x i * x j) μ) ∧
  (∀ i j : Fin n, ∫ x, x i * x j ∂μ = if i = j then 1 else 0)

/-- A measure `μ` on `EuclideanSpace ℝ (Fin n)` is *centrally symmetric* if it is invariant
under negation `x ↦ -x`. -/
def IsCentrallySymmetric {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n))) : Prop :=
  Measure.map (fun x : EuclideanSpace ℝ (Fin n) => -x) μ = μ

/-- Outer Minkowski boundary measure of a set `A ⊂ EuclideanSpace ℝ (Fin n)` with respect to `μ`:
`μ⁺(A) = liminf_{ε → 0⁺} (μ (A_ε) - μ A) / ε`, where `A_ε = Metric.cthickening ε A` is the closed
Euclidean `ε`-neighborhood (empty when `A = ∅`). -/
noncomputable def minkowskiBoundary {n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (A : Set (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  Filter.liminf
    (fun ε : ℝ => (μ (Metric.cthickening ε A) - μ A) / ENNReal.ofReal ε)
    (𝓝[>] (0 : ℝ))

/-- The Cheeger (isoperimetric) constant `h_μ` of a probability measure `μ`, defined as the
infimum of `μ⁺(A) / min(μ(A), 1 - μ(A))` over all Borel sets `A` with `0 < μ(A) < 1`. -/
noncomputable def cheegerConst {n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  ⨅ (A : Set (EuclideanSpace ℝ (Fin n))) (_ : MeasurableSet A)
    (_ : 0 < μ A) (_ : μ A < 1),
    minkowskiBoundary μ A / min (μ A) (1 - μ A)

/-- The inverse Cheeger constant `ψ_μ := h_μ⁻¹` in `ℝ≥0∞`. -/
noncomputable def invCheegerConst {n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  (cheegerConst μ)⁻¹

/-- Dimension-`n` KLS constant `ψ_n`: supremum of `ψ_μ` over all isotropic log-concave
probability measures `μ` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def klsConstantDim (n : ℕ) : ℝ≥0∞ :=
  ⨆ (μ : Measure (EuclideanSpace ℝ (Fin n))) (_ : IsLogConcave μ) (_ : IsIsotropic μ),
    invCheegerConst μ

/-- The global KLS constant `C_20c := sup_{n ≥ 1} ψ_n`. -/
noncomputable def klsConstant : ℝ≥0∞ :=
  ⨆ (n : ℕ) (_ : 1 ≤ n), klsConstantDim n

/-- The centrally symmetric KLS constant: supremum of `ψ_μ` over all centrally symmetric
isotropic log-concave probability measures across all dimensions `n ≥ 1`. -/
noncomputable def klsConstantSym : ℝ≥0∞ :=
  ⨆ (n : ℕ) (_ : 1 ≤ n) (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (_ : IsLogConcave μ) (_ : IsIsotropic μ) (_ : IsCentrallySymmetric μ),
    invCheegerConst μ

/-- The 1D isotropic uniform probability measure on `(-√3, √3)` in `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def unifIso1 : Measure (EuclideanSpace ℝ (Fin 1)) :=
  volume.withDensity (fun x =>
    ({y : EuclideanSpace ℝ (Fin 1) | -Real.sqrt 3 < y 0 ∧ y 0 < Real.sqrt 3}).indicator
      (fun _ => ENNReal.ofReal (Real.exp (-Real.log (2 * Real.sqrt 3)))) x)

/-- Non-degeneracy / calibration theorem: `unifIso1` is isotropic log-concave and satisfies
`invCheegerConst unifIso1 ≤ √3 < ⊤`. -/
theorem unifIso1_admissible_and_nondegenerate :
    IsLogConcave unifIso1 ∧ IsIsotropic unifIso1 ∧
      invCheegerConst unifIso1 ≤ ENNReal.ofReal (Real.sqrt 3) := by
  sorry

/-- Main Theorem: the KLS constant for isotropic log-concave measures satisfies
`C_20c ≥ √(2π) ≈ 2.50662827`. -/
theorem klsConstant_ge_sqrt_two_pi :
    ENNReal.ofReal (Real.sqrt (2 * Real.pi)) ≤ klsConstant := by
  sorry

/-- Centrally Symmetric Theorem: even among centrally symmetric isotropic log-concave measures,
the KLS constant satisfies `C_20c^sym ≥ √π ≈ 1.77245385 > √3`. -/
theorem klsConstantSym_ge_sqrt_pi :
    ENNReal.ofReal (Real.sqrt Real.pi) ≤ klsConstantSym := by
  sorry

end Optim.KLS
