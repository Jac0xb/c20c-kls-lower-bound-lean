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
# Shared Definitions for `C_20c` (Matching `Challenge.lean` Verbatim)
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

end Optim.KLS
