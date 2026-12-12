import BoseEinstein.ExchangeFillingNativeManyChartSymmetricKinetic
import BoseEinstein.ExchangeFillingNativeManyChartWeightBound
import BoseEinstein.ExchangeFillingNativeManyChartScreenMeasurable
import BoseEinstein.ExchangeFillingNativeManyChartLowerMeasurable

/-! Exact total form kinetic of the actual upper and lower simultaneous Gibbs exchanges. -/

namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Set MeasureTheory
open scoped BigOperators
noncomputable section

variable {C : Type*} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M)
variable (k : Option C → ℕ) {m : ℕ}

local notation "Labels" => Σ s, Fin (k s)
local notation "B" => inputSpeciesBox L M k
local notation "Q" => Fin (m + 1) × Fin 3
local notation "Point" => ExchangeFillingManyChartPoint C L M
local notation "InPoint" => ExchangeFillingManyChartInputPoint C L M
local notation "ν" => Measure.pi (fun _ : Fin (m + 1) ↦ inputVolume C L M)
local notation "μ" => Measure.pi (fun _ : Fin (m + 1) ↦ pointVolume C L M)

/-- For the actual canonical upper screen, the joint output form energy has the exact
input kinetic and exact original-wave screening and angular terms. -/
theorem exists_upperSymmetricProduct_totalOutputKinetic
    (E : Labels ≃ Fin (m + 1)) {K r : ℝ} (hK : 0 < K) (hF : F.IsCanonicalUpper K)
    (hr : 0 < r) (hrL : 6 * r < L.val) (hrM : 6 * r < M.val)
    {v : Option C → Interaction} (u : ∀ s, Jet (B s)) (hu : ∀ s, u s ∈ formDomain (B s) (v s))
    (hNorm : ∀ s, ‖(u s).1‖ = 1)
    (A : Set ((Fin (m + 1) → Point) → ℂ))
    (hA : ∀ f : ∀ s, SmoothTest (B s) (v s),
      F.jointValue (F.upperScreenAngle K r) (symmetricProductValueAt L M k E f) ∈ A) :
    let θ := F.upperScreenAngle K r (ι := Fin (m + 1))
    let hθ := F.measurable_upperScreenAngle K r (ι := Fin (m + 1))
    let hPhysical : ∀ (x : Fin (m + 1) → InPoint) a y, x a = Sum.inl y → θ a x = 0 :=
      fun x a y hy ↦ by
        change F.upperScreenAngle K r a x = 0
        rw [upperScreenAngle, hy]
    ∃ e : Q → Lp ℂ 2 μ, (F.jointIsometry θ hθ hPhysical (symmetricProductJetAt L M k E u).1, e) ∈
      closure (outputDirectionalJets A) ∧
      (∑ q, ‖e q‖ ^ 2) = (∑ s, ∑ q : Direction (B s), ‖(u s).2 q‖ ^ 2) +
        ∑ q, ∫ x, (F.kineticWeight θ q x).toReal * ‖(symmetricProductJetAt L M k E u).1 x‖ ^ 2 ∂ν := by
  intro θ hθ hPhysical
  obtain ⟨Bnd, hB, hBound⟩ := F.exists_kineticWeight_upperScreenAngle_bound (m := m) hK hF hr hrL hrM
  exact exists_jointIsometry_symmetricProduct_totalOutputKinetic L M k E F θ hθ hPhysical
    (fun q b ↦ F.inputDirectionallyDifferentiable_upperScreenAngle hK hF hr hrL hrM q.1 b q.2)
    Bnd hB hBound u hu hNorm A hA

/-- The lower screen and rotation have the same exact joint form kinetic accounting
on the native labelled product, with the prescribed lower collar. -/
theorem exists_lowerSymmetricProduct_totalOutputKinetic
    (E : Labels ≃ Fin (m + 1)) {H K r : ℝ} (hK : 0 < K) (hF : F.IsCanonicalLower H K)
    (hr : 0 < r) (hrL : 6 * r < L.val)
    {v : Option C → Interaction} (u : ∀ s, Jet (B s)) (hu : ∀ s, u s ∈ formDomain (B s) (v s))
    (hNorm : ∀ s, ‖(u s).1‖ = 1)
    (A : Set ((Fin (m + 1) → Point) → ℂ))
    (hA : ∀ f : ∀ s, SmoothTest (B s) (v s),
      F.jointValue (F.lowerScreenAngle H K r) (symmetricProductValueAt L M k E f) ∈ A) :
    let θ := F.lowerScreenAngle H K r (ι := Fin (m + 1))
    let hθ := F.measurable_lowerScreenAngle H K r (ι := Fin (m + 1))
    let hPhysical : ∀ (x : Fin (m + 1) → InPoint) a y, x a = Sum.inl y → θ a x = 0 :=
      fun x a y hy ↦ by
        change F.lowerScreenAngle H K r a x = 0
        rw [lowerScreenAngle, hy]
    ∃ e : Q → Lp ℂ 2 μ, (F.jointIsometry θ hθ hPhysical (symmetricProductJetAt L M k E u).1, e) ∈
      closure (outputDirectionalJets A) ∧
      (∑ q, ‖e q‖ ^ 2) = (∑ s, ∑ q : Direction (B s), ‖(u s).2 q‖ ^ 2) +
        ∑ q, ∫ x, (F.kineticWeight θ q x).toReal * ‖(symmetricProductJetAt L M k E u).1 x‖ ^ 2 ∂ν := by
  intro θ hθ hPhysical
  obtain ⟨Bnd, hB, hBound⟩ := F.exists_kineticWeight_lowerScreenAngle_bound (m := m) hK hF hr hrL
  exact exists_jointIsometry_symmetricProduct_totalOutputKinetic L M k E F θ hθ hPhysical
    (fun q b ↦ F.inputDirectionallyDifferentiable_lowerScreenAngle hK hF hr hrL q.1 b q.2)
    Bnd hB hBound u hu hNorm A hA

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
