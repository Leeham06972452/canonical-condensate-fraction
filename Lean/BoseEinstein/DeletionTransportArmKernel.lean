import BoseEinstein.DeletionTransportArmGaussian
import BoseEinstein.OpenArmBridgeContactTorus

/-! # The scale bounds for a lifted arm interacting with its frozen bath -/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere.Bridge OAI.HardSphere.GaussianPacking OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

variable {F J : Type*} [Fintype F] [Fintype J]

/-- The contribution of the chosen lift, including the physical
interaction with the frozen bath and the arm's own admissibility set. -/
def OpenArmBathMesh.retainedLiftedKernel (m : OpenArmBathMesh F J)
    (L : SideLength) (interaction : Interaction) (phaseLaw : F → Measure (Time × Time))
    (t : ℝ) (a x : Point) (frozen : F → Time → Point) (good : Set OAI.HardSphere.Bridge.Noise) : ℝ≥0∞ :=
  deletionArmDirectGaussian t (fun j ↦ x j - a j) *
    ∫⁻ β, m.torusWeight L interaction phaseLaw (fun ω s ↦ leg t a x ω s) frozen good β
      ∂OAI.HardSphere.Bridge.law

/-- A positive retained fraction follows from the total permitted bridge
loss, with the physical torus heat kernel supplying the upper bound. -/
theorem OpenArmBathMesh.retainedLiftedKernel_bounds
    (m : OpenArmBathMesh F J) (L : SideLength) (interaction : Interaction)
    (phaseLaw : F → Measure (Time × Time)) (hPhase : ∀ i, ∀ᵐ p ∂phaseLaw i, m.overlap i p.1 p.2)
    (t : ℝ) (a x : Point) (frozen : F → Time → Point)
    (good : Set OAI.HardSphere.Bridge.Noise) (hGood : MeasurableSet good)
    (hRoom : ∀ ω ∈ good, ∀ i s v, m.overlap i s v → ∀ j,
      |leg t a x ω s j - frozen i v j| ≤ L.val / 2)
    {u A B ρ : ℝ} (hu : 0 < u) (hB : 0 ≤ B) (hρ : 0 ≤ ρ)
    (hR : ρ ≤ A * u ^ (4 / 5 : ℝ))
    (hCard : (Fintype.card J : ℝ) ≤ B * u ^ (-(7 / 4) : ℝ))
    (hVar : ∀ j, u ^ (1 / 4 : ℝ) ≤ (legVariance t (m.armTime j) : ℝ))
    (hMesh : good ∩ m.contacts (fun β s ↦ leg t a x β s) frozen (confinementRange interaction) ⊆
      ⋃ j, m.sample (fun β s ↦ leg t a x β s) frozen ρ j)
    (qualityLoss : ℝ≥0∞) (hQuality : OAI.HardSphere.Bridge.law goodᶜ ≤ qualityLoss)
    (η : ℝ≥0∞)
    (hFrac : η ≤ 1 - (qualityLoss + ENNReal.ofReal
      ((B * (2 * A * (Real.sqrt (2 * Real.pi))⁻¹) ^ 3) * u ^ (11 / 40 : ℝ)))) :
    let k := m.retainedLiftedKernel L interaction phaseLaw t a x frozen good
    η * deletionArmDirectGaussian t (fun j ↦ x j - a j) ≤ k ∧
      k ≤ freeTorusHeatKernel L t (fun j ↦ (a j : AddCircle L.val)) (fun j ↦ (x j : AddCircle L.val)) := by
  intro k
  let g := deletionArmDirectGaussian t (fun j ↦ x j - a j)
  have h := m.torusBridgeKernel_bounds_dilute L interaction phaseLaw hPhase t a x frozen good hGood
    hRoom hu hB hρ hR hCard hVar hMesh g qualityLoss hQuality
  have hLift := deletionArmDirectGaussian_le_freeTorusHeatKernel_of_lift L t
    (fun j ↦ (a j : AddCircle L.val)) (fun j ↦ (x j : AddCircle L.val))
    (fun j ↦ x j - a j) (fun j ↦ by rw [AddCircle.coe_sub])
  refine ⟨?_, h.2.trans hLift⟩
  calc
    _ = g * η := mul_comm _ _
    _ ≤ g * (1 - (qualityLoss + ENNReal.ofReal
      ((B * (2 * A * (Real.sqrt (2 * Real.pi))⁻¹) ^ 3) * u ^ (11 / 40 : ℝ)))) := by gcongr
    _ ≤ _ := h.1

end
end BoseEinstein
