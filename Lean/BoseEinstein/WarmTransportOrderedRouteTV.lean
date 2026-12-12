import BoseEinstein.WarmTransportOrderedRouteComplement
import BoseEinstein.WarmTransportOrderedClosedRouteLaw
import BoseEinstein.DeletionTransportJointRouteProjection

/-! Total variation for the actual warm exterior and its two deleted route laws. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section

variable {b : Box} {k m : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
  (mark : Fin (m + 1) ↪ s.Active)
  (hRoot : t.root ∉ deletionOrderedRouteSupport mark)

local notation "X" => Torus b.side
local notation "F" => t.frozen
local notation "G" => deletionOrderedRouteSupport mark
local notation "Held" => s.WarmTransportOrderedHeld t mark hRoot
local notation "first" => s.RootRemovedFreezeRecord F (mark 0)
local notation "R" => s.warmTransportOrderedRouteComplement t mark
local notation "erase" => s.warmTransportOrderedRouteErase t mark hRoot
local notation "ρ" => Measure.pi (fun _ : Fin (m + 1) ↦ (volume : Measure X))
local notation "ν₀" => Measure.pi (fun _ : Fin m ↦ (volume : Measure X))
local notation "e₁" => @deletionRouteSplitFirst X _ m
local notation "e₂" => @deletionRouteSplitLast X _ m

set_option maxHeartbeats 1150000 in
/-- On one measured physical exterior, bounding the conditional difference
of the common edge arrays bounds the joint physical remainder laws. The
second law is read using the predecessor-to-successor matching. -/
theorem warmTransportOrderedRoute_totalVariation_le
    (ξ : Measure Held) [IsProbabilityMeasure ξ] (W₁ W₂ : Held × (Fin (m + 1) → X) → ℝ)
    (hW₁ : Measurable W₁) (hW₂ : Measurable W₂)
    (hW₁₀ : ∀ p, 0 ≤ W₁ p) (hW₂₀ : ∀ p, 0 ≤ W₂ p)
    (hPos₁ : ∀ᵐ a ∂ξ, 0 < ∫ u, W₁ (a, u) ∂ρ)
    (hPos₂ : ∀ᵐ a ∂ξ, 0 < ∫ u, W₂ (a, u) ∂ρ)
    {Y : Type*} [MeasurableSpace Y] (read : first → Y) (hRead : Measurable read)
    {δ : ℝ}
    (hClose : ∀ᵐ a ∂ξ, (∫ y, |deletionRouteMarginalDensity ν₀ volume e₁ W₁ (a, y) -
      deletionRouteMarginalDensity ν₀ volume e₂ W₂ (a, y)| ∂ν₀) ≤ δ) :
    let P := (ξ ⊗ₘ deletionExteriorConditional ρ W₁).map
      (fun p ↦ read (erase 0 (p.1, Fin.tail p.2)))
    let Q := (ξ ⊗ₘ deletionExteriorConditional ρ W₂).map
      (fun p ↦ read ((R).symm (erase (Fin.last m) (p.1, Fin.init p.2))))
    ∃ (hP : IsFiniteMeasure P) (hQ : IsFiniteMeasure Q),
      (@Measure.toSignedMeasure _ _ P hP - @Measure.toSignedMeasure _ _ Q hQ).totalVariation univ ≤
        ENNReal.ofReal δ := by
  intro P Q
  let φ := read ∘ erase 0
  have hφ : Measurable φ := hRead.comp (s.measurable_warmTransportOrderedRouteErase t mark hRoot 0)
  have h₁ : φ ∘ Prod.map id (Prod.fst ∘ e₁) =
      fun p : Held × (Fin (m + 1) → X) ↦ read (erase 0 (p.1, Fin.tail p.2)) := by
    funext p
    rfl
  have h₂ : φ ∘ Prod.map id (Prod.fst ∘ e₂) =
      fun p : Held × (Fin (m + 1) → X) ↦ read ((R).symm (erase (Fin.last m) (p.1, Fin.init p.2))) := by
    funext p
    rcases p with ⟨a, u⟩
    change read (erase 0 (a, (e₂ u).1)) =
      read ((R).symm (erase (Fin.last m) (a, Fin.init u)))
    rw [deletionRouteSplitLast_apply]
    exact s.warmTransportOrderedRouteComplement_readout t mark hRoot read a (Fin.init u)
  have h := deletionJointRouteProjection_totalVariation_le ξ ρ ν₀ (volume : Measure X) e₁ e₂
    (measurePreserving_deletionRouteSplitFirst volume m) (measurePreserving_deletionRouteSplitLast volume m)
    W₁ W₂ hW₁ hW₂ hW₁₀ hW₂₀ hPos₁ hPos₂ hφ δ hClose
  simpa only [h₁, h₂] using h

end
end BoseEinstein.OpenArmWholePeriodStitch
