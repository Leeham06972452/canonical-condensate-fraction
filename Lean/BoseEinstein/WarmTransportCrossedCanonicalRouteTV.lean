import BoseEinstein.WarmTransportCrossedCanonicalErasedKernel
import BoseEinstein.WarmTransportCrossedCanonicalRouteMatching
import BoseEinstein.WarmTransportCrossedOrbitTV

/-! Total variation on the actual canonical remainder after matched
physical route deletion and uniform original naming. -/

namespace BoseEinstein.WholePeriodCanonicalRawBranch

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

open private deletionRouteRotate deletionRouteRotate_start from BoseEinstein.DeletionTransportRouteComplement
open private signed_map_comp signed_totalVariation_map_le from BoseEinstein.WarmTransportCrossedOrbitTV
open private warmTransportCrossedErasedNameKernel_signed from BoseEinstein.WarmTransportCrossedCanonicalErasedKernel

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 1850000
set_option synthInstance.maxHeartbeats 160000

variable {b : Box} {T : Temperature} {k m : ℕ} (p : WholePeriodCanonicalRawBranch b T k)

local notation "X" => Torus b.side
local notation "D" => WholePeriodCanonicalRawBranch.recorded p
local notation "In" => CanonicalAvailableAnchors D p.1
local notation "Out" => CanonicalAvailableAnchors D p.2.1
local notation "Names" => CanonicalFreeMarks D ≃ In
local notation "rootName" => WholePeriodCanonicalRawBranch.warmTransportOriginalFreeRoot p
local notation "names[" j "]" => {n : Names // n rootName = j}
local notation "s" => WholePeriodCanonicalRawBranch.stitch p
local notation "t" => WholePeriodCanonicalRawBranch.tag p
local notation "F" => @OpenArmWholePeriodStitch.FreeRootTag.frozen b k s t
local notation "root" => @OpenArmWholePeriodStitch.FreeRootTag.root b k s t
local notation "Y" => (s).RootRemovedFreezeRecord F root
local notation "base[" cross "]" => WholePeriodCanonicalRawBranch.warmTransportCrossedOrbitRepresentative p cross
local notation "st[" cross "]" => WholePeriodCanonicalRawBranch.crossedStitch p (base[cross]).1 (base[cross]).2
local notation "t'[" cross "]" => WholePeriodCanonicalRawBranch.crossedTag p (base[cross]).1 (base[cross]).2
local notation "active[" cross "]" => WholePeriodCanonicalRawBranch.warmTransportCrossedFreeMark p
  (base[cross]).1 (base[cross]).2
local notation "P[" cross "]" => (st[cross]).PhysicalFreezeBranchRecord F
local notation "rem[" cross "," j "]" => (st[cross]).RootRemovedFreezeRecord F (active[cross] j)
local notation "split[" cross "," j "]" => (st[cross]).splitRootFreezeRecord F (active[cross] j)
local notation "matching[" cross "," route "]" => OpenArmWholePeriodStitch.warmTransportOrderedRouteComplement
  (st[cross]) (t'[cross]) (Function.Embedding.trans route active[cross])

private def warmTransportCrossedRouteOriginalNamesEquiv (route : Fin (m + 1) ↪ In) :
    names[route 0] ≃ names[route (Fin.last m)] :=
  Equiv.subtypeEquiv (Equiv.equivCongr (Equiv.refl _) (deletionRouteRotate route)) fun n ↦ by
    change n rootName = route 0 ↔ deletionRouteRotate route (n rootName) = route (Fin.last m)
    rw [← deletionRouteRotate_start route, EmbeddingLike.apply_eq_iff_eq]

set_option maxHeartbeats 2250000 in
/-- Total variation on the full canonical remainder is bounded by the
physical survivor comparison for the actual uniform original-name
readout at each endpoint. -/
theorem warmTransportCrossedErasedNameKernel_totalVariation_le
    (cross : In ≃ Out) (route : Fin (m + 1) ↪ In)
    (P₀ : Measure rem[cross,route 0]) (P₁ : Measure rem[cross,route (Fin.last m)])
    [IsFiniteMeasure P₀] [IsFiniteMeasure P₁] {ε : ℝ≥0∞}
    (hClose : (P₀.toSignedMeasure - P₁.toSignedMeasure.map
      (show rem[cross,route (Fin.last m)] → rem[cross,route 0] from (matching[cross,route]).symm)).totalVariation univ ≤ ε) :
    ((p.warmTransportCrossedErasedNameKernel cross (route 0) ∘ₘ P₀).toSignedMeasure -
      (p.warmTransportCrossedErasedNameKernel cross (route (Fin.last m)) ∘ₘ P₁).toSignedMeasure).totalVariation univ ≤ ε := by
  rw [warmTransportCrossedErasedNameKernel_signed p cross (route 0) P₀,
    warmTransportCrossedErasedNameKernel_signed p cross (route (Fin.last m)) P₁]
  let N := names[route 0]
  let e := p.warmTransportCrossedRouteOriginalNamesEquiv route
  let M : rem[cross,route 0] ≃ᵐ rem[cross,route (Fin.last m)] := matching[cross,route]
  let f₀ (n : N) := p.warmTransportCrossedErasedNameRead cross (route 0) n.val
  let f₁ (n : N) := p.warmTransportCrossedErasedNameRead cross (route (Fin.last m)) (e n).val
  have hSum : (∑ n : names[route (Fin.last m)], P₁.toSignedMeasure.map
      (p.warmTransportCrossedErasedNameRead cross (route (Fin.last m)) n.val)) =
      ∑ n : N, P₁.toSignedMeasure.map (f₁ n) := (e.sum_comp _).symm
  rw [← Fintype.card_congr e, hSum]
  have hNonempty : Nonempty N := by
    let a := canonicalRepresentativeFreeAnchors D p.1
    exact ⟨⟨a.trans (Equiv.swap (a rootName) (route 0)), Equiv.swap_apply_left _ _⟩⟩
  let _ := hNonempty
  apply deletionUniformSignedName_totalVariation_le
  intro n
  have hf₀ := p.measurable_warmTransportCrossedErasedNameRead cross (route 0) n.val
  have hf : f₀ n ∘ M.symm = f₁ n := by
    funext y
    obtain ⟨z, rfl⟩ := M.surjective y
    exact (congrArg (f₀ n) (M.symm_apply_apply z)).trans
      (p.warmTransportCrossedErasedNameRead_routeComplement cross route n.val n.property z).symm
  have hMap := (VectorMeasure.mapGm (f₀ n) : SignedMeasure rem[cross,route 0] →+ SignedMeasure Y).map_sub
    P₀.toSignedMeasure (P₁.toSignedMeasure.map M.symm)
  change _ = P₀.toSignedMeasure.map (f₀ n) - (P₁.toSignedMeasure.map M.symm).map (f₀ n) at hMap
  erw [signed_map_comp _ M.symm.measurable hf₀, hf] at hMap
  rw [← hMap]
  exact (signed_totalVariation_map_le _ hf₀).trans hClose

end
end BoseEinstein.WholePeriodCanonicalRawBranch


