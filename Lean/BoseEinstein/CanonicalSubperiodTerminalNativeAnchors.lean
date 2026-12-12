import BoseEinstein.CanonicalSubperiodTerminalNativeWeightsRelink

/-! # Representative anchors and compactness in each native measured cell -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set GoodSiteRouting OpenArmFreezeContext
open scoped ENNReal Classical

noncomputable section

variable (b : Box) (j : CanonicalSubperiodPairStratum b)

local notation "F" => Subtype.val (Sigma.fst (Sigma.fst j))
local notation "s" => Sigma.snd (Sigma.fst j)
local notation "D" => subperiodSplitRecordedMarkSet b F s
local notation "τ" => canonicalRecordedAnchorRepresentative D (Sigma.fst (Sigma.snd j))
local notation "σ" => canonicalRecordedAnchorRepresentative D (Sigma.fst (Sigma.snd (Sigma.snd j)))
local notation "π" => Sigma.snd (Sigma.snd (Sigma.snd j))
local notation "Anchor" => CanonicalSubperiodPairAnchor b j
local notation "initial" => canonicalRepresentativeFreeAnchors D τ
local notation "Assignments" => canonicalFreeAssignmentPairNames D τ σ
local notation "ac" => Equiv.symm Assignments (π, initial)
local notation "R[" c "]" => canonicalSubperiodPairCellNamedRetained b j initial c
local notation "E[" c "]" => canonicalSubperiodPairCellExteriorEquiv b j initial c
local notation "lift[" c "]" => canonicalSubperiodPairCellRetainedEquiv b j initial c
local notation "namedAnchor" => canonicalSubperiodRouteArmAnchor b (Subtype.val (Prod.fst ac))
  (Subtype.val (Prod.snd ac)) F

set_option maxHeartbeats 900000 in
/-- Both tested arm anchors used in the representative Gibbs theorem are
the matching native physical anchors. -/
theorem canonicalSubperiodPairCellRepresentativeArmAnchor_eq
    {m : ℕ} (c : CanonicalSubperiodPairCellCode b j m) (a : c.1)
    (p : CanonicalSubperiodPairCellFibre b j c) (d : Fin 2) :
    namedAnchor (E[c].symm p).1 (lift[c] a).val d =
      canonicalSubperiodPhysicalPairAnchor b j p.1 a.val d := by
  let i := (initial).symm a.val
  have hp : (Assignments) ac = (π, initial) := (Assignments).apply_symm_apply _
  have h0 : ac.1.val.symm i.val = a.val.val := by
    exact (canonicalFreeAssignmentPairNames_incoming D τ σ ac.1 ac.2 i).symm.trans
      ((congrArg (fun x : (_ ≃ _) × (_ ≃ Anchor) ↦ (x.2 i).val) hp).trans
        (congrArg Subtype.val ((initial).apply_symm_apply a.val)))
  have h1 : ac.2.val.symm i.val = (π a.val).val := by
    exact (canonicalFreeAssignmentPairNames_outgoing D τ σ ac.1 ac.2 i).symm.trans
      ((congrArg (fun x : (Anchor ≃ CanonicalAvailableAnchors D σ) × (_ ≃ Anchor) ↦ (x.1 (x.2 i)).val) hp).trans
        (congrArg (fun z : Anchor ↦ (π z).val) ((initial).apply_symm_apply a.val)))
  fin_cases d
  · change (subperiodHalfAt p.1.1.1.2 0).1 (ac.1.val.symm i.val) =
      (subperiodHalfAt p.1.1.1.2 0).1 (if (0 : Fin 2) = 0 then a.val.val else (π a.val).val)
    rw [ite_eq_left rfl, h0]
  · change (subperiodHalfAt p.1.1.1.2 1).1 (ac.2.val.symm i.val) =
      (subperiodHalfAt p.1.1.1.2 1).1 (if (1 : Fin 2) = 0 then a.val.val else (π a.val).val)
    rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0), h1]

/-- The representative home function reads the actual incoming fine site. -/
theorem canonicalSubperiodPairCellRepresentativeHome_mem {m : ℕ} (hm : 0 < m)
    (c : CanonicalSubperiodPairCellCode b j m) (p : CanonicalSubperiodPairCellFibre b j c) (i : R[c]) :
    namedAnchor (E[c].symm p).1 i.val 0 ∈
      torusMeshCell b.side (torusRouteHome b.side hm
        (canonicalSubperiodPhysicalPairAnchor b j p.1 ((lift[c]).symm i).val 0)) := by
  let a := (lift[c]).symm i
  have h := canonicalSubperiodPairCellRepresentativeArmAnchor_eq b j c a p 0
  have he : lift[c] a = i := (lift[c]).apply_symm_apply i
  change namedAnchor (E[c].symm p).1 i.val 0 ∈
    torusMeshCell b.side (torusRouteHome b.side hm (canonicalSubperiodPhysicalPairAnchor b j p.1 a.val 0))
  rw [← he, h]
  exact mem_torusRouteHome b.side hm _

/-- The exact recorded compact set supplies the representative pair-anchor
separation condition at every retained label. -/
theorem canonicalSubperiodPairCellRepresentative_retained
    {m : ℕ} (c : CanonicalSubperiodPairCellCode b j m) (p : CanonicalSubperiodPairCellFibre b j c)
    (hc : canonicalSubperiodPhysicalCompactPairs b j (torusMeshWidth b.side m) p.1 = c.1)
    (i : R[c]) :
    torusDistance b.side (namedAnchor (E[c].symm p).1 i.val 0) (namedAnchor (E[c].symm p).1 i.val 1) ≤
      torusMeshWidth b.side m := by
  let a := (lift[c]).symm i
  have he : lift[c] a = i := (lift[c]).apply_symm_apply i
  rw [← he, canonicalSubperiodPairCellRepresentativeArmAnchor_eq b j c a p 0,
    canonicalSubperiodPairCellRepresentativeArmAnchor_eq b j c a p 1]
  have ha : a.val ∈ canonicalSubperiodPhysicalCompactPairs b j (torusMeshWidth b.side m) p.1 :=
    hc.symm ▸ a.property
  exact (Finset.mem_filter.mp ha).2

end
end BoseEinstein
