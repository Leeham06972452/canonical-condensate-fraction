import BoseEinstein.CanonicalSubperiodTerminalNativeGibbs
import BoseEinstein.CanonicalSubperiodTerminalPairComplementReadout
import BoseEinstein.DeletionTransportCanonicalRouteComparison

/-! # Native label erasure in the fixed-tag route coordinates -/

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
local notation "Free" => CanonicalFreeMarks D
local notation "Names" => (Free ≃ Anchor)
local notation "Pos" => Torus b.side
local notation "Paired" => CanonicalSubperiodPairFibre b j
local notation "Ω" => SubperiodRemainder b
local notation "E[" c "]" => CanonicalSubperiodPairCellFibre b j c
local notation "split[" c "]" => canonicalSubperiodPairCellSplit b j c
local notation "tag[" m "]" => canonicalSubperiodPairOriginalRootTag b F s τ σ m
local notation "Left[" m "]" => CanonicalAvailableAnchors D (SubperiodRemainderTag.leftAssignment tag[m])
local notation "incoming[" m "]" => canonicalSubperiodPairRootIncomingEquiv b F s τ σ m

/-- The retained native labels embed in the actual incoming anchors of any
of the independently drawn original-root tags. -/
def canonicalSubperiodPairCellRouteEmbedding {m : ℕ} (c : CanonicalSubperiodPairCellCode b j m)
    (root : Free) : c.1 ↪ Left[root] :=
  ⟨fun a ↦ incoming[root] a.val, fun _ _ h ↦ Subtype.ext ((incoming[root]).injective h)⟩

local notation "emb[" c "," root "]" => canonicalSubperiodPairCellRouteEmbedding b j c root

/-- The held array of the fixed-tag comparison is precisely the exposed
outside-free array in the native exterior. -/
def canonicalSubperiodPairCellRouteHeld {m : ℕ} (c : CanonicalSubperiodPairCellCode b j m)
    (root : Free) (e : E[c]) : {a : Left[root] // a ∉ Set.range emb[c, root]} → Pos :=
  fun a ↦ e.2.2 ⟨incoming[root].symm a.val, fun h ↦ a.property
    ⟨⟨incoming[root].symm a.val, h⟩, (incoming[root]).apply_symm_apply a.val⟩⟩

private theorem pairCellSplit_symm_inside {m : ℕ} (c : CanonicalSubperiodPairCellCode b j m)
    (e : E[c]) (u : c.1 → Pos) (a : c.1) : (split[c].symm (e, u)).2.2 a.val = u a := by
  exact congrArg (fun p ↦ p.2 a) (split[c].apply_symm_apply (e, u))

private theorem pairCellSplit_symm_outside {m : ℕ} (c : CanonicalSubperiodPairCellCode b j m)
    (e : E[c]) (u : c.1 → Pos) (a : {a : Anchor // a ∉ c.1}) :
    (split[c].symm (e, u)).2.2 a.val = e.2.2 a := by
  exact congrArg (fun p ↦ p.1.2.2 a) (split[c].apply_symm_apply (e, u))

set_option maxHeartbeats 2100000 in
/-- On each original-root tag the native erasure after drawing surviving
names is exactly the readout used in the fixed-tag route comparison. -/
theorem canonicalSubperiodPairCellComplementReadout_eq_namedRoute
    {m : ℕ} (c : CanonicalSubperiodPairCellCode b j m) (root : Free) (a : c.1)
    (n : {k : Free // k ≠ root} ≃ {j : Anchor // j ≠ a.val})
    (e : E[c]) (u : c.1 → Pos) :
    let d := canonicalSubperiodPairRootIncomingComplement b F s τ σ a.val root
    let p := split[c].symm (e, u)
    canonicalSubperiodPairComplementReadout b F s τ σ a.val root n
      (p.1, p.2.1, deletionRetainedRemainder a.val p.2.2) =
    deletionCanonicalNamedRouteReadout b tag[root] emb[c, root] a
      (canonicalSubperiodPairCellRouteHeld b j c root e) e.1 e.2.1 (n.trans d) u := by
  intro d p
  rw [canonicalSubperiodPairComplementReadout_eq_canonical]
  unfold deletionCanonicalNamedRouteReadout
  apply congrArg (canonicalSubperiodReadoutDeletedPair b tag[root] (emb[c, root] a) (n.trans d))
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext k
  let held := canonicalSubperiodPairCellRouteHeld b j c root e
  let kept := deletionRetainedRemainder a u
  change p.2.2 (d.symm k).val = deletionAmbientRemainder emb[c, root] a held kept k
  by_cases hk : k.val ∈ Set.range emb[c, root]
  · obtain ⟨i, hi⟩ := hk
    have hne : i ≠ a := fun h ↦ k.property (hi.symm.trans (congrArg emb[c, root] h))
    let ii : {j : Anchor // j ≠ a.val} := ⟨i.val, fun h ↦ hne (Subtype.ext h)⟩
    have hK : d ii = k := Subtype.ext hi
    have hBack : d.symm k = ii := d.symm_apply_eq.mpr hK.symm
    have hRight := deletionAmbientRemainder_apply_emb emb[c, root] a held kept ⟨i, hne⟩
    exact (congrArg (fun z : {j : Anchor // j ≠ a.val} ↦ p.2.2 z.val) hBack).trans
      ((pairCellSplit_symm_inside b j c e u i).trans (hRight.symm.trans
        (congrArg (deletionAmbientRemainder emb[c, root] a held kept) hK)))
  · exact (pairCellSplit_symm_outside b j c e u
      ⟨incoming[root].symm k.val, fun h ↦ hk ⟨⟨incoming[root].symm k.val, h⟩,
        (incoming[root]).apply_symm_apply _⟩⟩).trans
      (deletionAmbientRemainder_apply_held emb[c, root] a held kept k hk).symm

end
end BoseEinstein
