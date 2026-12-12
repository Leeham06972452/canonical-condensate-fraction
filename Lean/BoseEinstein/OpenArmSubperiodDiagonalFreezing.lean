import BoseEinstein.OpenArmSubperiodLiftedDiagonal
import BoseEinstein.OpenArmSplitSubperiodTestLocality

/-! # Closed and split freezing at coincident surviving root pins -/

namespace BoseEinstein

open OpenArmFreezeContext Set
open scoped Classical

noncomputable section

set_option synthInstance.maxSize 512

variable (b : Box) (root : Fin b.particles) (x : Torus b.side)
variable (armTime radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)

local notation "Label" => Fin b.particles
local notation "Arm" => SubperiodSplitArm b
local notation "Record" => OpenArmPhysicalFreezeRecord Label (Label × Fin 2) b.side
local notation "Vertex" => OpenArmSubperiodVertex Label Label

/-- Reassemble the canonical exterior record from the split exterior and
the common root position. The two outer half records are preserved. -/
def subperiodDiagonalClosedRecord (z : SubperiodSplitRecord b root) : SubperiodOuterRecord b :=
  ((subperiodDiagonalEndpointEquiv b root).symm (x, z.1), z.2)

local notation "closedRecord" => subperiodDiagonalClosedRecord b root x
local notation "D" => canonicalSubperiodFreezeData b armTime radius regularity clearance anchorCap visitorCap
local notation "D'" => subperiodSplitFreezeData b root x x armTime radius regularity clearance anchorCap visitorCap
private abbrev diagonalClosedContext (z : SubperiodSplitRecord b root) (d : Record) :=
  (D).sampledLayout.context (closedRecord z, d)

private abbrev diagonalSplitContext (z : SubperiodSplitRecord b root) (d : Record) :=
  (D').sampledLayout.context (z, d)

local notation "C" => diagonalClosedContext b root x armTime radius regularity clearance anchorCap visitorCap
local notation "C'" => diagonalSplitContext b root x armTime radius regularity clearance anchorCap visitorCap

theorem canonicalSubperiodDiagonalMarkPositions_eq (z : SubperiodSplitRecord b root) :
    (D).markPosition (closedRecord z) = (D').markPosition z := by
  funext i s
  change (splitRootConfiguration b root).symm (x, z.1.2) i =
    (splitRootConfiguration b root).symm (subperiodHalfAt (x, x) s, z.1.2) i
  fin_cases s <;> rfl

private theorem subperiodDiagonalVertex_eq (z : SubperiodSplitRecord b root) (d : Record) (v : Vertex) :
    (D).sampledLayout.vertex (closedRecord z, d) v = (D').sampledLayout.vertex (z, d) v := by
  cases v with
  | inl a => rfl
  | inr a => exact congrFun (congrFun (canonicalSubperiodDiagonalMarkPositions_eq b root x armTime radius
      regularity clearance anchorCap visitorCap z) a.1) a.2

/-- On the diagonal, the original anchor and intrinsic tests agree on
every candidate, independently of the contents of the record. -/
theorem canonicalSubperiodDiagonalInitialArmBad_iff (z : SubperiodSplitRecord b root) (d : Record)
    (q : Arm × Torus b.side) : (C z d).initialArmBad q ↔ (C' z d).initialArmBad q := by
  have hn (v : Vertex) : (C z d).anchorNeighbor q.1 v ↔ (C' z d).anchorNeighbor q.1 v := by
    simp only [diagonalClosedContext, diagonalSplitContext, OpenArmSampledFreezeLayout.context,
      OpenArmPhysicalFreezeLayout.context,
      subperiodDiagonalVertex_eq b root x armTime radius regularity clearance anchorCap visitorCap z d v]
    rfl
  have hc (v : Vertex) : (C z d).anchorTooClose q.1 v ↔ (C' z d).anchorTooClose q.1 v := by
    simp only [diagonalClosedContext, diagonalSplitContext, OpenArmSampledFreezeLayout.context,
      OpenArmPhysicalFreezeLayout.context,
      subperiodDiagonalVertex_eq b root x armTime radius regularity clearance anchorCap visitorCap z d v]
    rfl
  have hCount : (C z d).originalAnchors.filter ((C z d).anchorNeighbor q.1) =
      (C z d).originalAnchors.filter ((C' z d).anchorNeighbor q.1) := by
    ext v
    simp only [Finset.mem_filter, hn v]
  unfold OpenArmFreezeContext.initialArmBad
  rw [hCount]
  exact or_congr Iff.rfl (or_congr Iff.rfl (or_congr Iff.rfl (or_congr Iff.rfl
    (exists_congr fun v ↦ and_congr_right fun _ ↦ hc v))))

private def subperiodDiagonalFrozenVertices {Ω : Type*} [MeasurableSpace Ω]
    (E : OpenArmSubperiodFreezeData Ω Label Label b.side) (F : Finset Label) (d : Record) : Finset Vertex :=
  E.layout.exteriorVertices ∪ F.biUnion (fun i ↦ Finset.univ.biUnion
    (fun s ↦ E.layout.armVertices i s (d i s).1.1))

private theorem subperiodDiagonalFrozenVertices_eq (d : Record) {F : Finset Label} (hRoot : root ∉ F) :
    subperiodDiagonalFrozenVertices b (D) F d = subperiodDiagonalFrozenVertices b (D') F d := by
  ext v
  simp only [subperiodDiagonalFrozenVertices, Finset.mem_union, Finset.mem_biUnion]
  refine or_congr Iff.rfl (exists_congr fun i ↦ and_congr_right fun hi ↦ ?_)
  refine exists_congr fun s ↦ and_congr_right fun _ ↦ ?_
  have hne : i ≠ root := fun h ↦ hRoot (h ▸ hi)
  simp [OpenArmSubperiodFreezeData.layout, canonicalSubperiodFreezeData, subperiodSplitFreezeData, hne]

private theorem not_mem_subperiodDiagonalFrozenVertices_root (d : Record) {F : Finset Label}
    (hRoot : root ∉ F) (s : Fin 2) :
    (Sum.inr (root, s) : Vertex) ∉ subperiodDiagonalFrozenVertices b (D) F d := by
  simp only [subperiodDiagonalFrozenVertices, OpenArmSubperiodFreezeData.layout, Finset.mem_union,
    Finset.mem_map, Function.Embedding.inl_apply, reduceCtorEq, and_false, exists_false, false_or,
    Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
    Sum.inr.injEq, Prod.mk.injEq]
  rintro ⟨i, hi, _, h, _⟩
  exact hRoot (h ▸ hi)

private theorem canonicalSubperiodDiagonalLaterArmBad_iff (z : SubperiodSplitRecord b root) (d : Record)
    {F : Finset Label} (hRoot : root ∉ F) (i : Label) (s : Fin 2) (q : Arm × Torus b.side) :
    (C z d).laterArmBad (openArmFrozenPieceIds (D).layout F d)
      (subperiodDiagonalFrozenVertices b (D) F d) i s q ↔
    (C' z d).laterArmBad (openArmFrozenPieceIds (D').layout F d)
      (subperiodDiagonalFrozenVertices b (D') F d) i s q := by
  rw [← subperiodDiagonalFrozenVertices_eq b root x armTime radius regularity clearance anchorCap visitorCap d hRoot]
  have hId (v : Vertex) (hv : v ∈ subperiodDiagonalFrozenVertices b (D) F d) :
      (C z d).frozenVertexTooClose i s q v ↔ (C' z d).frozenVertexTooClose i s q v := by
    simp only [diagonalClosedContext, diagonalSplitContext, OpenArmSampledFreezeLayout.context,
      OpenArmPhysicalFreezeLayout.context,
      subperiodDiagonalVertex_eq b root x armTime radius regularity clearance anchorCap visitorCap z d v]
    refine or_congr Iff.rfl (and_congr_left' (and_congr_left' ?_))
    change (Sum.inr (i, (0 : Fin 2)) : Vertex) ≠ v ↔ (Sum.inr (i, if i = root then s else 0) : Vertex) ≠ v
    by_cases hi : i = root
    · subst i
      have hne (t : Fin 2) : (Sum.inr (root, t) : Vertex) ≠ v := fun h ↦
        not_mem_subperiodDiagonalFrozenVertices_root b root armTime radius regularity clearance anchorCap visitorCap
          d hRoot t (h ▸ hv)
      simpa only [ite_true] using iff_of_true (hne 0) (hne s)
    · rw [ite_eq_right hi]
  unfold OpenArmFreezeContext.laterArmBad
  exact or_congr Iff.rfl (or_congr Iff.rfl (exists_congr fun v ↦ and_congr_right (hId v)))

/-- The fixed-frozen-bath tests agree on the diagonal as long as the
root's two identifiers are absent from the frozen vertex collection. -/
theorem canonicalSubperiodDiagonalArmPass_iff (z : SubperiodSplitRecord b root) (d : Record)
    {F : Finset Label} (hRoot : root ∉ F) (i : Label) (s : Fin 2) (q : Arm × Torus b.side) :
    (C z d).ArmPass F d i s q ↔ (C' z d).ArmPass F d i s q :=
  and_congr (not_congr (canonicalSubperiodDiagonalInitialArmBad_iff b root x armTime radius regularity
    clearance anchorCap visitorCap z d q)) (not_congr (canonicalSubperiodDiagonalLaterArmBad_iff b root x
    armTime radius regularity clearance anchorCap visitorCap z d hRoot i s q))

private theorem canonicalSubperiodDiagonalContextFrozenAt_eq (z : SubperiodSplitRecord b root)
    (S : Finset Label) (d : Record) (n : ℕ)
    (hRoot : ∀ m < n, root ∉ (C z d).rules.frozenAt S d m ∨ root ∉ (C' z d).rules.frozenAt S d m) :
    (C z d).rules.frozenAt S d n = (C' z d).rules.frozenAt S d n := by
  let R := (C z d).rules
  let R' := (C' z d).rules
  change R.frozenAt S d n = R'.frozenAt S d n
  induction n with
  | zero =>
      ext i
      change i ∈ R.initial S d ↔ i ∈ R'.initial S d
      simp only [OpenArmFreezeRules.mem_initial]
      exact and_congr_right fun _ ↦ or_congr (exists_congr fun s ↦
        canonicalSubperiodDiagonalInitialArmBad_iff b root x armTime radius regularity clearance
          anchorCap visitorCap z d (d i s)) Iff.rfl
  | succ n ih =>
      have hEq := ih fun m hm ↦ hRoot m (Nat.lt_succ_of_lt hm)
      have hLive := hRoot n (Nat.lt_succ_self n)
      change root ∉ R.frozenAt S d n ∨ root ∉ R'.frozenAt S d n at hLive
      rw [← hEq, or_self] at hLive
      ext i
      change i ∈ R.step S d (R.frozenAt S d n) ↔ i ∈ R'.step S d (R'.frozenAt S d n)
      rw [← hEq]
      simp only [OpenArmFreezeRules.mem_step]
      exact or_congr Iff.rfl (and_congr_right fun _ ↦ exists_congr fun s ↦
        canonicalSubperiodDiagonalLaterArmBad_iff b root x armTime radius regularity clearance
          anchorCap visitorCap z d hLive i s (d i s))


/-- The two protocols agree through every round if the root survives
one of the two runs. Before each test its root identifier is absent. -/
theorem canonicalSubperiodDiagonalFrozenAt_eq (baseline : Record) (z : SubperiodSplitRecord b root)
    (S : Finset Label) (d : Record)
    (hRoot : root ∉ (((D).dynamicGeometry baseline).rules (closedRecord z)).final S d ∨ root ∉ (((D').dynamicGeometry baseline).rules z).final S d)
    (n : ℕ) : (((D).dynamicGeometry baseline).rules (closedRecord z)).frozenAt S d n = (((D').dynamicGeometry baseline).rules z).frozenAt S d n := by
  rw [OpenArmDynamicFreezeGeometry.frozenAt_eq_context, OpenArmDynamicFreezeGeometry.frozenAt_eq_context]
  apply canonicalSubperiodDiagonalContextFrozenAt_eq
  intro m _
  have hClosed : (((D).dynamicGeometry baseline).rules (closedRecord z)).frozenAt S d m = (C z d).rules.frozenAt S d m :=
    ((D).dynamicGeometry baseline).frozenAt_eq_context (closedRecord z) S d m
  have hSplit : (((D').dynamicGeometry baseline).rules z).frozenAt S d m = (C' z d).rules.frozenAt S d m :=
    ((D').dynamicGeometry baseline).frozenAt_eq_context z S d m
  rw [← hClosed, ← hSplit]
  exact hRoot.imp
    (fun h hF ↦ h ((((D).dynamicGeometry baseline).rules (closedRecord z)).frozenAt_subset_final S d m hF))
    (fun h hF ↦ h ((((D').dynamicGeometry baseline).rules z).frozenAt_subset_final S d m hF))

/-- Replaying a supplied frozen record whose label list excludes the
root yields the same rounds under either vertex convention. -/
theorem canonicalSubperiodDiagonalReplay_eq (baseline : Record) (z : SubperiodSplitRecord b root)
    {F : Finset Label} (hRoot : root ∉ F) (d : Record) (n : ℕ) :
    (((D).dynamicGeometry baseline).rules (closedRecord z)).frozenAt F d n = (((D').dynamicGeometry baseline).rules z).frozenAt F d n :=
  canonicalSubperiodDiagonalFrozenAt_eq b root x armTime radius regularity clearance anchorCap visitorCap
    baseline z F d (Or.inl fun hF ↦ hRoot ((((D).dynamicGeometry baseline).rules (closedRecord z)).frozenAt_subset F d F.card hF)) n

/-- A root-surviving terminal label set is exactly the same event in
closed and diagonal split coordinates. -/
theorem canonicalSubperiodDiagonalTerminalSet_eq_iff (baseline : Record) (z : SubperiodSplitRecord b root)
    (a : (Label × Fin 2) → Arm) (S : Finset Label) {F : Finset Label} (hRoot : root ∉ F) :
    ((D).dynamicGeometry baseline).terminalSet S (D).markPosition (closedRecord z, a) = F ↔
      ((D').dynamicGeometry baseline).terminalSet S (D').markPosition (z, a) = F := by
  unfold OpenArmDynamicFreezeGeometry.terminalSet
  rw [canonicalSubperiodDiagonalMarkPositions_eq b root x armTime radius regularity clearance anchorCap visitorCap z]
  let d : Record := fun i s ↦ (a (i, s), (D').markPosition z i s)
  let R := ((D).dynamicGeometry baseline).rules (closedRecord z)
  let R' := ((D').dynamicGeometry baseline).rules z
  change R.final S d = F ↔ R'.final S d = F
  have hEq (h : root ∉ R.final S d ∨ root ∉ R'.final S d) : R.final S d = R'.final S d :=
    canonicalSubperiodDiagonalFrozenAt_eq b root x armTime radius regularity clearance anchorCap visitorCap
      baseline z S d h S.card
  constructor
  · intro h
    exact (hEq (Or.inl (h ▸ hRoot))).symm.trans h
  · intro h
    exact (hEq (Or.inr (h ▸ hRoot))).trans h

/-- Conditioning on the same observed frozen arms allows the same
candidate lifts under the two vertex conventions on the diagonal. -/
theorem canonicalSubperiodDiagonalAllowedArms_eq (baseline : Record) (z : SubperiodSplitRecord b root)
    (S : Finset Label) {F : Finset Label} (hRoot : root ∉ F) (fill : Arm) (frozen : FrozenArm F → Arm)
    (j : RemainingArm F) :
    ((D).dynamicGeometry baseline).allowedArms S F (D).markPosition fill (closedRecord z, frozen) j =
      ((D').dynamicGeometry baseline).allowedArms S F (D').markPosition fill (z, frozen) j := by
  let ends := (D').markPosition z
  let d := splitArmRecord F ends frozen (fun _ ↦ fill)
  unfold OpenArmDynamicFreezeGeometry.allowedArms OpenArmDynamicFreezeGeometry.recordedContext
  rw [canonicalSubperiodDiagonalMarkPositions_eq b root x armTime radius regularity clearance anchorCap visitorCap z]
  ext a
  change (j.val.1 ∈ S → (C z d).ArmPass F d j.val.1 j.val.2 (a, ends j.val.1 j.val.2)) ↔
    (j.val.1 ∈ S → (C' z d).ArmPass F d j.val.1 j.val.2 (a, ends j.val.1 j.val.2))
  exact imp_congr Iff.rfl (canonicalSubperiodDiagonalArmPass_iff b root x armTime radius regularity clearance
    anchorCap visitorCap z d hRoot _ _ _)

theorem subperiodDiagonalClosedRecord_liftedCoordinates (p : CanonicalSubperiodArmArray b) :
    let q := liftedSubperiodDiagonalCoordinates b root p
    subperiodDiagonalClosedRecord b root q.1 q.2.1 = p.1 := by
  intro q
  let e := subperiodDiagonalEndpointEquiv b root
  change (e.symm ((e p.1.1).1, (e p.1.1).2), p.1.2) = p.1
  rw [Prod.eta, e.symm_apply_apply, Prod.eta]

/-- Express the closed terminal event in the coordinates of the exact
lifted-law disintegration. All arm records are carried over unchanged. -/
theorem canonicalSubperiodLiftedDiagonalTerminalSet_eq_iff (baseline : Record) (p : CanonicalSubperiodArmArray b)
    (S : Finset Label) {F : Finset Label} (hRoot : root ∉ F) :
    let q := liftedSubperiodDiagonalCoordinates b root p
    let E := subperiodSplitFreezeData b root q.1 q.1 armTime radius regularity clearance anchorCap visitorCap
    ((D).dynamicGeometry baseline).terminalSet S (D).markPosition p = F ↔
      (E.dynamicGeometry baseline).terminalSet S E.markPosition q.2 = F := by
  intro q E
  have hp : (subperiodDiagonalClosedRecord b root q.1 q.2.1, q.2.2) = p :=
    Prod.ext (subperiodDiagonalClosedRecord_liftedCoordinates b root p) rfl
  rw [← hp]
  exact canonicalSubperiodDiagonalTerminalSet_eq_iff b root q.1 armTime radius regularity clearance
    anchorCap visitorCap baseline q.2.1 q.2.2 S hRoot

/-- Replace the closed exterior coordinates of a tagged freeze outcome
by their split coordinates, preserving its tag and both arm arrays. -/
def subperiodDiagonalFreezeOutcomeCoordinates (S : Finset Label)
    (o : FreezeOutcome (SubperiodOuterRecord b) Arm S) :
    Torus b.side × FreezeOutcome (SubperiodSplitRecord b root) Arm S :=
  let e := subperiodDiagonalEndpointEquiv b root o.2.1.1.1
  (e.1, ⟨o.1, (((e.2, o.2.1.1.2), o.2.1.2), o.2.2)⟩)

/-- A surviving-root branch exposes the same label tag, frozen lifts,
and surviving lifts in the exact diagonal coordinates. -/
theorem canonicalSubperiodLiftedDiagonalObserve_eq (baseline : Record) (p : CanonicalSubperiodArmArray b)
    (S : Finset Label) (hRoot : root ∉ ((D).dynamicGeometry baseline).terminalSet S (D).markPosition p) :
    let q := liftedSubperiodDiagonalCoordinates b root p
    let E := subperiodSplitFreezeData b root q.1 q.1 armTime radius regularity clearance anchorCap visitorCap
    subperiodDiagonalFreezeOutcomeCoordinates b root S (((D).dynamicGeometry baseline).observe S (D).markPosition p) =
      (q.1, (E.dynamicGeometry baseline).observe S E.markPosition q.2) := by
  intro q E
  let F := ((D).dynamicGeometry baseline).terminalSet S (D).markPosition p
  have hF : (E.dynamicGeometry baseline).terminalSet S E.markPosition q.2 = F :=
    (canonicalSubperiodLiftedDiagonalTerminalSet_eq_iff b root armTime radius regularity clearance anchorCap
      visitorCap baseline p S hRoot).mp rfl
  let tag (T : S.powerset) := (q.1, tagFreezeOutcome S T (exposeFrozenArmArray T.val q.2))
  change tag (((D).dynamicGeometry baseline).observe S (D).markPosition p).1 =
    tag ((E.dynamicGeometry baseline).observe S E.markPosition q.2).1
  exact congrArg tag (Subtype.ext hF.symm)

end
end BoseEinstein
