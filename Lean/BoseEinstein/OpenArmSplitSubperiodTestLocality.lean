import BoseEinstein.OpenArmSplitSubperiodCommonRecord

/-! # Locality of physical subperiod tests with a split root -/

namespace BoseEinstein

open OpenArmFreezeContext ProbabilityTheory
open scoped Classical

noncomputable section

variable (b : Box) (root : Fin b.particles)
variable (x y x' y' : Torus b.side)
variable (armTime radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)

local notation "Label" => Fin b.particles
local notation "Arm" => SubperiodSplitArm b
local notation "Record" => OpenArmPhysicalFreezeRecord Label (Label × Fin 2) b.side
local notation "Vertex" => OpenArmSubperiodVertex Label Label

/-- Split-root tests at an observed exterior record and a full array of
arm records. Only the sampled bath used by each test is inspected. -/
abbrev subperiodSplitTestContext (z : SubperiodSplitRecord b root) (d : Record) :=
  (subperiodSplitFreezeData b root x y armTime radius regularity clearance anchorCap visitorCap).sampledLayout.context (z, d)

local notation "D₁" => subperiodSplitFreezeData b root x y armTime radius regularity clearance anchorCap visitorCap
local notation "D₂" => subperiodSplitFreezeData b root x' y' armTime radius regularity clearance anchorCap visitorCap
local notation "C₁" => subperiodSplitTestContext b root x y armTime radius regularity clearance anchorCap visitorCap
local notation "C₂" => subperiodSplitTestContext b root x' y' armTime radius regularity clearance anchorCap visitorCap

theorem subperiodSplitMarkPosition_eq_of_ne_root (z : SubperiodSplitRecord b root)
    {i : Label} (hi : i ≠ root) (s : Fin 2) :
    subperiodSplitMarkPosition b root x y z i s = subperiodSplitMarkPosition b root x' y' z i s :=
  (subperiodSplitMarkPosition_bath b root x y z ⟨i, hi⟩ s).trans
    (subperiodSplitMarkPosition_bath b root x' y' z ⟨i, hi⟩ s).symm

/-- The intrinsic arm tests and the tests against the original anchors are
identical for the same candidate when the root endpoints are changed. -/
theorem subperiodSplitInitialArmBad_iff (z : SubperiodSplitRecord b root) (d e : Record)
    (q : Arm × Torus b.side) : (C₁ z d).initialArmBad q ↔ (C₂ z e).initialArmBad q := by
  let anchors := (C₁ z d).originalAnchors
  have hAnchor (v : Vertex) (hv : v ∈ anchors) : ∃ a : Label × Fin 2, Sum.inl a = v := by
    change v ∈ (Finset.univ : Finset (Label × Fin 2)).map Function.Embedding.inl at hv
    obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hv
    exact ⟨a, ha⟩
  have hNeighbor (v : Vertex) (hv : v ∈ anchors) :
      (C₁ z d).anchorNeighbor q.1 v ↔ (C₂ z e).anchorNeighbor q.1 v := by
    obtain ⟨a, rfl⟩ := hAnchor v hv
    rfl
  have hClose (v : Vertex) (hv : v ∈ anchors) :
      (C₁ z d).anchorTooClose q.1 v ↔ (C₂ z e).anchorTooClose q.1 v := by
    obtain ⟨a, rfl⟩ := hAnchor v hv
    rfl
  have hCount : anchors.filter ((C₁ z d).anchorNeighbor q.1) =
      anchors.filter ((C₂ z e).anchorNeighbor q.1) := by
    ext v
    simp only [Finset.mem_filter]
    exact and_congr_right (hNeighbor v)
  have hCap : (C₁ z d).anchorCap < (anchors.filter ((C₁ z d).anchorNeighbor q.1)).card ↔
      (C₂ z e).anchorCap < (anchors.filter ((C₂ z e).anchorNeighbor q.1)).card := by
    rw [hCount]
    rfl
  unfold OpenArmFreezeContext.initialArmBad
  exact or_congr Iff.rfl (or_congr Iff.rfl (or_congr Iff.rfl
    (or_congr hCap (exists_congr fun v ↦ and_congr_right (hClose v)))))

private def subperiodSplitFrozenVertices (F : Finset Label) (d : Record) : Finset Vertex :=
  (D₁).layout.exteriorVertices ∪ F.biUnion (fun i ↦ Finset.univ.biUnion
    (fun s ↦ (D₁).layout.armVertices i s (d i s).1.1))

local notation "frozenVertices" => subperiodSplitFrozenVertices b root x y armTime radius regularity clearance anchorCap visitorCap

private theorem mem_subperiodSplitFrozenVertices_mark {F : Finset Label} {d : Record}
    {j : Label × Fin 2} (hj : Sum.inr j ∈ frozenVertices F d) : j.1 ∈ F := by
  simp only [subperiodSplitFrozenVertices, OpenArmSubperiodFreezeData.layout, Finset.mem_union,
    Finset.mem_map, Function.Embedding.inl_apply, reduceCtorEq, and_false, exists_false, false_or,
    Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
    Sum.inr.injEq] at hj
  obtain ⟨i, hi, s, h⟩ := hj
  rw [h]
  exact hi

private theorem subperiodSplitLaterArmBad_iff (z : SubperiodSplitRecord b root) (d e : Record)
    {F : Finset Label} (hRoot : root ∉ F) (hAgree : ∀ i ∈ F, d i = e i)
    (i : Label) (s : Fin 2) (q : Arm × Torus b.side) :
    (C₁ z d).laterArmBad (openArmFrozenPieceIds (D₁).layout F d) (frozenVertices F d) i s q ↔
      (C₂ z e).laterArmBad (openArmFrozenPieceIds (D₁).layout F d) (frozenVertices F e) i s q := by
  have hVertices : frozenVertices F d = frozenVertices F e := by
    ext v
    simp only [subperiodSplitFrozenVertices, Finset.mem_union, Finset.mem_biUnion]
    exact or_congr Iff.rfl (exists_congr fun j ↦ and_congr_right fun hj ↦ by rw [hAgree j hj])
  rw [← hVertices]
  let pieces := openArmFrozenPieceIds (D₁).layout F d
  have hPath (p : Label × Fin 2) (hp : p ∈ pieces) :
      (D₁).sampledLayout.path (z, d) p = (D₂).sampledLayout.path (z, e) p := by
    have hpF := ((D₁).mem_frozenPieceIds_iff F d p).mp hp
    simp only [OpenArmSubperiodFreezeData.sampledLayout, hAgree p.1 hpF]
    rfl
  have hVisit (p : Label × Fin 2) (hp : p ∈ pieces) :
      (C₁ z d).visits q.1 p ↔ (C₂ z e).visits q.1 p := by
    simp only [subperiodSplitTestContext, OpenArmSampledFreezeLayout.context,
      OpenArmPhysicalFreezeLayout.context, hPath p hp]
    rfl
  have hReg (p : Label × Fin 2) (hp : p ∈ pieces) :
      (C₁ z d).pieceIrregular p ↔ (C₂ z e).pieceIrregular p := by
    simp only [subperiodSplitTestContext, OpenArmSampledFreezeLayout.context,
      OpenArmPhysicalFreezeLayout.context, hPath p hp]
    rfl
  have hVertex (v : Vertex) (hv : v ∈ frozenVertices F d) :
      (D₁).sampledLayout.vertex (z, d) v = (D₂).sampledLayout.vertex (z, e) v := by
    cases v with
    | inl a => rfl
    | inr j =>
        have hj := mem_subperiodSplitFrozenVertices_mark b root x y armTime radius regularity clearance
          anchorCap visitorCap hv
        exact subperiodSplitMarkPosition_eq_of_ne_root b root x y x' y' z
          (fun h ↦ hRoot (h ▸ hj)) j.2
  have hClose (v : Vertex) (hv : v ∈ frozenVertices F d) :
      (C₁ z d).frozenVertexTooClose i s q v ↔ (C₂ z e).frozenVertexTooClose i s q v := by
    simp only [subperiodSplitTestContext, OpenArmSampledFreezeLayout.context,
      OpenArmPhysicalFreezeLayout.context, hVertex v hv]
    rfl
  have hCount : pieces.filter ((C₁ z d).visits q.1) = pieces.filter ((C₂ z e).visits q.1) := by
    ext p
    simp only [Finset.mem_filter]
    exact and_congr_right (hVisit p)
  change (C₁ z d).laterArmBad pieces (frozenVertices F d) i s q ↔
    (C₂ z e).laterArmBad pieces (frozenVertices F d) i s q
  unfold OpenArmFreezeContext.laterArmBad
  rw [hCount]
  exact or_congr Iff.rfl (or_congr
    (exists_congr fun p ↦ and_congr_right fun hp ↦ and_congr (hVisit p hp) (hReg p hp))
    (exists_congr fun v ↦ and_congr_right (hClose v)))

/-- A fixed candidate sees the same sampled bath and original anchors when
the split root remains outside the frozen set. The full records may differ
at every live label, including the root. -/
theorem subperiodSplitArmPass_iff_of_agree (z : SubperiodSplitRecord b root) (d e : Record)
    {F : Finset Label} (hRoot : root ∉ F) (hAgree : ∀ i ∈ F, d i = e i)
    (i : Label) (s : Fin 2) (q : Arm × Torus b.side) :
    (C₁ z d).ArmPass F d i s q ↔ (C₂ z e).ArmPass F e i s q := by
  exact and_congr (not_congr (subperiodSplitInitialArmBad_iff b root x y x' y' armTime radius regularity
    clearance anchorCap visitorCap z d e q))
    (not_congr (subperiodSplitLaterArmBad_iff b root x y x' y' armTime radius regularity clearance
      anchorCap visitorCap z d e hRoot hAgree i s q))

/-- Replaying the protocol using only the frozen labels yields the same
history after moving the distinguished live endpoint. -/
theorem subperiodSplitFrozenAt_eq (z : SubperiodSplitRecord b root) (d e : Record)
    {F : Finset Label} (hRoot : root ∉ F) (hAgree : ∀ i ∈ F, d i = e i) (n : ℕ) :
    (C₁ z d).rules.frozenAt F d n = (C₂ z e).rules.frozenAt F e n := by
  let R := (C₁ z d).rules
  let R' := (C₂ z e).rules
  change R.frozenAt F d n = R'.frozenAt F e n
  induction n with
  | zero =>
      apply Finset.ext
      intro i
      change i ∈ R.initial F d ↔ i ∈ R'.initial F e
      simp only [OpenArmFreezeRules.mem_initial]
      refine and_congr_right fun hi ↦ ?_
      rw [hAgree i hi]
      refine or_congr (exists_congr fun s ↦ ?_) (exists_congr fun j ↦ and_congr_right fun hj ↦ ?_)
      · exact subperiodSplitInitialArmBad_iff b root x y x' y' armTime radius regularity
          clearance anchorCap visitorCap z d e (e i s)
      · rw [hAgree j hj]
        rfl
  | succ n ih =>
      apply Finset.ext
      intro i
      change i ∈ R.step F d (R.frozenAt F d n) ↔ i ∈ R'.step F e (R'.frozenAt F e n)
      rw [← ih]
      simp only [OpenArmFreezeRules.mem_step]
      refine or_congr Iff.rfl (and_congr_right fun hi ↦ ?_)
      have hSub := R.frozenAt_subset F d n
      have hLive : root ∉ R.frozenAt F d n := fun h ↦ hRoot (hSub h)
      rw [show d i = e i from hAgree i hi]
      exact exists_congr fun s ↦ subperiodSplitLaterArmBad_iff b root x y x' y'
        armTime radius regularity clearance anchorCap visitorCap z d e hLive
        (fun j hj ↦ hAgree j (hSub hj)) i s (e i s)

/-- The final-on-frozen consistency test agrees for both split endpoints,
including when the rule is called through the dynamic geometry. -/
theorem subperiodSplitFinalOnFrozen_eq (z : SubperiodSplitRecord b root) (d e baseline : Record)
    {F : Finset Label} (hRoot : root ∉ F) (hAgree : ∀ i ∈ F, d i = e i) :
    ((D₁).dynamicGeometry baseline |>.rules z).final F d =
      ((D₂).dynamicGeometry baseline |>.rules z).final F e := by
  rw [OpenArmDynamicFreezeGeometry.final_eq_context, OpenArmDynamicFreezeGeometry.final_eq_context]
  exact subperiodSplitFrozenAt_eq b root x y x' y' armTime radius regularity clearance anchorCap
    visitorCap z d e hRoot hAgree F.card

private theorem subperiodSplitRecorded_agree (z : SubperiodSplitRecord b root) (fill : Arm)
    {F : Finset Label} (hRoot : root ∉ F) (frozen : FrozenArm F → Arm) (i : Label) (hi : i ∈ F) :
    splitArmRecord F (subperiodSplitMarkPosition b root x y z) frozen (fun _ ↦ fill) i =
      splitArmRecord F (subperiodSplitMarkPosition b root x' y' z) frozen (fun _ ↦ fill) i := by
  funext s
  unfold splitArmRecord
  rw [subperiodSplitMarkPosition_eq_of_ne_root b root x y x' y' z (fun h ↦ hRoot (h ▸ hi)) s]

/-- The consistency test on a fixed observed frozen array is common to
both choices of the surviving root positions. -/
theorem subperiodSplitRecordedFinalOnFrozen_eq (z : SubperiodSplitRecord b root) (fill : Arm)
    (baseline : Record) {F : Finset Label} (hRoot : root ∉ F) (frozen : FrozenArm F → Arm) :
    let ends := subperiodSplitMarkPosition b root x y z
    let ends' := subperiodSplitMarkPosition b root x' y' z
    let d := splitArmRecord F ends frozen (fun _ ↦ fill)
    let e := splitArmRecord F ends' frozen (fun _ ↦ fill)
    (((D₁).dynamicGeometry baseline).recordedContext z F ends fill frozen).rules.final F d =
      (((D₂).dynamicGeometry baseline).recordedContext z F ends' fill frozen).rules.final F e := by
  intro ends ends' d e
  exact subperiodSplitFrozenAt_eq b root x y x' y' armTime radius regularity clearance anchorCap
    visitorCap z d e hRoot (subperiodSplitRecorded_agree b root x y x' y' z fill hRoot frozen) F.card

/-- A single allowed section is unchanged when its candidate endpoint is
held fixed and the split root stays live. In particular, a root arm can be
tested with its other endpoint moved independently. -/
theorem subperiodSplitRecordedSectionArmAllowed_eq (z : SubperiodSplitRecord b root) (fill : Arm)
    (baseline : Record) (S : Finset Label) {F : Finset Label} (hRoot : root ∉ F)
    (frozen : FrozenArm F → Arm) (j : RemainingArm F)
    (hEnd : subperiodSplitMarkPosition b root x y z j.val.1 j.val.2 =
      subperiodSplitMarkPosition b root x' y' z j.val.1 j.val.2) :
    let ends := subperiodSplitMarkPosition b root x y z
    let ends' := subperiodSplitMarkPosition b root x' y' z
    ((D₁).dynamicGeometry baseline |>.recordedContext z F ends fill frozen).recordedSectionArmAllowed
      S F ends fill frozen j =
    ((D₂).dynamicGeometry baseline |>.recordedContext z F ends' fill frozen).recordedSectionArmAllowed
      S F ends' fill frozen j := by
  let ends := subperiodSplitMarkPosition b root x y z
  let ends' := subperiodSplitMarkPosition b root x' y' z
  let d := splitArmRecord F ends frozen (fun _ ↦ fill)
  let e := splitArmRecord F ends' frozen (fun _ ↦ fill)
  ext a
  change (j.val.1 ∈ S → (C₁ z d).ArmPass F d j.val.1 j.val.2 (a, ends j.val.1 j.val.2)) ↔
    (j.val.1 ∈ S → (C₂ z e).ArmPass F e j.val.1 j.val.2 (a, ends' j.val.1 j.val.2))
  rw [show ends j.val.1 j.val.2 = ends' j.val.1 j.val.2 from hEnd]
  exact imp_congr Iff.rfl (subperiodSplitArmPass_iff_of_agree b root x y x' y' armTime radius regularity
    clearance anchorCap visitorCap z d e hRoot
    (subperiodSplitRecorded_agree b root x y x' y' z fill hRoot frozen) j.val.1 j.val.2 _)

/-- A surviving arm has the same physical pinned law restricted to its
allowed records whenever its own endpoint is fixed. -/
theorem subperiodSplitRestrictedArmMeasure_eq (z : SubperiodSplitRecord b root) (fill : Arm)
    (baseline : Record) (S : Finset Label) {F : Finset Label} (hRoot : root ∉ F)
    (frozen : FrozenArm F → Arm) (j : RemainingArm F) (hTime : 0 < armTime)
    (τ σ : Equiv.Perm Label)
    (hEnd : subperiodSplitMarkPosition b root x y z j.val.1 j.val.2 =
      subperiodSplitMarkPosition b root x' y' z j.val.1 j.val.2) :
    let ends := subperiodSplitMarkPosition b root x y z
    let ends' := subperiodSplitMarkPosition b root x' y' z
    (subperiodSplitLiftedKernel b hTime root τ σ x y j.val z).restrict
      ((((D₁).dynamicGeometry baseline).recordedContext z F ends fill frozen).recordedSectionArmAllowed
        S F ends fill frozen j) =
    (subperiodSplitLiftedKernel b hTime root τ σ x' y' j.val z).restrict
      ((((D₂).dynamicGeometry baseline).recordedContext z F ends' fill frozen).recordedSectionArmAllowed
        S F ends' fill frozen j) := by
  intro ends ends'
  have hKernel : subperiodSplitLiftedKernel b hTime root τ σ x y j.val z =
      subperiodSplitLiftedKernel b hTime root τ σ x' y' j.val z := by
    simp only [subperiodSplitLiftedKernel, Kernel.comap_apply, subperiodSplitArmPins_eq_observed, hEnd]
  rw [hKernel, subperiodSplitRecordedSectionArmAllowed_eq b root x y x' y' armTime radius regularity
    clearance anchorCap visitorCap z fill baseline S hRoot frozen j hEnd]

end
end BoseEinstein
