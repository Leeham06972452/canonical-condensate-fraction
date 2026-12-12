import BoseEinstein.ComponentPartition
import Mathlib.Logic.Relation

/-!
# Component expansion of the open-arm partition

An edge family that touches a given arm decomposes uniquely into the
connected component of that arm and a family with disjoint arm support.
The resulting reindexing gives the deletion recurrence for the positive
coefficient argument.
-/

namespace BoseEinstein

open scoped BigOperators

noncomputable section

variable {V E : Type*} [DecidableEq V] [DecidableEq E]

/-- The arms incident to a family of interaction edges. -/
def openArmSupport (ends : E → Finset V) (F : Finset E) : Finset V :=
  F.biUnion ends

/-- Two arms are connected when they can be joined by edges from the family. -/
def OpenArmReach (ends : E → Finset V) (F : Finset E) : V → V → Prop :=
  Relation.ReflTransGen (fun a b ↦ ∃ e ∈ F, a ∈ ends e ∧ b ∈ ends e)

/-- A connected family has at least one edge and connects all incident arms. -/
def OpenArmConnected (ends : E → Finset V) (F : Finset E) : Prop :=
  F.Nonempty ∧ ∀ a ∈ openArmSupport ends F, ∀ b ∈ openArmSupport ends F,
    OpenArmReach ends F a b

omit [DecidableEq E] in
private theorem openArmSupport_mono (ends : E → Finset V) {F G : Finset E}
    (h : F ⊆ G) : openArmSupport ends F ⊆ openArmSupport ends G := by
  intro a ha
  obtain ⟨e, he, hEnd⟩ := Finset.mem_biUnion.mp ha
  exact Finset.mem_biUnion.mpr ⟨e, h he, hEnd⟩

theorem openArmSupport_union (ends : E → Finset V) (F G : Finset E) :
    openArmSupport ends (F ∪ G) = openArmSupport ends F ∪ openArmSupport ends G := by
  ext a
  constructor
  · intro ha
    obtain ⟨e, he, hEnd⟩ := Finset.mem_biUnion.mp ha
    rcases Finset.mem_union.mp he with heF | heG
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨e, heF, hEnd⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, heG, hEnd⟩)
  · intro ha
    rcases Finset.mem_union.mp ha with haF | haG
    · exact openArmSupport_mono ends Finset.subset_union_left haF
    · exact openArmSupport_mono ends Finset.subset_union_right haG

omit [DecidableEq V] [DecidableEq E] in
private theorem OpenArmReach.symm {ends : E → Finset V} {F : Finset E} {a b : V}
    (h : OpenArmReach ends F a b) : OpenArmReach ends F b a := by
  induction h with
  | refl => exact .refl
  | tail _ hStep ih =>
    obtain ⟨e, he, ha, hb⟩ := hStep
    exact (Relation.ReflTransGen.single ⟨e, he, hb, ha⟩).trans ih

omit [DecidableEq V] [DecidableEq E] in
private theorem OpenArmReach.mono {ends : E → Finset V} {F G : Finset E} {a b : V}
    (h : OpenArmReach ends F a b) (hFG : F ⊆ G) : OpenArmReach ends G a b := by
  induction h with
  | refl => exact .refl
  | tail _ hStep ih =>
    obtain ⟨e, he, ha, hb⟩ := hStep
    exact ih.tail ⟨e, hFG he, ha, hb⟩

/-- Edges belonging to the component of the specified arm. -/
def openArmComponent (ends : E → Finset V) (F : Finset E) (i : V) : Finset E := by
  classical exact F.filter (fun e ↦ ∃ a ∈ ends e, OpenArmReach ends F i a)

omit [DecidableEq V] [DecidableEq E] in
private theorem mem_openArmComponent_iff (ends : E → Finset V) (F : Finset E)
    (i : V) (e : E) :
    e ∈ openArmComponent ends F i ↔ e ∈ F ∧ ∃ a ∈ ends e, OpenArmReach ends F i a := by
  classical
  exact Finset.mem_filter

omit [DecidableEq V] [DecidableEq E] in
private theorem openArmComponent_subset (ends : E → Finset V) (F : Finset E) (i : V) :
    openArmComponent ends F i ⊆ F :=
  fun e he ↦ ((mem_openArmComponent_iff ends F i e).mp he).1

omit [DecidableEq E] in
private theorem openArmComponent_root {ends : E → Finset V} {F : Finset E} {i : V}
    (hi : i ∈ openArmSupport ends F) : i ∈ openArmSupport ends (openArmComponent ends F i) := by
  obtain ⟨e, he, hEnd⟩ := Finset.mem_biUnion.mp hi
  exact Finset.mem_biUnion.mpr
    ⟨e, (mem_openArmComponent_iff ends F i e).mpr ⟨he, i, hEnd, .refl⟩, hEnd⟩

omit [DecidableEq V] [DecidableEq E] in
private theorem reachable_in_openArmComponent {ends : E → Finset V} {F : Finset E} {i a : V}
    (h : OpenArmReach ends F i a) : OpenArmReach ends (openArmComponent ends F i) i a := by
  induction h with
  | refl => exact .refl
  | tail hPrefix hStep ih =>
    obtain ⟨e, he, hb, ha⟩ := hStep
    exact ih.tail ⟨e, (mem_openArmComponent_iff ends F i e).mpr ⟨he, _, hb, hPrefix⟩, hb, ha⟩

omit [DecidableEq E] in
private theorem reachable_of_mem_openArmComponent {ends : E → Finset V} {F : Finset E} {i a : V}
    (ha : a ∈ openArmSupport ends (openArmComponent ends F i)) : OpenArmReach ends F i a := by
  obtain ⟨e, he, hae⟩ := Finset.mem_biUnion.mp ha
  obtain ⟨heF, b, hbe, hib⟩ := (mem_openArmComponent_iff ends F i e).mp he
  exact hib.tail ⟨e, heF, hbe, hae⟩

omit [DecidableEq E] in
private theorem openArmComponent_connected {ends : E → Finset V} {F : Finset E} {i : V}
    (hi : i ∈ openArmSupport ends F) : OpenArmConnected ends (openArmComponent ends F i) := by
  obtain ⟨e, he, _⟩ := Finset.mem_biUnion.mp (openArmComponent_root hi)
  refine ⟨⟨e, he⟩, fun a ha b hb ↦ ?_⟩
  exact (reachable_in_openArmComponent (reachable_of_mem_openArmComponent ha)).symm.trans
    (reachable_in_openArmComponent (reachable_of_mem_openArmComponent hb))

private theorem openArmComponent_support_disjoint (ends : E → Finset V) (F : Finset E) (i : V) :
    Disjoint (openArmSupport ends (openArmComponent ends F i))
      (openArmSupport ends (F \ openArmComponent ends F i)) := by
  apply Finset.disjoint_left.mpr
  intro a ha hRest
  obtain ⟨e, he, hEnd⟩ := Finset.mem_biUnion.mp hRest
  obtain ⟨heF, heNot⟩ := Finset.mem_sdiff.mp he
  exact heNot ((mem_openArmComponent_iff ends F i e).mpr
    ⟨heF, a, hEnd, reachable_of_mem_openArmComponent ha⟩)

private theorem openArmComponent_union {ends : E → Finset V} {C R : Finset E} {i : V}
    (hi : i ∈ openArmSupport ends C) (hC : OpenArmConnected ends C)
    (hEnds : ∀ e ∈ C, (ends e).Nonempty)
    (hSep : Disjoint (openArmSupport ends C) (openArmSupport ends R)) :
    openArmComponent ends (C ∪ R) i = C := by
  have hStay {a : V} (h : OpenArmReach ends (C ∪ R) i a) : a ∈ openArmSupport ends C := by
    induction h with
    | refl => exact hi
    | tail _ hStep ih =>
      obtain ⟨e, he, ha, hb⟩ := hStep
      rcases Finset.mem_union.mp he with heC | heR
      · exact Finset.mem_biUnion.mpr ⟨e, heC, hb⟩
      · exact False.elim (Finset.disjoint_left.mp hSep ih (Finset.mem_biUnion.mpr ⟨e, heR, ha⟩))
  ext e
  rw [mem_openArmComponent_iff]
  constructor
  · rintro ⟨he, a, ha, hr⟩
    rcases Finset.mem_union.mp he with heC | heR
    · exact heC
    · exact False.elim (Finset.disjoint_left.mp hSep (hStay hr)
        (Finset.mem_biUnion.mpr ⟨e, heR, ha⟩))
  · intro he
    obtain ⟨a, ha⟩ := hEnds e he
    exact ⟨Finset.mem_union_left _ he, a, ha,
      (hC.2 i hi a (Finset.mem_biUnion.mpr ⟨e, he, ha⟩)).mono Finset.subset_union_left⟩

/-- Edge families whose incident arms belong to a specified retained set. -/
def openArmEdgeSubsets (ends : E → Finset V) (edges : Finset E) (D : Finset V) :
    Finset (Finset E) := edges.powerset.filter fun F ↦ openArmSupport ends F ⊆ D

/-- The edge expansion evaluated on a retained set of arms. -/
def openArmPartition (ends : E → Finset V) (edges : Finset E) (weight : Finset E → ℝ)
    (D : Finset V) : ℝ :=
  ∑ F ∈ openArmEdgeSubsets ends edges D, weight F

/-- Connected edge families with exactly the specified arm support. -/
def openArmConnectedSubsets (ends : E → Finset V) (edges : Finset E)
    (S : Finset V) : Finset (Finset E) := by
  classical
  exact edges.powerset.filter fun C ↦ OpenArmConnected ends C ∧ openArmSupport ends C = S

/-- The sum of the activities of connected edge families on a prescribed
support. -/
def openArmComponentWeight (ends : E → Finset V) (edges : Finset E) (weight : Finset E → ℝ)
    (S : Finset V) : ℝ :=
  ∑ C ∈ openArmConnectedSubsets ends edges S, weight C

omit [DecidableEq E] in
private theorem mem_openArmEdgeSubsets (ends : E → Finset V) (edges : Finset E)
    (D : Finset V) (F : Finset E) :
    F ∈ openArmEdgeSubsets ends edges D ↔ F ⊆ edges ∧ openArmSupport ends F ⊆ D := by
  simp [openArmEdgeSubsets]

omit [DecidableEq E] in
private theorem mem_openArmConnectedSubsets (ends : E → Finset V) (edges : Finset E)
    (S : Finset V) (C : Finset E) :
    C ∈ openArmConnectedSubsets ends edges S ↔
      C ⊆ edges ∧ OpenArmConnected ends C ∧ openArmSupport ends C = S := by
  classical
  simp [openArmConnectedSubsets]

omit [DecidableEq E] in
/-- With no retained arms the sole admissible edge family is empty. -/
theorem openArmPartition_empty (ends : E → Finset V) (edges : Finset E)
    (hEnds : ∀ e ∈ edges, (ends e).Nonempty) (weight : Finset E → ℝ) :
    openArmPartition ends edges weight ∅ = weight ∅ := by
  have hSubsets : openArmEdgeSubsets ends edges ∅ = {∅} := by
    ext F
    rw [mem_openArmEdgeSubsets, Finset.mem_singleton]
    constructor
    · rintro ⟨hFE, hArms⟩
      by_contra hn
      obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hn
      obtain ⟨a, ha⟩ := hEnds e (hFE he)
      exact Finset.notMem_empty a (hArms (Finset.mem_biUnion.mpr ⟨e, he, ha⟩))
    · rintro rfl
      exact ⟨Finset.empty_subset _, by simp [openArmSupport]⟩
  simp [openArmPartition, hSubsets]

omit [DecidableEq E] in
theorem openArmEdges_disjoint_of_supports_disjoint {ends : E → Finset V} {C R : Finset E}
    (hC : ∀ e ∈ C, (ends e).Nonempty)
    (hSep : Disjoint (openArmSupport ends C) (openArmSupport ends R)) :
    Disjoint C R := by
  apply Finset.disjoint_left.mpr
  intro e heC heR
  obtain ⟨i, hi⟩ := hC e heC
  exact Finset.disjoint_left.mp hSep (Finset.mem_biUnion.mpr ⟨e, heC, hi⟩)
    (Finset.mem_biUnion.mpr ⟨e, heR, hi⟩)

set_option maxHeartbeats 800000 in
/-- The deletion recurrence for an edge expansion follows by reindexing
each family incident to the deleted arm by its component and remainder. -/
theorem openArmPartition_sub_erase (ends : E → Finset V) (edges : Finset E)
    (hEnds : ∀ e ∈ edges, (ends e).card = 2) (weight : Finset E → ℝ)
    (hMul : ∀ F G, F ⊆ edges → G ⊆ edges →
      Disjoint (openArmSupport ends F) (openArmSupport ends G) →
      weight (F ∪ G) = weight F * weight G)
    (D : Finset V) (i : V) :
    openArmPartition ends edges weight D - openArmPartition ends edges weight (D.erase i) =
      ∑ S ∈ componentSupports D i,
        openArmComponentWeight ends edges weight S * openArmPartition ends edges weight (D \ S) := by
  classical
  let L := (openArmEdgeSubsets ends edges D).filter fun F ↦ i ∈ openArmSupport ends F
  let T := (componentSupports D i).sigma fun S ↦
    (openArmConnectedSubsets ends edges S) ×ˢ (openArmEdgeSubsets ends edges (D \ S))
  let join (p : (S : Finset V) × (Finset E × Finset E)) := p.2.1 ∪ p.2.2
  have hL (F : Finset E) : F ∈ L ↔
      F ⊆ edges ∧ openArmSupport ends F ⊆ D ∧ i ∈ openArmSupport ends F := by
    rw [show F ∈ L ↔ F ∈ openArmEdgeSubsets ends edges D ∧ i ∈ openArmSupport ends F
      from Finset.mem_filter, mem_openArmEdgeSubsets, and_assoc]
  have hT (p : (S : Finset V) × (Finset E × Finset E)) : p ∈ T ↔
      (p.1 ⊆ D ∧ i ∈ p.1 ∧ 2 ≤ p.1.card) ∧
      (p.2.1 ⊆ edges ∧ OpenArmConnected ends p.2.1 ∧ openArmSupport ends p.2.1 = p.1) ∧
      (p.2.2 ⊆ edges ∧ openArmSupport ends p.2.2 ⊆ D \ p.1) := by
    simp [T, componentSupports, mem_openArmConnectedSubsets, mem_openArmEdgeSubsets]
  have hSep (p : (S : Finset V) × (Finset E × Finset E)) (hp : p ∈ T) :
      Disjoint (openArmSupport ends p.2.1) (openArmSupport ends p.2.2) := by
    obtain ⟨_, ⟨_, _, hS⟩, _, hR⟩ := (hT p).mp hp
    exact Finset.disjoint_left.mpr (fun a ha hb ↦ (Finset.mem_sdiff.mp (hR hb)).2 (hS ▸ ha))
  have hNonempty (e : E) (he : e ∈ edges) : (ends e).Nonempty := by
    apply Finset.card_pos.mp
    rw [hEnds e he]
    decide
  have hComponent (p : (S : Finset V) × (Finset E × Finset E)) (hp : p ∈ T) :
      openArmComponent ends (join p) i = p.2.1 := by
    obtain ⟨⟨_, hi, _⟩, ⟨hC, hConn, hS⟩, _, _⟩ := (hT p).mp hp
    exact openArmComponent_union (hS.symm ▸ hi) hConn (fun e he ↦ hNonempty e (hC he))
      (hSep p hp)
  have hRest (p : (S : Finset V) × (Finset E × Finset E)) (hp : p ∈ T) :
      join p \ p.2.1 = p.2.2 := by
    have hC := ((hT p).mp hp).2.1.1
    have hDisj := openArmEdges_disjoint_of_supports_disjoint
      (fun e he ↦ hNonempty e (hC he)) (hSep p hp)
    ext e
    simp only [join, Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun ⟨h, hc⟩ ↦ h.resolve_left hc,
      fun he ↦ ⟨Or.inr he, fun hc ↦ Finset.disjoint_left.mp hDisj hc he⟩⟩
  have hReindex : (∑ p ∈ T, weight (join p)) = ∑ F ∈ L, weight F := by
    refine Finset.sum_bij (fun p _ ↦ join p) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro p hp
      obtain ⟨⟨hSD, hi, _⟩, ⟨hC, _, hS⟩, hR, hRD⟩ := (hT p).mp hp
      apply (hL _).mpr
      refine ⟨Finset.union_subset hC hR, ?_, ?_⟩
      · simpa only [join, openArmSupport_union, hS] using
          Finset.union_subset hSD (hRD.trans Finset.sdiff_subset)
      · simpa only [join, openArmSupport_union, hS] using
          (Finset.mem_union_left (openArmSupport ends p.2.2) hi)
    · intro p hp q hq hpq
      have hC : p.2.1 = q.2.1 := by rw [← hComponent p hp, ← hComponent q hq, hpq]
      have hS : p.1 = q.1 := by
        rw [← ((hT p).mp hp).2.1.2.2, ← ((hT q).mp hq).2.1.2.2, hC]
      have hR : p.2.2 = q.2.2 := by rw [← hRest p hp, ← hRest q hq, hpq, hC]
      exact Sigma.ext hS (heq_of_eq (Prod.ext hC hR))
    · intro F hF
      obtain ⟨hFE, hFD, hi⟩ := (hL F).mp hF
      let C := openArmComponent ends F i
      let R := F \ C
      let S := openArmSupport ends C
      have hCF : C ⊆ F := openArmComponent_subset ends F i
      have hiS : i ∈ S := openArmComponent_root hi
      have hSep := openArmComponent_support_disjoint ends F i
      have hCConn : OpenArmConnected ends C := openArmComponent_connected hi
      have hSCard : 2 ≤ S.card := by
        obtain ⟨e, he⟩ := hCConn.1
        rw [← hEnds e (hFE (hCF he))]
        exact Finset.card_le_card fun a ha ↦ Finset.mem_biUnion.mpr ⟨e, he, ha⟩
      refine ⟨⟨S, C, R⟩, (hT _).mpr ⟨⟨(openArmSupport_mono ends hCF).trans hFD, hiS, hSCard⟩,
        ⟨hCF.trans hFE, hCConn, rfl⟩, Finset.sdiff_subset.trans hFE, ?_⟩, ?_⟩
      · intro a ha
        exact Finset.mem_sdiff.mpr
          ⟨hFD (openArmSupport_mono ends Finset.sdiff_subset ha),
            fun haS ↦ Finset.disjoint_left.mp hSep haS ha⟩
      · exact Finset.union_sdiff_of_subset hCF
  have hProd :
      (∑ p ∈ T, weight (join p)) = ∑ S ∈ componentSupports D i,
        openArmComponentWeight ends edges weight S * openArmPartition ends edges weight (D \ S) := by
    calc
      _ = ∑ p ∈ T, weight p.2.1 * weight p.2.2 := by
        apply Finset.sum_congr rfl
        intro p hp
        exact hMul _ _ ((hT p).mp hp).2.1.1 ((hT p).mp hp).2.2.1 (hSep p hp)
      _ = _ := by
        simp only [T, Finset.sum_sigma, Finset.sum_product,
          openArmComponentWeight, openArmPartition, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have hErase :
      (openArmEdgeSubsets ends edges D).filter (fun F ↦ i ∉ openArmSupport ends F) =
        openArmEdgeSubsets ends edges (D.erase i) := by
    ext F
    simp only [Finset.mem_filter, mem_openArmEdgeSubsets, and_assoc]
    apply and_congr_right
    intro _
    refine ⟨fun ⟨hD, hi⟩ a ha ↦ Finset.mem_erase.mpr ⟨fun h ↦ hi (h ▸ ha), hD ha⟩,
      fun h ↦ ⟨h.trans (Finset.erase_subset _ _), fun hi ↦ Finset.notMem_erase i D (h hi)⟩⟩
  rw [← hProd, hReindex]
  unfold openArmPartition
  rw [← hErase, ← Finset.sum_filter_add_sum_filter_not
    (s := openArmEdgeSubsets ends edges D) (p := fun F ↦ i ∈ openArmSupport ends F) (f := weight)]
  change (∑ F ∈ L, weight F) + _ - _ = _
  ring

end
end BoseEinstein
