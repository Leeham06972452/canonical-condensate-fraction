import BoseEinstein.OpenArmIterativeFreeze
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Fin

/-!
# Arm tests and exact conditioning

Each mark records two arms and two endpoints. A closed mark uses the
same endpoint on both sides. The split mark can use distinct endpoints,
which are compared only with vertices distinct from that mark.
-/

namespace BoseEinstein

/-- The incoming and outgoing records of one eligible mark. -/
abbrev OpenArmFreezeRecord (A X : Type*) := Fin 2 → A × X

/-- An arm datum carries its assignment and trajectory. Piece and vertex
identifiers preserve equality for shared exterior endpoints. All visit,
distance, phase and regularity predicates use the fixed geometric data. -/
structure OpenArmFreezeContext (I A X P V : Type*) where
  armIrregular : A → Prop
  armUnconfined : A → Prop
  endpointFar : A → X → Prop
  originalAnchors : Finset V
  anchorNeighbor : A → V → Prop
  anchorTooClose : A → V → Prop
  anchorCap : ℕ
  markClose : X → X → Prop
  markClose_symm : ∀ {x y}, markClose x y → markClose y x
  exteriorPieces : Finset P
  exteriorVertices : Finset V
  armPieces : I → Fin 2 → A × X → Finset P
  armVertices : I → Fin 2 → A × X → Finset V
  visits : A → P → Prop
  pieceIrregular : P → Prop
  frozenVertexTooClose : I → Fin 2 → A × X → V → Prop
  visitorCap : ℕ

namespace OpenArmFreezeContext

variable {I A X P V : Type*} (C : OpenArmFreezeContext I A X P V)
  [DecidableEq I] [DecidableEq P] [DecidableEq V]

private def frozenCollection {Y : Type*} [DecidableEq Y] (exterior : Finset Y)
    (collect : I → Fin 2 → A × X → Finset Y) (d : I → OpenArmFreezeRecord A X)
    (F : Finset I) : Finset Y :=
  exterior ∪ F.biUnion (fun i ↦ Finset.univ.biUnion (fun s ↦ collect i s (d i s)))

omit [DecidableEq I] in
private theorem frozenCollection_congr {Y : Type*} [DecidableEq Y] (exterior : Finset Y)
    (collect : I → Fin 2 → A × X → Finset Y) {d e : I → OpenArmFreezeRecord A X}
    {F : Finset I} (h : ∀ i ∈ F, d i = e i) :
    frozenCollection exterior collect d F = frozenCollection exterior collect e F := by
  ext y
  simp only [frozenCollection, Finset.mem_union, Finset.mem_biUnion,
    Finset.mem_univ, true_and]
  constructor
  · rintro (hy | ⟨i, hi, s, hy⟩)
    · exact Or.inl hy
    · exact Or.inr ⟨i, hi, s, h i hi ▸ hy⟩
  · rintro (hy | ⟨i, hi, s, hy⟩)
    · exact Or.inl hy
    · exact Or.inr ⟨i, hi, s, (h i hi).symm ▸ hy⟩

omit [DecidableEq I] in
private theorem frozenCollection_mono {Y : Type*} [DecidableEq Y] (exterior : Finset Y)
    (collect : I → Fin 2 → A × X → Finset Y) (d : I → OpenArmFreezeRecord A X)
    {F G : Finset I} (h : F ⊆ G) :
    frozenCollection exterior collect d F ⊆ frozenCollection exterior collect d G := by
  intro y
  simp only [frozenCollection, Finset.mem_union, Finset.mem_biUnion,
    Finset.mem_univ, true_and]
  rintro (hy | ⟨i, hi, s, hy⟩)
  · exact Or.inl hy
  · exact Or.inr ⟨i, h hi, s, hy⟩

/-- Rule 1 and the anchor tests of Rule 2 apply to each arm separately. -/
def initialArmBad (q : A × X) : Prop := by
  classical
  exact C.armIrregular q.1 ∨ C.armUnconfined q.1 ∨ C.endpointFar q.1 q.2 ∨
    C.anchorCap < (C.originalAnchors.filter (C.anchorNeighbor q.1)).card ∨
    ∃ v ∈ C.originalAnchors, C.anchorTooClose q.1 v

/-- Rule 3 uses the visitors to the candidate anchor, and compares
the candidate anchor and endpoint with distinct frozen vertices.
The vertex predicate incorporates the same-phase requirement. -/
def laterArmBad (pieces : Finset P) (vertices : Finset V) (i : I) (s : Fin 2)
    (q : A × X) : Prop := by
  classical
  exact C.visitorCap < (pieces.filter (C.visits q.1)).card ∨
    (∃ p ∈ pieces, C.visits q.1 p ∧ C.pieceIrregular p) ∨
    ∃ v ∈ vertices, C.frozenVertexTooClose i s q v

omit [DecidableEq I] [DecidableEq P] [DecidableEq V] in
private theorem laterArmBad_mono {P₁ P₂ : Finset P} {V₁ V₂ : Finset V}
    (hP : P₁ ⊆ P₂) (hV : V₁ ⊆ V₂) {i : I} {s : Fin 2} {q : A × X} :
    C.laterArmBad P₁ V₁ i s q → C.laterArmBad P₂ V₂ i s q := by
  classical
  unfold laterArmBad
  rintro (h | ⟨p, hp, hVisit, hIrreg⟩ | ⟨v, hv, hClose⟩)
  · exact Or.inl (h.trans_le (Finset.card_le_card (Finset.filter_subset_filter _ hP)))
  · exact Or.inr (Or.inl ⟨p, hP hp, hVisit, hIrreg⟩)
  · exact Or.inr (Or.inr ⟨v, hV hv, hClose⟩)

/-- The concrete simultaneous protocol with two arms per eligible mark.
The initial separation test includes all four comparisons between the
two endpoints of one label and the two endpoints of a distinct label. -/
def rules : OpenArmFreezeRules I (OpenArmFreezeRecord A X) where
  initialBad _ q := ∃ s, C.initialArmBad (q s)
  close _ q _ r := ∃ s t, C.markClose (q s).2 (r t).2
  close_symm := by
    rintro _ _ _ _ ⟨s, t, h⟩
    exact ⟨t, s, C.markClose_symm h⟩
  laterBad d F i q := ∃ s, C.laterArmBad
    (frozenCollection C.exteriorPieces C.armPieces d F)
    (frozenCollection C.exteriorVertices C.armVertices d F) i s (q s)
  laterBad_congr := by
    intro d e F i q h
    rw [frozenCollection_congr C.exteriorPieces C.armPieces h,
      frozenCollection_congr C.exteriorVertices C.armVertices h]
  laterBad_mono := by
    rintro d F G i q hFG ⟨s, h⟩
    exact ⟨s, C.laterArmBad_mono
      (frozenCollection_mono C.exteriorPieces C.armPieces d hFG)
      (frozenCollection_mono C.exteriorVertices C.armVertices d hFG) h⟩

/-- Fill the survivor records while retaining all data in the final
frozen set. The two endpoints are explicit, even at the split mark. -/
def complete (F : Finset I) (d : I → OpenArmFreezeRecord A X) (arms : I → Fin 2 → A)
    (ends : I → Fin 2 → X) (i : I) : OpenArmFreezeRecord A X :=
  if i ∈ F then d i else fun s ↦ (arms i s, ends i s)

/-- The initial mark separation constraint depends only on the proposed
mark positions and the previously recorded endpoint positions. -/
def EndsSeparated (S F : Finset I) (d : I → OpenArmFreezeRecord A X)
    (ends : I → Fin 2 → X) : Prop :=
  ∀ i ∈ S, i ∉ F → ∀ j ∈ S, j ≠ i → ∀ s t,
    ¬ C.markClose (ends i s) (if j ∈ F then (d j t).2 else ends j t)

/-- The permitted records on one side with the final frozen pieces fixed. -/
def ArmPass (F : Finset I) (d : I → OpenArmFreezeRecord A X) (i : I) (s : Fin 2)
    (q : A × X) : Prop :=
  ¬ C.initialArmBad q ∧ ¬ C.laterArmBad (frozenCollection C.exteriorPieces C.armPieces d F)
    (frozenCollection C.exteriorVertices C.armVertices d F) i s q

/-- A neighborhood that certifies both arm tests against the full list
of possible frozen pieces, and the initial separation of the mark,
certifies survival through every freezing round. -/
theorem not_mem_final_of_armPass (S : Finset I) (d : I → OpenArmFreezeRecord A X)
    {i : I} (hArm : ∀ s, C.ArmPass (S.erase i) d i s (d i s))
    (hClose : ∀ j ∈ S, j ≠ i → ∀ s t, ¬ C.markClose (d i s).2 (d j t).2) :
    i ∉ C.rules.final S d := by
  apply C.rules.not_mem_final_of_pass
  · intro h
    rcases (C.rules.mem_initial.mp h).2 with ⟨s, hs⟩ | ⟨j, hj, hji, s, t, hc⟩
    · exact (hArm s).1 hs
    · exact hClose j hj hji s t hc
  · rintro ⟨s, hs⟩
    exact (hArm s).2 hs

/-- Exact conditioning on the complete freezing record. At fixed mark
positions the remaining tests apply separately to the two assignment
and trajectory lists. The reference data already contains all recorded
decisions and all frozen trajectories. -/
theorem sameHistory_complete_iff (S : Finset I) (d : I → OpenArmFreezeRecord A X)
    (arms : I → Fin 2 → A) (ends : I → Fin 2 → X) :
    let F := C.rules.final S d
    C.rules.SameHistory S d (complete F d arms ends) ↔
      C.EndsSeparated S F d ends ∧
        ∀ s i, i ∈ S → i ∉ F → C.ArmPass F d i s (arms i s, ends i s) := by
  let F := C.rules.final S d
  let e := complete F d arms ends
  have hFrozen (i : I) (hi : i ∈ F) : e i = d i := ite_eq_left hi
  have hLive (i : I) (hi : i ∉ F) (s : Fin 2) : e i s = (arms i s, ends i s) := by
    simp [e, complete, hi]
  have hEnds (j : I) (t : Fin 2) :
      (e j t).2 = (if j ∈ F then (d j t).2 else ends j t) := by
    by_cases hj : j ∈ F <;> simp [e, complete, hj]
  have hLater (i : I) (q : OpenArmFreezeRecord A X) :
      C.rules.laterBad e F i q ↔ C.rules.laterBad d F i q :=
    C.rules.laterBad_congr hFrozen
  change C.rules.SameHistory S d e ↔ _
  rw [C.rules.sameHistory_iff]
  constructor
  · rintro ⟨_, hPass⟩
    constructor
    · intro i hi hiF j hj hji s t hClose
      apply (hPass i hi hiF).2.1 j hj hji
      refine ⟨s, t, ?_⟩
      rw [hLive i hiF s, hEnds]
      exact hClose
    · intro s i hi hiF
      refine ⟨fun h ↦ (hPass i hi hiF).1 ⟨s, ?_⟩, fun h ↦ (hPass i hi hiF).2.2 ?_⟩
      · rwa [hLive i hiF]
      · exact (hLater i (e i)).mpr ⟨s, by rwa [hLive i hiF]⟩
  · rintro ⟨hSep, hArms⟩
    refine ⟨hFrozen, fun i hi hiF ↦ ⟨?_, ?_, ?_⟩⟩
    · rintro ⟨s, h⟩
      exact (hArms s i hi hiF).1 (hLive i hiF s ▸ h)
    · rintro j hj hji ⟨s, t, h⟩
      apply hSep i hi hiF j hj hji s t
      rwa [hLive i hiF s, hEnds] at h
    · intro h
      obtain ⟨s, hs⟩ := (hLater i (e i)).mp h
      exact (hArms s i hi hiF).2 (hLive i hiF s ▸ hs)

/-- With the candidate mark positions fixed, one can take each whole
assignment list from either completion without changing the history.
In particular the two surviving bijections can be varied independently
among the lists that pass the corresponding arm tests. -/
theorem sameHistory_mix (S : Finset I) (d : I → OpenArmFreezeRecord A X)
    (ends : I → Fin 2 → X) {a b : I → Fin 2 → A} (choose : Fin 2 → Bool)
    (ha : C.rules.SameHistory S d (complete (C.rules.final S d) d a ends))
    (hb : C.rules.SameHistory S d (complete (C.rules.final S d) d b ends)) :
    C.rules.SameHistory S d (complete (C.rules.final S d) d
      (fun i s ↦ if choose s then a i s else b i s) ends) := by
  have hA := (C.sameHistory_complete_iff S d a ends).mp ha
  have hB := (C.sameHistory_complete_iff S d b ends).mp hb
  apply (C.sameHistory_complete_iff S d _ ends).mpr
  refine ⟨hA.1, fun s i hi hiF ↦ ?_⟩
  split
  · exact hA.2 s i hi hiF
  · exact hB.2 s i hi hiF

end OpenArmFreezeContext
end BoseEinstein
