import BoseEinstein.ColdGraphEndpointSum

/-! # Recovering a physical matching from its open strings and closed permutation -/

namespace BoseEinstein.MarkedSegment

noncomputable section

variable {m k : ℕ}

/-- The open slots of an actual embedding, regarded as an injection into all marked labels. -/
def coldGraphSlotEmbedding (e : Fin k ↪ Fin (m + k)) :
    (Σ j : Fin m, Fin (coldGraphStringLength e j)) ↪ Fin k where
  toFun p := (coldGraphStringSlots e p).val
  inj' _ _ h := (coldGraphStringSlots e).injective (Subtype.ext h)

@[simp] theorem coldGraphSlotEmbedding_apply (e : Fin k ↪ Fin (m + k)) (j : Fin m)
    (i : Fin (coldGraphStringLength e j)) : coldGraphSlotEmbedding e ⟨j, i⟩ = coldGraphStringMark e j i := rfl

theorem mem_range_coldGraphSlotEmbedding (e : Fin k ↪ Fin (m + k)) (i : Fin k) :
    i ∈ Set.range (coldGraphSlotEmbedding e) ↔ coldGraphOpenMark e i := by
  constructor
  · rintro ⟨p, rfl⟩
    exact (coldGraphStringSlots e p).property
  · intro h
    obtain ⟨p, hp⟩ := (coldGraphStringSlots e).surjective ⟨i, h⟩
    exact ⟨p, congrArg Subtype.val hp⟩

/-- A graph has at most `k` edges in each of its strings. -/
theorem coldGraphStringLength_le (e : Fin k ↪ Fin (m + k)) (j : Fin m) :
    coldGraphStringLength e j ≤ k := by
  have hDegree := coldGraphStringLength_sum_add_closed_card e
  have hSingle := Finset.single_le_sum (f := coldGraphStringLength e) (s := Finset.univ)
    (fun i _ ↦ Nat.zero_le (coldGraphStringLength e i)) (Finset.mem_univ j)
  omega

/-- The finite graph data consist of the length at every physical bath cut, the ordered labels
on those strings, and an independent permutation on the remaining labels. -/
abbrev ColdGraphEndpointData (m k : ℕ) :=
  Σ l : Fin m → Fin (k + 1), Σ o : (Σ j : Fin m, Fin (l j).val) ↪ Fin k,
    Equiv.Perm {i : Fin k // i ∉ Set.range o}

/-- The coordinate labels of the closed part have the same subtype whether they are defined
by their component or by exclusion from the string slots. -/
def coldGraphClosedComplement (e : Fin k ↪ Fin (m + k)) :
    {i : Fin k // ¬ coldGraphOpenMark e i} ≃ {i : Fin k // i ∉ Set.range (coldGraphSlotEmbedding e)} :=
  Equiv.subtypeEquivRight fun i ↦ (not_congr (mem_range_coldGraphSlotEmbedding e i)).symm

/-- Record the string and ring data of an actual physical embedding. -/
def coldGraphEncode (e : Fin k ↪ Fin (m + k)) : ColdGraphEndpointData m k :=
  ⟨fun j ↦ ⟨coldGraphStringLength e j, Nat.lt_succ_of_le (coldGraphStringLength_le e j)⟩,
    coldGraphSlotEmbedding e, (coldGraphClosedComplement e).permCongr (coldGraphClosedPermutation e)⟩

private def coldGraphOpenTarget (l : Fin m → Fin (k + 1))
    (o : (Σ j : Fin m, Fin (l j).val) ↪ Fin k) (p : Σ j : Fin m, Fin (l j).val) : Fin (m + k) :=
  if hj : p.2.val + 1 < (l p.1).val then
    Fin.natAdd m (o ⟨p.1, ⟨p.2.val + 1, hj⟩⟩)
  else Fin.castAdd k p.1

/-- Read the outgoing target of a marked label from the finite graph data. -/
def coldGraphDecode (d : ColdGraphEndpointData m k) (i : Fin k) : Fin (m + k) := by
  classical
  rcases d with ⟨l, o, π⟩
  exact if hi : i ∈ Set.range o then
    coldGraphOpenTarget l o ((Equiv.ofInjective o o.injective).symm ⟨i, hi⟩)
  else Fin.natAdd m (π ⟨i, hi⟩).val

theorem coldGraphDecode_open (l : Fin m → Fin (k + 1))
    (o : (Σ j : Fin m, Fin (l j).val) ↪ Fin k) (π : Equiv.Perm {i : Fin k // i ∉ Set.range o})
    (j : Fin m) (i : Fin (l j).val) :
    coldGraphDecode ⟨l, o, π⟩ (o ⟨j, i⟩) =
      if h : i.val + 1 < (l j).val then Fin.natAdd m (o ⟨j, ⟨i.val + 1, h⟩⟩)
      else Fin.castAdd k j := by
  have hm : o ⟨j, i⟩ ∈ Set.range o := ⟨⟨j, i⟩, rfl⟩
  have hSlot : (Equiv.ofInjective o o.injective).symm ⟨o ⟨j, i⟩, hm⟩ = ⟨j, i⟩ :=
    (Equiv.ofInjective o o.injective).symm_apply_apply ⟨j, i⟩
  simp only [coldGraphDecode, dite_eq_left hm]
  exact congrArg (coldGraphOpenTarget l o) hSlot

theorem coldGraphDecode_closed (l : Fin m → Fin (k + 1))
    (o : (Σ j : Fin m, Fin (l j).val) ↪ Fin k) (π : Equiv.Perm {i : Fin k // i ∉ Set.range o})
    (i : Fin k) (hi : i ∉ Set.range o) : coldGraphDecode ⟨l, o, π⟩ i = Fin.natAdd m (π ⟨i, hi⟩).val := by
  simp only [coldGraphDecode, dite_eq_right hi]

/-- Reconstruct every outgoing edge of the original matching from ordered string slots and the
permutation on the closed labels. -/
theorem coldGraphDecode_encode (e : Fin k ↪ Fin (m + k)) (i : Fin k) :
    coldGraphDecode (coldGraphEncode e) i = e i := by
  let l (j : Fin m) : Fin (k + 1) := ⟨coldGraphStringLength e j, Nat.lt_succ_of_le (coldGraphStringLength_le e j)⟩
  let o := coldGraphSlotEmbedding e
  let C := coldGraphClosedComplement e
  let π := coldGraphClosedPermutation e
  change coldGraphDecode ⟨l, o, C.permCongr π⟩ i = e i
  by_cases hi : i ∈ Set.range o
  · obtain ⟨⟨j, p⟩, rfl⟩ := hi
    rw [coldGraphDecode_open]
    exact (coldGraphStringMark_image e j p).symm
  · rw [coldGraphDecode_closed _ _ _ _ hi]
    exact coldGraphClosedPermutation_apply e (C.symm ⟨i, hi⟩)

/-- No physical embeddings are identified when labels are recorded by their open strings and
closed permutation. -/
theorem coldGraphEncode_injective : Function.Injective (coldGraphEncode (m := m) (k := k)) := by
  intro e f h
  apply Function.Embedding.ext
  intro i
  rw [← coldGraphDecode_encode e i, ← coldGraphDecode_encode f i, h]

end
end BoseEinstein.MarkedSegment
