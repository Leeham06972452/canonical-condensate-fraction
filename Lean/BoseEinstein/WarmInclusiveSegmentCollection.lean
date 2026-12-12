import BoseEinstein.WarmInclusiveSegmentEncoding

/-! # Ordered bath data for the physical inclusive removal collection -/

namespace BoseEinstein.MarkedSegment.WholePeriodCollection

open Set
open scoped Classical
open private WholePeriodCollection.bathLabel_not_removed from BoseEinstein.CanonicalWholePeriodRemovedSegmentFubini

noncomputable section

variable {N m n : ℕ} {σ : Equiv.Perm (Fin N)} (C : WholePeriodCollection σ m)
  (a : Fin n ≃ C.starts)
  (hCuts : Function.Injective (fun z : C.starts × Fin (m + 1) ↦ (σ ^ z.2.val) z.1.val))

/-- Enumerate a physical inclusive collection without changing any path labels. -/
def openFamily : WholePeriodOpenFamily N m n :=
  ⟨(σ, fun i ↦ (a i).val), fun _ _ h ↦
    (a.prodCongr (Equiv.refl _)).injective (hCuts h)⟩

local notation "p" => C.openFamily a hCuts

theorem range_openFamily_legs : Set.range (p).legs = (C.removedLegs : Set (Fin N)) := by
  rw [(p).range_legs]
  ext x
  constructor
  · rintro ⟨⟨i, j⟩, h⟩
    exact C.mem_removedLegs.mpr ⟨a i, j, h⟩
  · intro h
    obtain ⟨i, j, hj⟩ := C.mem_removedLegs.mp h
    refine ⟨(a.symm i, j), ?_⟩
    change (σ ^ j.val) (a (a.symm i)).val = x
    simpa using hj

/-- The raw bath coordinates of the removal identity and the surviving
original labels are in bijection. -/
def nativeBathChart : Fin (N - C.starts.card * m) ≃ (p).Bath := by
  let e (j : Fin (N - C.starts.card * m)) : (p).Bath :=
    ⟨C.labelSplit (.inl j), fun hj ↦ WholePeriodCollection.bathLabel_not_removed C j
      (Finset.mem_coe.mp (by simpa only [C.range_openFamily_legs a hCuts] using hj))⟩
  apply Equiv.ofBijective e
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, ?_⟩
  · intro i j hij
    exact Sum.inl.inj (C.labelSplit.injective (congrArg (fun z : (p).Bath ↦ z.val) hij))
  · have hCard : C.starts.card = n := by
      simpa using (Fintype.card_congr a).symm
    rw [Fintype.card_fin, hCard,
      Fintype.card_congr (WholePeriodOpenSegment.bathChart (p).legs), Fintype.card_fin]

@[simp] theorem nativeBathChart_val (j : Fin (N - C.starts.card * m)) :
    (C.nativeBathChart a hCuts j).val = C.labelSplit (.inl j) := rfl

/-- The physical terminal labels in the raw coordinates of the actual bath. -/
def nativeRoot : Fin n ↪ Fin (N - C.starts.card * m) :=
  (⟨(p).root, (p).root_injective⟩ : Fin n ↪ (p).Bath).trans (C.nativeBathChart a hCuts).symm.toEmbedding

/-- The compressed bath permutation in those same raw coordinates. -/
def nativePerm : Equiv.Perm (Fin (N - C.starts.card * m)) :=
  (C.nativeBathChart a hCuts).symm.permCongr ((p).bathPerm C.length_pos)

theorem labelSplit_nativeRoot (i : Fin n) :
    C.labelSplit (.inl (C.nativeRoot a hCuts i)) = (σ ^ m) (a i).val := by
  rw [← C.nativeBathChart_val a hCuts]
  change ((C.nativeBathChart a hCuts) ((C.nativeBathChart a hCuts).symm ((p).root i))).val = _
  rw [Equiv.apply_symm_apply]
  rfl

theorem closing_labelSplit_of_nativePerm_eq_root (i : Fin n) (j : Fin (N - C.starts.card * m))
    (h : C.nativePerm a hCuts j = C.nativeRoot a hCuts i) :
    σ (C.labelSplit (.inl j)) = (a i).val :=
  ((p).bathPerm_eq_root_iff C.length_pos (C.nativeBathChart a hCuts j) i).mp
    ((C.nativeBathChart a hCuts).symm.injective h)

theorem closing_labelSplit_of_nativePerm_not_root (j : Fin (N - C.starts.card * m))
    (h : ¬∃ i, C.nativePerm a hCuts j = C.nativeRoot a hCuts i) :
    σ (C.labelSplit (.inl j)) = C.labelSplit (.inl (C.nativePerm a hCuts j)) := by
  let J := C.nativeBathChart a hCuts
  have h' : ¬∃ i, (p).bathPerm C.length_pos (J j) = (p).root i :=
    fun ⟨i, hi⟩ ↦ h ⟨i, congrArg J.symm hi⟩
  rw [← C.nativeBathChart_val a hCuts, ← C.nativeBathChart_val a hCuts]
  change (p).closing (J j).val = (J (J.symm ((p).bathPerm C.length_pos (J j)))).val
  rw [Equiv.apply_symm_apply]
  exact (p).closing_bath_apply_of_not_root C.length_pos (J j) h'

/-- The raw bath coordinates and the deterministic order used in the
canonical count describe the same surviving labels. -/
def nativeToRaw : Fin (N - C.starts.card * m) ≃ Fin (N - n * m) :=
  (C.nativeBathChart a hCuts).trans (WholePeriodOpenSegment.bathChart (p).legs)

theorem nativeToRaw_root :
    (C.nativeRoot a hCuts).trans (C.nativeToRaw a hCuts).toEmbedding = (p).rawRoot := by
  ext i
  simp only [nativeRoot, nativeToRaw, WholePeriodOpenFamily.rawRoot, Function.Embedding.trans_apply,
    Equiv.trans_apply, Equiv.apply_symm_apply, Function.Embedding.coeFn_mk]

theorem nativeToRaw_perm :
    (C.nativeToRaw a hCuts).permCongr (C.nativePerm a hCuts) = (p).rawPerm C.length_pos := by
  ext j
  simp [nativeToRaw, nativePerm, WholePeriodOpenFamily.rawPerm]

end
end BoseEinstein.MarkedSegment.WholePeriodCollection
