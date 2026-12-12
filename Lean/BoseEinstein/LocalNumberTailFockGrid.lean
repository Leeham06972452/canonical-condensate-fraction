import BoseEinstein.LocalNumberTailFock
import BoseEinstein.LocalTorusSpectralBound

/-!
# From the global Fock multiple-occupation count to a local number tail
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Classical Topology

noncomputable section

/-- The integer index set for a cubical subdivision. -/
def localSubdivisionFinset (p : ℕ) : Finset (Fin 3 → ℤ) := Finset.univ.map (localSubdivisionIndex p)

theorem SectorSpectralTrial.localNumberTailMean_le_subdivision {b : Box} {v : Interaction}
    (s : SectorSpectralTrial b v) (a : Fin 3 → ℝ) {l : ℝ} (hl : 0 < l) (p : ℕ)
    {M : ℕ} (hM : 2 * p ^ 3 ≤ M) :
    s.localNumberTailMean (localTorusPositionLift b.side ⁻¹' localHalfOpenCube a (l * p)) M ≤
      2 * s.localGridMultipleCountMean a l (localSubdivisionFinset p) := by
  let Q (k : Fin 3 → Fin p) := localTorusPositionLift b.side ⁻¹'
    localHalfOpenCube (localGridOrigin a l (localSubdivisionIndex p k)) l
  have hQ (k) : MeasurableSet (Q k) :=
    (measurePreserving_localTorusPositionLift b.side).measurable (measurableSet_localHalfOpenCube _ _)
  have hU : (⋃ k, Q k) = localTorusPositionLift b.side ⁻¹' localHalfOpenCube a (l * p) := by
    dsimp only [Q]
    rw [← preimage_iUnion, iUnion_localHalfOpenCube_subdivision a hl p]
  have hDisj : Pairwise (fun c d ↦ Disjoint (Q c) (Q d)) := by
    intro c d hcd
    exact Set.disjoint_left.2 (fun _ hx hy ↦
      Set.disjoint_left.1 (pairwise_disjoint_localHalfOpenCube_subdivision a hl p hcd) hx hy)
  have hCard : Fintype.card (Fin 3 → Fin p) = p ^ 3 := by simp
  have hMesh : 2 * Fintype.card (Fin 3 → Fin p) ≤ M := by simpa only [hCard] using hM
  let F (i : s.Index) := localTorusGridMultipleCountMean b a l (localSubdivisionFinset p) (formEmbedding b v (s.state i)).val
  have hS := ((s.localGridMultipleCountMean_hasSum a l (localSubdivisionFinset p)).1.mul_left 2)
  have hTail := (s.localNumberTailMean_hasSum (MeasurableSet.iUnion hQ) M).1
  rw [← hU, ← hS.tsum_eq, ← hTail.tsum_eq]
  refine hTail.summable.tsum_le_tsum (fun i ↦ ?_) hS.summable
  let ψ := (formEmbedding b v (s.state i)).val
  let w (X : Configuration b) := ‖ψ X‖ ^ 2
  have hw : Integrable w := (Lp.memLp ψ).integrable_norm_pow (by norm_num)
  have h := integral_numberTail_localNumber_le_two_mul_sum_multiple Q hQ hDisj hw
    (Eventually.of_forall (fun _ ↦ sq_nonneg _)) hMesh
  have hh : (∫ X, numberTail M (localNumber (⋃ k, Q k) X) * w X) ≤ 2 * F i := by
    simpa only [F, localTorusGridMultipleCountMean, localSubdivisionFinset, Finset.sum_map] using h
  exact (mul_le_mul_of_nonneg_left hh (s.weight_nonneg i)).trans_eq (mul_left_comm _ _ _)

theorem FockSpectralTrial.localNumberTailMean_le_subdivision {L : SideLength} {v : Interaction}
    (s : FockSpectralTrial L v) (a : Fin 3 → ℝ) {l : ℝ} (hl : 0 < l) (p : ℕ)
    {M : ℕ} (hM : 2 * p ^ 3 ≤ M) :
    s.localNumberTailMean (localTorusPositionLift L ⁻¹' localHalfOpenCube a (l * p)) M ≤
      2 * s.localGridMultipleCountMean a l (localSubdivisionFinset p) := by
  let Q := localTorusPositionLift L ⁻¹' localHalfOpenCube a (l * p)
  have hQ : MeasurableSet Q := (measurePreserving_localTorusPositionLift L).measurable
    (measurableSet_localHalfOpenCube _ _)
  have hS := (s.localGridMultipleCountMean_hasSum a l (localSubdivisionFinset p)).mul_left 2
  rw [← hS.tsum_eq, ← (s.localNumberTailMean_hasSum hQ M).tsum_eq]
  refine (s.localNumberTailMean_hasSum hQ M).summable.tsum_le_tsum (fun n ↦ ?_) hS.summable
  by_cases hn : 0 < s.numberWeight n
  · simp only [FockSpectralTrial.weightedSectorObservable, dite_eq_left hn]
    have h := (s.sector n hn).localNumberTailMean_le_subdivision a hl p hM
    exact (mul_le_mul_of_nonneg_left h hn.le).trans_eq (mul_left_comm _ _ _)
  · simp only [FockSpectralTrial.weightedSectorObservable, dite_eq_right hn, mul_zero, le_rfl]

theorem SectorSpectralTrial.localGridMultipleCountMean_eq_sum_cells {b : Box} {v : Interaction}
    (s : SectorSpectralTrial b v) (a : Fin 3 → ℝ) (l : ℝ) (I : Finset (Fin 3 → ℤ)) :
    s.localGridMultipleCountMean a l I =
      ∑ k ∈ I, s.localGridMultipleCountMean (localGridOrigin a l k) l {0} := by
  let F (k : Fin 3 → ℤ) (i : s.Index) := s.weight i * localTorusGridMultipleCountMean b
    (localGridOrigin a l k) l {0} (formEmbedding b v (s.state i)).val
  have hS (k : Fin 3 → ℤ) := (s.localGridMultipleCountMean_hasSum (localGridOrigin a l k) l {0}).1
  calc
    _ = ∑' i, ∑ k ∈ I, F k i := by
      unfold SectorSpectralTrial.localGridMultipleCountMean
      refine tsum_congr (fun i ↦ ?_)
      simp only [F, localTorusGridMultipleCountMean, Finset.sum_singleton, Finset.mul_sum]
      have hOrigin (k : Fin 3 → ℤ) : localGridOrigin (localGridOrigin a l k) l 0 = localGridOrigin a l k := by
        funext j
        simp [localGridOrigin]
      simp_rw [hOrigin]
    _ = ∑ k ∈ I, ∑' i, F k i := Summable.tsum_finsetSum (fun k _ ↦ (hS k).summable)
    _ = _ := Finset.sum_congr rfl (fun k _ ↦ (hS k).tsum_eq)

theorem FockSpectralTrial.localGridMultipleCountMean_eq_sum_cells {L : SideLength} {v : Interaction}
    (s : FockSpectralTrial L v) (a : Fin 3 → ℝ) (l : ℝ) (I : Finset (Fin 3 → ℤ)) :
    s.localGridMultipleCountMean a l I =
      ∑ k ∈ I, s.localGridMultipleCountMean (localGridOrigin a l k) l {0} := by
  let F (k : Fin 3 → ℤ) := s.weightedSectorObservable (fun _ t ↦ t.localGridMultipleCountMean (localGridOrigin a l k) l {0})
  have hS (k : Fin 3 → ℤ) := s.localGridMultipleCountMean_hasSum (localGridOrigin a l k) l {0}
  calc
    _ = ∑' n, ∑ k ∈ I, F k n := by
      unfold FockSpectralTrial.localGridMultipleCountMean
      refine tsum_congr (fun n ↦ ?_)
      by_cases hn : 0 < s.numberWeight n
      · simp only [F, FockSpectralTrial.weightedSectorObservable, dite_eq_left hn]
        rw [(s.sector n hn).localGridMultipleCountMean_eq_sum_cells a l I, Finset.mul_sum]
      · simp only [F, FockSpectralTrial.weightedSectorObservable, dite_eq_right hn, Finset.sum_const_zero]
    _ = ∑ k ∈ I, ∑' n, F k n := Summable.tsum_finsetSum (fun k _ ↦ (hS k).summable)
    _ = _ := Finset.sum_congr rfl (fun k _ ↦ (hS k).tsum_eq)

/-- The cell-translation consequence of invariance of the Fock position law. -/
def FockSpectralTrial.translationInvariantCellCounts {L : SideLength} {v : Interaction}
    (s : FockSpectralTrial L v) : Prop :=
  ∀ (a b : Fin 3 → ℝ) (l : ℝ), localHalfOpenCube a l ⊆ localHalfOpenCube 0 L.val →
    localHalfOpenCube b l ⊆ localHalfOpenCube 0 L.val →
    s.localGridMultipleCountMean a l {0} = s.localGridMultipleCountMean b l {0}

/-- For translation-invariant cell counts, the local tail is bounded by twice the local-to-grid
volume ratio times the global spectral multiple count. -/
theorem FockSpectralTrial.localNumberTailMean_le_globalGrid {L : SideLength} {v : Interaction}
    (s : FockSpectralTrial L v) (hInv : s.translationInvariantCellCounts)
    (a base : Fin 3 → ℝ) {l : ℝ} (hl : 0 < l) (p m : ℕ) [NeZero m]
    (hLocal : localHalfOpenCube a (l * p) ⊆ localHalfOpenCube 0 L.val)
    (hGlobal : ∀ k : Fin 3 → Fin m, localHalfOpenCube (localGridOrigin base l (localSubdivisionIndex m k)) l ⊆
      localHalfOpenCube 0 L.val) {M : ℕ} (hM : 2 * p ^ 3 ≤ M) :
    s.localNumberTailMean (localTorusPositionLift L ⁻¹' localHalfOpenCube a (l * p)) M ≤
      (2 * (p : ℝ) ^ 3 / (m : ℝ) ^ 3) * s.localGridMultipleCountMean base l (localSubdivisionFinset m) := by
  let C (k : Fin 3 → Fin p) := localGridOrigin a l (localSubdivisionIndex p k)
  let D (k : Fin 3 → Fin m) := localGridOrigin base l (localSubdivisionIndex m k)
  have hC (k) : localHalfOpenCube (C k) l ⊆ localHalfOpenCube 0 L.val := by
    intro x hx
    apply hLocal
    rw [← iUnion_localHalfOpenCube_subdivision a hl p]
    exact Set.mem_iUnion.2 ⟨k, hx⟩
  let W (x : Fin 3 → ℝ) := s.localGridMultipleCountMean x l {0}
  let G := s.localGridMultipleCountMean base l (localSubdivisionFinset m)
  have hG : G = ∑ k, W (D k) := by
    change s.localGridMultipleCountMean base l (localSubdivisionFinset m) = _
    rw [s.localGridMultipleCountMean_eq_sum_cells, localSubdivisionFinset, Finset.sum_map]
  have hCard (n : ℕ) : Fintype.card (Fin 3 → Fin n) = n ^ 3 := by simp
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  have hRatio (k : Fin 3 → Fin p) : W (C k) = G / (m : ℝ) ^ 3 := by
    apply (eq_div_iff ((pow_pos hm 3).ne')).2
    rw [hG]
    have hEqual (r : Fin 3 → Fin m) : W (D r) = W (C k) := (hInv (C k) (D r) l (hC k) (hGlobal r)).symm
    simp only [hEqual, Finset.sum_const, Finset.card_univ, hCard, nsmul_eq_mul, Nat.cast_pow, mul_comm]
  refine (s.localNumberTailMean_le_subdivision a hl p hM).trans_eq ?_
  rw [s.localGridMultipleCountMean_eq_sum_cells, localSubdivisionFinset, Finset.sum_map]
  change 2 * (∑ k, W (C k)) = (2 * (p : ℝ) ^ 3 / (m : ℝ) ^ 3) * G
  simp only [hRatio, Finset.sum_const, Finset.card_univ, hCard, nsmul_eq_mul, Nat.cast_pow]
  ring

theorem FockSpectralTrial.localNumberTailMean_le_of_gridDensity {L : SideLength} {v : Interaction}
    (s : FockSpectralTrial L v) (hInv : s.translationInvariantCellCounts)
    (a base : Fin 3 → ℝ) {l : ℝ} (hl : 0 < l) (p m : ℕ) [NeZero m]
    (hLocal : localHalfOpenCube a (l * p) ⊆ localHalfOpenCube 0 L.val)
    (hGlobal : ∀ k : Fin 3 → Fin m, localHalfOpenCube (localGridOrigin base l (localSubdivisionIndex m k)) l ⊆
      localHalfOpenCube 0 L.val) (hSize : L.val ≤ 2 * l * (m : ℝ))
    {E : ℝ} (hE : 0 ≤ E) (hDensity : s.localGridMultipleCountMean base l (localSubdivisionFinset m) ≤ E * L.val ^ 3)
    {M : ℕ} (hM : 2 * p ^ 3 ≤ M) :
    s.localNumberTailMean (localTorusPositionLift L ⁻¹' localHalfOpenCube a (l * p)) M ≤ 16 * E * (l * p) ^ 3 := by
  refine (s.localNumberTailMean_le_globalGrid hInv a base hl p m hLocal hGlobal hM).trans ?_
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  refine (mul_le_mul_of_nonneg_left hDensity (by positivity)).trans ?_
  have hSize' : L.val ^ 3 ≤ (2 * l * (m : ℝ)) ^ 3 := pow_le_pow_left₀ L.property.le hSize _
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSize' hE) (by positivity)).trans_eq ?_
  field_simp [hm.ne']
  ring

/-- In a sequence of translation-invariant Fock laws, an asymptotic `l²` density bound
at every fixed mesh makes the local number tail uniform across the sequence. -/
theorem exists_uniform_fock_localNumberTailMean_of_gridDensity
    (L : ℕ → SideLength) (v : ℕ → Interaction) (s : ∀ n, FockSpectralTrial (L n) (v n))
    (hInv : ∀ n, (s n).translationInvariantCellCounts) (a : Fin 3 → ℝ) {A : ℝ} (hA : 0 < A)
    (hLocal : ∀ᶠ n in atTop, localHalfOpenCube a A ⊆ localHalfOpenCube 0 (L n).val)
    {C : ℝ} (hC : 0 ≤ C)
    (hDensity : ∀ l > 0, l < 1 → ∀ᶠ n in atTop, ∃ (base : Fin 3 → ℝ) (m : ℕ),
      0 < m ∧ (L n).val ≤ 2 * l * (m : ℝ) ∧
      (∀ k : Fin 3 → Fin m, localHalfOpenCube (localGridOrigin base l (localSubdivisionIndex m k)) l ⊆
        localHalfOpenCube 0 (L n).val) ∧
      (s n).localGridMultipleCountMean base l (localSubdivisionFinset m) ≤ (C * l ^ 2) * (L n).val ^ 3) :
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ n,
      (s n).localNumberTailMean (localTorusPositionLift (L n) ⁻¹' localHalfOpenCube a A) M < ε := by
  let Q (n : ℕ) := localTorusPositionLift (L n) ⁻¹' localHalfOpenCube a A
  have hQ (n : ℕ) : MeasurableSet (Q n) :=
    (measurePreserving_localTorusPositionLift (L n)).measurable (measurableSet_localHalfOpenCube _ _)
  obtain ⟨p₀, hp₀⟩ := exists_nat_gt A
  let p (j : ℕ) := j + p₀
  have hp (j : ℕ) : A < (p j : ℝ) := hp₀.trans_le (by exact_mod_cast (show p₀ ≤ p j by dsimp [p]; omega))
  let l (j : ℕ) := A / (p j : ℝ)
  have hl (j : ℕ) : 0 < l j := div_pos hA (hA.trans (hp j))
  have hl₁ (j : ℕ) : l j < 1 := (div_lt_one (hA.trans (hp j))).2 (hp j)
  have hzero : Tendsto l atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat A).comp (tendsto_add_atTop_nat p₀)
  let bound (j : ℕ) := 16 * (C * l j ^ 2) * A ^ 3
  have hBound : Tendsto bound atTop (𝓝 0) := by
    simpa [bound] using (((tendsto_const_nhds (x := (16 : ℝ))).mul
      ((tendsto_const_nhds (x := C)).mul (hzero.pow 2))).mul (tendsto_const_nhds (x := A ^ 3)))
  refine exists_uniform_fock_localNumberTailMean_lt_of_mesh L v s Q hQ (fun j ↦ 2 * (p j) ^ 3) bound hBound (fun j ↦ ?_)
  have hSide : l j * (p j : ℝ) = A := div_mul_cancel₀ _ (hA.trans (hp j)).ne'
  filter_upwards [hLocal, hDensity (l j) (hl j) (hl₁ j)] with n hn h
  obtain ⟨base, m, hm, hSize, hGrid, hCount⟩ := h
  let _ : NeZero m := ⟨hm.ne'⟩
  have hh := (s n).localNumberTailMean_le_of_gridDensity (hInv n) a base (hl j) (p j) m
    (hSide.symm ▸ hn) hGrid hSize (mul_nonneg hC (sq_nonneg _)) hCount (M := 2 * (p j) ^ 3) le_rfl
  simpa only [hSide] using hh

end
end BoseEinstein
