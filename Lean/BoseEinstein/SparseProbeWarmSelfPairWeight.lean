import BoseEinstein.SparseProbeWarmSelfPairSum

/-! The Gaussian weights of all actual simultaneous warm slot pairs. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open Finset MarkedSegment

open private sparseRootArmIndex from BoseEinstein.SparseProbeWholePeriodDirect
open private sparseWarmPieceSlot SparseWarmPiece from BoseEinstein.SparseProbeWarmSelfContactUnion
open private sparseRootArmIndex_different_phase from BoseEinstein.SparseProbeWarmCrossArmPhysicalBound
open private sparseWarmSameArmPairGap_mem from BoseEinstein.SparseProbeWarmSelfPairSum
open private sparseWholePeriodPairDepth from BoseEinstein.SparseProbeWholePeriodSelfSum

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

/-- Positive Gaussian residual variance in units of the inverse arm
length, for each actual pair of simultaneous live pieces. -/
def sparseWarmPairHeat (p q : SparseWarmPiece s) : ℝ :=
  let i := p.2.cast s.pieceCount
  let j := q.2.cast s.pieceCount
  if p.1 = q.1 then sparseWholePeriodDifferenceHeat k (sparseWarmSameArmPairGap (i, j))
  else (sparseWholePeriodPairDepth (i, j) : ℝ) / 4

theorem sparseWarmPairHeat_comm (p q : SparseWarmPiece s) :
    s.sparseWarmPairHeat p q = s.sparseWarmPairHeat q p := by
  simp [sparseWarmPairHeat, sparseWarmSameArmPairGap, sparseWholePeriodPairDepth,
    eq_comm, max_comm, min_comm, add_comm]

private theorem sparseWarmSameArmPairs_of_phase [Subsingleton s.Active] (root : s.Active) (d : Fin 2)
    (i j : Fin (s.lengths.length + 1)) (hp : (sparseWarmPieceSlot s root (d, i)).1 =
      (sparseWarmPieceSlot s root (d, j)).1) (hij : i ≠ j) :
    (i.cast s.pieceCount, j.cast s.pieceCount) ∈ sparseWarmSameArmPairs k := by
  have h := s.sparseWholePeriod_sameArm_phase_parity (sparseRootArmIndex s root d) i j hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, fun g ↦
    hij (Fin.ext (congrArg (fun x : Fin (halfPieces k) ↦ x.val) g))⟩

private theorem sparseWarmCrossDepth_pos_of_phase [Subsingleton s.Active] (root : s.Active) {d e : Fin 2}
    (hde : d ≠ e) (i j : Fin (s.lengths.length + 1)) (hp : (sparseWarmPieceSlot s root (d, i)).1 =
      (sparseWarmPieceSlot s root (e, j)).1) : 0 < sparseWholePeriodPairDepth (i.cast s.pieceCount, j.cast s.pieceCount) := by
  have h := s.sparseWholePeriod_crossArm_interior _ _ (sparseRootArmIndex_different_phase s root hde) i j hp
  change 0 < min i.val (halfPieces k - 1 - i.val) + min j.val (halfPieces k - 1 - j.val)
  omega

/-- The correct whole-period heat is strictly positive on each physical
simultaneous pair of different slots. -/
theorem sparseWarmPairHeat_pos [Subsingleton s.Active] (root : s.Active) (p q : SparseWarmPiece s)
    (hPhase : (sparseWarmPieceSlot s root p).1 = (sparseWarmPieceSlot s root q).1) (hpq : p ≠ q) :
    0 < s.sparseWarmPairHeat p q := by
  rcases p with ⟨d, i⟩
  rcases q with ⟨e, j⟩
  by_cases hde : d = e
  · subst e
    have hij : i ≠ j := fun h ↦ hpq (Prod.ext rfl h)
    have h := sparseWarmSameArmPairGap_mem (s.sparseWarmSameArmPairs_of_phase root d i j hPhase hij)
    obtain ⟨hg, hg'⟩ := mem_Icc.mp h
    have hMin : 0 < min (sparseWarmSameArmPairGap (i.cast s.pieceCount, j.cast s.pieceCount))
        (k + 1 - sparseWarmSameArmPairGap (i.cast s.pieceCount, j.cast s.pieceCount)) :=
      lt_min (by omega) (by omega)
    unfold sparseWarmPairHeat
    simp only [ite_true]
    exact (div_pos (Nat.cast_pos.mpr hMin) (by norm_num : 0 < (4 : ℝ))).trans_le
      (sparseWholePeriodDifferenceHeat_ge _ _ hg hg')
  · unfold sparseWarmPairHeat
    simp only [hde, ite_false]
    exact div_pos (Nat.cast_pos.mpr (s.sparseWarmCrossDepth_pos_of_phase root hde i j hPhase)) (by norm_num)

/-- The inverse-variance weights over all actual distinct equal-phase
slot pairs are linear in the number of periods. -/
theorem exists_sparseWarmPhysicalPairWeightSum_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)
      [Subsingleton s.Active] (root : s.Active),
      (∑ p : SparseWarmPiece s, ∑ q : SparseWarmPiece s,
        if (sparseWarmPieceSlot s root p).1 = (sparseWarmPieceSlot s root q).1 ∧ p ≠ q
        then (s.sparseWarmPairHeat p q) ^ (-(3 / 2 : ℝ)) else 0) ≤ C * ((k : ℝ) + 1) := by
  classical
  obtain ⟨C, hC, hSame⟩ := exists_sparseWarmSameArmPairSum_le
  refine ⟨4 * (C + 128), by positivity, ?_⟩
  intro b k s _ root
  let N := s.lengths.length + 1
  let F : Fin N ≃ Fin (halfPieces k) := finCongr s.pieceCount
  let W (p q : SparseWarmPiece s) := if (sparseWarmPieceSlot s root p).1 =
      (sparseWarmPieceSlot s root q).1 ∧ p ≠ q then (s.sparseWarmPairHeat p q) ^ (-(3 / 2 : ℝ)) else 0
  have hSum (d e : Fin 2) :
      (∑ i : Fin N, ∑ j : Fin N, W (d, i) (e, j)) ≤ (C + 128) * ((k : ℝ) + 1) := by
    let P (p : Fin N × Fin N) := W (d, p.1) (e, p.2)
    rw [show (∑ i : Fin N, ∑ j : Fin N, W (d, i) (e, j)) = ∑ p, P p from (Fintype.sum_prod_type P).symm]
    by_cases hde : d = e
    · subst e
      let G (p : Fin (halfPieces k) × Fin (halfPieces k)) :=
        if p ∈ sparseWarmSameArmPairs k then
          sparseWholePeriodDifferenceHeat k (sparseWarmSameArmPairGap p) ^ (-(3 / 2 : ℝ)) else 0
      calc
        _ ≤ ∑ p : Fin N × Fin N, G ((F.prodCongr F) p) := by
          refine Finset.sum_le_sum fun ⟨i, j⟩ _ ↦ ?_
          change W (d, i) (d, j) ≤ G (F i, F j)
          by_cases h : (sparseWarmPieceSlot s root (d, i)).1 = (sparseWarmPieceSlot s root (d, j)).1 ∧
              (d, i) ≠ (d, j)
          · have hij : i ≠ j := fun h' ↦ h.2 (Prod.ext rfl h')
            have hP : (F i, F j) ∈ sparseWarmSameArmPairs k :=
              s.sparseWarmSameArmPairs_of_phase root d i j h.1 hij
            unfold W G sparseWarmPairHeat
            rw [ite_eq_left h]
            simp only [ite_true]
            rw [ite_eq_left hP]
            exact le_rfl
          · unfold W
            rw [ite_eq_right h]
            unfold G
            split
            · rename_i hP
              have hg := sparseWarmSameArmPairGap_mem hP
              have h := sparseWholePeriodDifferenceHeat_ge k _ (mem_Icc.mp hg).1 (mem_Icc.mp hg).2
              exact Real.rpow_nonneg ((div_nonneg (Nat.cast_nonneg _) (by norm_num)).trans h) _
            · exact le_rfl
        _ = ∑ p ∈ sparseWarmSameArmPairs k,
            sparseWholePeriodDifferenceHeat k (sparseWarmSameArmPairGap p) ^ (-(3 / 2 : ℝ)) := by
          rw [Fintype.sum_equiv (F.prodCongr F) _ G (fun _ ↦ rfl)]
          unfold G sparseWarmSameArmPairs
          rw [Finset.sum_filter]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        _ ≤ _ := (hSame k).trans (mul_le_mul_of_nonneg_right (by linarith only) (by positivity))
    · let G (p : Fin (halfPieces k) × Fin (halfPieces k)) :=
        if 0 < sparseWholePeriodPairDepth p then
          (8 : ℝ) * (sparseWholePeriodPairDepth p : ℝ) ^ (-(3 / 2 : ℝ)) else 0
      calc
        _ ≤ ∑ p : Fin N × Fin N, G ((F.prodCongr F) p) := by
          refine Finset.sum_le_sum fun ⟨i, j⟩ _ ↦ ?_
          change W (d, i) (e, j) ≤ G (F i, F j)
          by_cases h : (sparseWarmPieceSlot s root (d, i)).1 = (sparseWarmPieceSlot s root (e, j)).1 ∧
              (d, i) ≠ (e, j)
          · have hP : 0 < sparseWholePeriodPairDepth (F i, F j) :=
              s.sparseWarmCrossDepth_pos_of_phase root hde i j h.1
            unfold W G sparseWarmPairHeat
            rw [ite_eq_left h]
            simp only [hde, ite_false]
            rw [ite_eq_left hP]
            rw [Real.div_rpow (Nat.cast_nonneg _) (by norm_num), div_eq_mul_inv,
              show (4 : ℝ) ^ (-(3 / 2 : ℝ)) = 1 / 8 by
                rw [Real.rpow_neg (by norm_num)]
                rw [show (3 / 2 : ℝ) = (1 / 2) * 3 by ring, Real.rpow_mul (by norm_num),
                  ← Real.sqrt_eq_rpow, show Real.sqrt 4 = 2 by norm_num, Real.rpow_ofNat]
                norm_num]
            ring_nf
            exact le_rfl
          · unfold W G
            rw [ite_eq_right h]
            split <;> positivity
        _ = 8 * ∑ p ∈ (Finset.univ : Finset (Fin (halfPieces k) × Fin (halfPieces k))).filter
            (fun p ↦ 0 < sparseWholePeriodPairDepth p), (sparseWholePeriodPairDepth p : ℝ) ^ (-(3 / 2 : ℝ)) := by
          rw [Fintype.sum_equiv (F.prodCongr F) _ G (fun _ ↦ rfl), Finset.mul_sum, Finset.sum_filter]
        _ ≤ 8 * (8 * (halfPieces k : ℝ)) := mul_le_mul_of_nonneg_left
          (sparseWholePeriod_crossArmDensitySum_le (halfPieces k)) (by norm_num)
        _ ≤ _ := by
          simp only [halfPieces, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
          nlinarith only [hC, Nat.cast_nonneg (α := ℝ) k, mul_nonneg hC (Nat.cast_nonneg (α := ℝ) k)]
  change (∑ p : Fin 2 × Fin N, ∑ q : Fin 2 × Fin N, W p q) ≤ _
  simp only [Fintype.sum_prod_type]
  have hOrder (d : Fin 2) :
      (∑ i : Fin N, ∑ e : Fin 2, ∑ j : Fin N, W (d, i) (e, j)) =
        ∑ e : Fin 2, ∑ i : Fin N, ∑ j : Fin N, W (d, i) (e, j) := Finset.sum_comm
  simp_rw [hOrder]
  refine (Finset.sum_le_sum fun d _ ↦ Finset.sum_le_sum fun e _ ↦ hSum d e).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  ring

end
end BoseEinstein.OpenArmWholePeriodStitch
