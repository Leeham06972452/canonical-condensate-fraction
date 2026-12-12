import BoseEinstein.SparseProbeWarmSelfPairWeight

/-! A uniform quantitative self-contact bound for actual warm replants. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open Finset MeasureTheory Set MarkedSegment
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.GaussianPacking
open scoped ENNReal

open private sparseRootArmIndex from BoseEinstein.SparseProbeWholePeriodDirect
open private sparseWarmPieceSlot SparseWarmPiece from BoseEinstein.SparseProbeWarmSelfContactUnion
open private μ₃ from BoseEinstein.SparseProbeCrossArmBinContact
open private sparseProbe_crossArmEnvelope from BoseEinstein.SparseProbeCrossArmTorusLimit
open private sparseWholePeriodPairDepth from BoseEinstein.SparseProbeWholePeriodSelfSum

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

/-- Uniform winding tail for the same-arm and cross-arm comparisons. -/
def sparseWarmSelfWindingTail (L a H : ℝ) : ℝ≥0∞ :=
  (Measure.pi fun _ : Fin 3 ↦ Wiener.law) {ω | L / 2 < a * (H + 2 * ∑ j : Fin 3, ‖bridge (ω j)‖)} +
    (μ₃.prod μ₃) {ω | L / 2 < a * (H + sparseProbe_crossArmEnvelope ω)}

theorem tendsto_sparseWarmSelfWindingTail (a H : ℝ) :
    Filter.Tendsto (fun L ↦ sparseWarmSelfWindingTail L a H) Filter.atTop (nhds 0) := by
  simpa only [sparseWarmSelfWindingTail, add_zero] using
    (sparseProbe_tendsto_sameArmBinTorusTail H a).add (sparseProbe_tendsto_crossArmBinTorusTail H a)

private def sparseWarmBinScale (m : ℕ) : ℝ :=
  (Real.sqrt (1 / (m : ℝ)) * (Real.sqrt (2 * Real.pi))⁻¹) ^ 3

private theorem sparseWarmBinScale_mul_le {m : ℕ} (hm : 0 < m) :
    (m : ℝ) * sparseWarmBinScale m ≤ (Real.sqrt (m : ℝ))⁻¹ := by
  let g := Real.sqrt (m : ℝ)
  have hg : 0 < g := Real.sqrt_pos.2 (Nat.cast_pos.mpr hm)
  have hSq : g ^ 2 = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hPi : 1 ≤ Real.sqrt (2 * Real.pi) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith only [Real.pi_gt_three])
  have hInv : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hPi
  unfold sparseWarmBinScale
  rw [Real.sqrt_div (by norm_num : 0 ≤ (1 : ℝ)), Real.sqrt_one]
  change (m : ℝ) * (1 / g * (Real.sqrt (2 * Real.pi))⁻¹) ^ 3 ≤ g⁻¹
  calc
    _ ≤ (m : ℝ) * (1 / g * 1) ^ 3 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hInv (by positivity)) _) (Nat.cast_nonneg _)
    _ = _ := by rw [← hSq, mul_one]; field_simp

private theorem sparseWarm_binDensityScale_eq {m : ℕ} {n v : ℝ} (hm : 0 < m) (hn : 0 < n) (hv : 0 < v) :
    (Real.sqrt (1 / ((m : ℝ) * n)) * (Real.sqrt (2 * Real.pi * (v / n)))⁻¹) ^ 3 =
      sparseWarmBinScale m * v ^ (-(3 / 2 : ℝ)) := by
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hp : 0 < Real.sqrt (2 * Real.pi) := by positivity
  have hS (x : ℝ) (hx : 0 ≤ x) : ((Real.sqrt x)⁻¹) ^ 3 = x ^ (-(3 / 2 : ℝ)) := by
    rw [Real.rpow_neg hx, inv_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx]
    congr 2
    norm_num
  unfold sparseWarmBinScale
  rw [← hS v hv.le, show 1 / ((m : ℝ) * n) = (1 / (m : ℝ)) / n by rw [div_div],
    show 2 * Real.pi * (v / n) = (2 * Real.pi * v) / n by ring,
    Real.sqrt_div (by positivity : 0 ≤ 1 / (m : ℝ)), Real.sqrt_div (by positivity : 0 ≤ 2 * Real.pi * v),
    Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi)]
  field_simp [Real.sqrt_pos.2 hn, Real.sqrt_pos.2 hv, hp]

private theorem sparseWarmPairHeat_sameArm_eq [Subsingleton s.Active] (root : s.Active)
    (d : Fin 2) (i j : Fin (s.lengths.length + 1))
    (hOrder : if (sparseRootArmIndex s root d).2 then i.val < j.val else j.val < i.val) :
    s.sparseWarmPairHeat (d, i) (d, j) = sparseWholePeriodDifferenceHeat k
      (if (sparseRootArmIndex s root d).2 then (j.val - i.val) / 2 else (i.val - j.val) / 2) := by
  let a := sparseRootArmIndex s root d
  unfold sparseWarmPairHeat sparseWarmSameArmPairGap
  simp only [ite_true, Fin.val_cast]
  change sparseWholePeriodDifferenceHeat k ((max i.val j.val - min i.val j.val) / 2) =
    sparseWholePeriodDifferenceHeat k (if a.2 then (j.val - i.val) / 2 else (i.val - j.val) / 2)
  have h : if a.2 then i.val < j.val else j.val < i.val := hOrder
  cases ha : a.2
  · simp only [ha, Bool.false_eq_true, ite_false] at h ⊢
    rw [max_eq_left h.le, min_eq_right h.le]
  · simp only [ha, ite_true] at h ⊢
    rw [max_eq_right h.le, min_eq_left h.le]

set_option maxHeartbeats 2000000 in
/-- The actual warm self-contact probability has a linear arm-count
coefficient over the square root of the mesh count, plus a finite
multiple of the winding tail. -/
theorem exists_sparseWholePeriodDirectSelfBad_bound {R₀ : ℝ} (hR₀ : 0 ≤ R₀) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) [Subsingleton s.Active]
        (root : s.Active) (z : s.RootRemovedExposed root → Torus b.side) (ξ : s.ExteriorArray)
        (x : Torus b.side) (y : Fin 2 → Point),
      (∀ d, localTorusPositionProject b.side (y d) = x) →
      ∀ {H : ℝ}, 0 ≤ H →
        (∀ d, ‖localTorusPositionLift b.side (s.sparseWholePeriodAnchor root z (sparseRootArmIndex s root d).2) -
          y d‖ ≤ (H / 2) * Real.sqrt (2 * s.armDuration.val)) →
      ∀ {m : ℕ}, 4 ≤ m → ∀ {r : ℝ}, 0 ≤ r →
        r / Real.sqrt (2 * s.armDuration.val) + H * (1 / ((m : ℝ) * (halfPieces k : ℝ))) ≤
          R₀ * Real.sqrt (1 / ((m : ℝ) * (halfPieces k : ℝ))) →
      (Bridge.law.prod Bridge.law) {β | s.sparseWholePeriodDirectSample root z ξ
        (fun _ ↦ y 0) (fun _ ↦ y 1) (x, β) ∈ s.sparseWholePeriodSelfBad r} ≤
        ENNReal.ofReal (C * ((k : ℝ) + 1) / Real.sqrt (m : ℝ)) +
          ((m * (Fintype.card (SparseWarmPiece s)) ^ 2 : ℕ) : ℝ≥0∞) *
            sparseWarmSelfWindingTail b.side.val (Real.sqrt (2 * s.armDuration.val)) H := by
  obtain ⟨C₁, hC₁, hOne⟩ := exists_sparseWarmSameArmPhysicalBin_bound hR₀
  obtain ⟨C₂, hC₂, hTwo⟩ := exists_sparseWarmCrossArmPhysicalBin_bound hR₀
  obtain ⟨C₃, hC₃, hSum⟩ := exists_sparseWarmPhysicalPairWeightSum_le
  let D := C₁ + C₂
  have hD : 0 ≤ D := add_nonneg hC₁ hC₂
  refine ⟨D * C₃, by positivity, ?_⟩
  intro b k s _ root z ξ x y hRoot H hH hPins m hm r hr hR
  classical
  let P := SparseWarmPiece s
  let T := sparseWarmSelfWindingTail b.side.val (Real.sqrt (2 * s.armDuration.val)) H
  let A := D * sparseWarmBinScale m
  have hA : 0 ≤ A := by unfold A sparseWarmBinScale; positivity
  let weight (p q : P) := (s.sparseWarmPairHeat p q) ^ (-(3 / 2 : ℝ))
  let B (p q : P) := ENNReal.ofReal (A * weight p q) + T
  have hm₀ : 0 < m := by omega
  have hn : 0 < (halfPieces k : ℝ) := by unfold halfPieces; positivity
  have hmN : 1 < m * halfPieces k := by
    have h := Nat.mul_le_mul hm (show 1 ≤ halfPieces k by unfold halfPieces; omega)
    omega
  have hR₁ : r / Real.sqrt (2 * s.armDuration.val) ≤ R₀ * Real.sqrt (1 / ((m : ℝ) * (halfPieces k : ℝ))) :=
    (le_add_of_nonneg_right (by positivity : 0 ≤ H * (1 / ((m : ℝ) * (halfPieces k : ℝ))))).trans hR
  have hB (p q : P) (hPhase : (sparseWarmPieceSlot s root p).1 = (sparseWarmPieceSlot s root q).1)
      (hpq : p ≠ q) (j : Fin m) :
      (Bridge.law.prod Bridge.law) (s.sparseWarmBinHit root z y p q j r) ≤ B p q := by
    have hV := s.sparseWarmPairHeat_pos root p q hPhase hpq
    have hScale := sparseWarm_binDensityScale_eq hm₀ hn hV
    rcases p with ⟨d, i⟩
    rcases q with ⟨e, j'⟩
    by_cases hde : d = e
    · subst e
      have hij : i ≠ j' := fun h ↦ hpq (Prod.ext rfl h)
      let a := sparseRootArmIndex s root d
      have hPin : ‖y d - localTorusPositionLift b.side (s.sparseWholePeriodAnchor root z a.2)‖ ≤
          H * Real.sqrt (2 * s.armDuration.val) := by
        rw [norm_sub_rev]
        exact (hPins d).trans (mul_le_mul_of_nonneg_right (by linarith only [hH]) (Real.sqrt_nonneg _))
      have hAux (i j' : Fin (s.lengths.length + 1))
          (hPhase : (sparseWarmPieceSlot s root (d, i)).1 = (sparseWarmPieceSlot s root (d, j')).1)
          (hOrder : if a.2 then i.val < j'.val else j'.val < i.val) (hV : 0 < s.sparseWarmPairHeat (d, i) (d, j')) :
          (Bridge.law.prod Bridge.law) (s.sparseWarmBinHit root z y (d, i) (d, j') j r) ≤ B (d, i) (d, j') := by
        have h := hOne s root z y d hPin i j' hOrder hPhase j hm hr hR₁
        dsimp only at h
        rw [← s.sparseWarmPairHeat_sameArm_eq root d i j' hOrder, sparseWarm_binDensityScale_eq hm₀ hn hV] at h
        refine h.trans (add_le_add ?_ ?_)
        · apply ENNReal.ofReal_le_ofReal
          exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₂)
            (mul_nonneg (by unfold sparseWarmBinScale; positivity) (Real.rpow_nonneg hV.le _))).trans_eq (by
            unfold A D weight
            ring)
        · unfold T sparseWarmSelfWindingTail
          exact le_add_of_nonneg_right bot_le
      by_cases hOrder : if a.2 then i.val < j'.val else j'.val < i.val
      · exact hAux i j' hPhase hOrder hV
      · have hRev : if a.2 then j'.val < i.val else i.val < j'.val := by
          have hne : i.val ≠ j'.val := fun h ↦ hij (Fin.ext h)
          cases ha : a.2
          · simp only [ha, Bool.false_eq_true, ite_false] at hOrder ⊢
            omega
          · simp only [ha, ite_true] at hOrder ⊢
            omega
        rw [s.sparseWarmBinHit_comm root z y (d, i) (d, j') j r]
        have hSym := hAux j' i hPhase.symm hRev (by rwa [s.sparseWarmPairHeat_comm])
        unfold B weight at hSym ⊢
        simpa only [s.sparseWarmPairHeat_comm (d, j') (d, i)] using hSym
    · have hPins₂ := add_le_add (hPins d) (hPins e)
      have hEq : (H / 2) * Real.sqrt (2 * s.armDuration.val) + (H / 2) * Real.sqrt (2 * s.armDuration.val) =
          H * Real.sqrt (2 * s.armDuration.val) := by ring
      rw [hEq] at hPins₂
      have h := hTwo s root z y d e hde ((hRoot d).trans (hRoot e).symm) hPins₂ i j' hPhase j hmN hr hR
      dsimp only at h
      have hHeat : s.sparseWarmPairHeat (d, i) (e, j') / (halfPieces k : ℝ) =
          ((sparseWholePeriodPinDepth (i.cast s.pieceCount) : ℝ) +
            (sparseWholePeriodPinDepth (j'.cast s.pieceCount) : ℝ)) / (4 * (halfPieces k : ℝ)) := by
        unfold sparseWarmPairHeat sparseWholePeriodPairDepth
        simp only [hde, ite_false, Nat.cast_add, div_div]
      rw [← hHeat, hScale] at h
      refine h.trans (add_le_add ?_ ?_)
      · apply ENNReal.ofReal_le_ofReal
        exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₁)
          (mul_nonneg (by unfold sparseWarmBinScale; positivity) (Real.rpow_nonneg hV.le _))).trans_eq (by
          unfold A D weight
          ring)
      · unfold T sparseWarmSelfWindingTail
        exact le_add_of_nonneg_left bot_le
  refine (s.sparseWholePeriodDirectSelfBad_le_binSum root z ξ x y r hm₀ B hB).trans ?_
  let w (p q : P) := if (sparseWarmPieceSlot s root p).1 = (sparseWarmPieceSlot s root q).1 ∧ p ≠ q
    then weight p q else 0
  have hNonneg (p q : P) : 0 ≤ w p q := by
    unfold w weight
    split
    · rename_i h
      exact Real.rpow_nonneg (s.sparseWarmPairHeat_pos root p q h.1 h.2).le _
    · exact le_rfl
  have hSplit (p q : P) :
      (if (sparseWarmPieceSlot s root p).1 = (sparseWarmPieceSlot s root q).1 ∧ p ≠ q then B p q else 0)
        ≤ ENNReal.ofReal (A * w p q) + T := by
    unfold B w
    split
    · exact le_rfl
    · exact bot_le
  have hSum₀ : (∑ p : P, ∑ q : P, ENNReal.ofReal (A * w p q)) =
      ENNReal.ofReal (A * ∑ p : P, ∑ q : P, w p q) := by
    simp_rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg
      (fun p _ ↦ Finset.sum_nonneg fun q _ ↦ mul_nonneg hA (hNonneg p q))]
    exact Finset.sum_congr rfl fun p _ ↦
      (ENNReal.ofReal_sum_of_nonneg (fun q _ ↦ mul_nonneg hA (hNonneg p q))).symm
  calc
    _ ≤ (m : ℝ≥0∞) * ∑ p : P, ∑ q : P, (ENNReal.ofReal (A * w p q) + T) :=
      mul_le_mul' le_rfl (Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ hSplit p q)
    _ = (m : ℝ≥0∞) * ENNReal.ofReal (A * ∑ p : P, ∑ q : P, w p q) +
        ((m * (Fintype.card P) ^ 2 : ℕ) : ℝ≥0∞) * T := by
      simp only [Finset.sum_add_distrib, hSum₀, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_mul,
        mul_add, pow_two, mul_assoc]
    _ ≤ _ := by
      apply add_le_add _ le_rfl
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      have hMass : (∑ p : P, ∑ q : P, w p q) ≤ C₃ * ((k : ℝ) + 1) := hSum s root
      calc
        _ ≤ (m : ℝ) * (A * (C₃ * ((k : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMass hA) (Nat.cast_nonneg _)
        _ = ((m : ℝ) * sparseWarmBinScale m) * (D * C₃ * ((k : ℝ) + 1)) := by unfold A; ring
        _ ≤ (Real.sqrt (m : ℝ))⁻¹ * (D * C₃ * ((k : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right (sparseWarmBinScale_mul_le hm₀) (by positivity)
        _ = _ := by ring

end
end BoseEinstein.OpenArmWholePeriodStitch
