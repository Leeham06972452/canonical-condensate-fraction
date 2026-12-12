import BoseEinstein.IdealHigherMomentumMoments

/-!
# Logarithmic pressure cost of a low-momentum moment tilt
-/

namespace BoseEinstein

noncomputable section

def lowMomentumMoment (L : SideLength) (P : ℝ) (j : ℕ) (k : Mode) : ℝ :=
  if momentumNorm L k ≤ P then momentumNorm L k ^ (2 + 2 * j) else 0

def lowMomentumTiltCoefficient (P : ℝ) (j : ℕ) : ℝ :=
  rescaledKineticCoefficient / (2 * (1 + P ^ (2 * j)))

def reducedLowModeGap (L : SideLength) (β m P : ℝ) (j : ℕ) (k : Mode) : ℝ :=
  idealModeGap L β m k - β * (lowMomentumTiltCoefficient P j * lowMomentumMoment L P j k)

theorem lowMomentumMoment_nonneg (L : SideLength) (P : ℝ) (j : ℕ) (k : Mode) :
    0 ≤ lowMomentumMoment L P j k := by
  unfold lowMomentumMoment
  split
  · exact pow_nonneg (by unfold momentumNorm; positivity) _
  · exact le_rfl

theorem lowMomentumTiltCoefficient_pos {P : ℝ} (hP : 0 ≤ P) (j : ℕ) :
    0 < lowMomentumTiltCoefficient P j :=
  div_pos rescaledKineticCoefficient_pos (mul_pos (by norm_num)
    (add_pos_of_pos_of_nonneg zero_lt_one (pow_nonneg hP _)))

theorem lowMomentumTilt_le_half_kinetic (L : SideLength) {P : ℝ} (hP : 0 ≤ P) (j : ℕ) (k : Mode) :
    lowMomentumTiltCoefficient P j * lowMomentumMoment L P j k ≤
      rescaledKineticCoefficient / 2 * momentumNorm L k ^ 2 := by
  let x := momentumNorm L k
  have hx : 0 ≤ x := by unfold x momentumNorm; positivity
  unfold lowMomentumMoment
  split
  · rename_i h
    have hPow : x ^ (2 * j) ≤ P ^ (2 * j) := pow_le_pow_left₀ hx h _
    have hD : 0 < 1 + P ^ (2 * j) := add_pos_of_pos_of_nonneg zero_lt_one (pow_nonneg hP _)
    have hR : x ^ (2 * j) / (1 + P ^ (2 * j)) ≤ 1 :=
      (div_le_one hD).2 (hPow.trans (le_add_of_nonneg_left zero_le_one))
    change lowMomentumTiltCoefficient P j * x ^ (2 + 2 * j) ≤ rescaledKineticCoefficient / 2 * x ^ 2
    calc
      _ = (rescaledKineticCoefficient / 2 * x ^ 2) * (x ^ (2 * j) / (1 + P ^ (2 * j))) := by
        rw [pow_add]
        unfold lowMomentumTiltCoefficient
        field_simp [hD.ne']
      _ ≤ _ := mul_le_of_le_one_right (mul_nonneg (div_nonneg rescaledKineticCoefficient_pos.le (by norm_num))
        (sq_nonneg _)) hR
  · rw [mul_zero]
    exact mul_nonneg (div_nonneg rescaledKineticCoefficient_pos.le (by norm_num)) (sq_nonneg _)

set_option maxHeartbeats 1400000 in
/-- Subtracting the low-momentum moment tilt keeps a positive gap. Its
pressure cost is bounded by the ideal half-kinetic moment. -/
theorem exists_reducedLowModeGap_pressure_sub_bound {β₀ : ℝ} (hβ₀ : 0 < β₀) (j : ℕ) :
    ∃ C > (0 : ℝ), ∀ (L : SideLength) {β m P : ℝ}, 1 ≤ L.val → β₀ ≤ β → 0 < m → 0 ≤ P →
      0 ≤ idealDispersionLogPartition (reducedLowModeGap L β m P j) - massiveIdealLogPartition L β m ∧
        idealDispersionLogPartition (reducedLowModeGap L β m P j) - massiveIdealLogPartition L β m ≤
          β * lowMomentumTiltCoefficient P j * (C * L.val ^ 3) := by
  obtain ⟨C, hC, hMom⟩ := exists_idealHalfKineticBoseMoment_bound hβ₀ j
  refine ⟨C, hC, fun L {β m P} hL hβ hm hP ↦ ?_⟩
  let a := lowMomentumTiltCoefficient P j
  let g := reducedLowModeGap L β m P j
  let f := idealModeGap L β m
  let h (k : Mode) := β * (rescaledKineticCoefficient / 2 * momentumNorm L k ^ 2 + m)
  let moment (k : Mode) := momentumNorm L k ^ (2 + 2 * j) * boseOccupation (h k)
  have ha := lowMomentumTiltCoefficient_pos hP j
  have hβ' := hβ₀.trans_le hβ
  have hh₀ (k : Mode) : 0 < h k := mul_pos hβ'
    (add_pos_of_nonneg_of_pos (mul_nonneg (div_nonneg rescaledKineticCoefficient_pos.le (by norm_num)) (sq_nonneg _)) hm)
  have hHalf (k : Mode) : h k ≤ g k := by
    have hh := mul_le_mul_of_nonneg_left (lowMomentumTilt_le_half_kinetic L hP j k) hβ'.le
    dsimp only [h, g, reducedLowModeGap, idealModeGap]
    linarith only [hh]
  have hFg (k : Mode) : g k ≤ f k :=
    sub_le_self _ (mul_nonneg hβ'.le (mul_nonneg ha.le (lowMomentumMoment_nonneg L P j k)))
  let q := β * (rescaledKineticCoefficient / 2)
  have hq : 0 < q := mul_pos hβ' (div_pos rescaledKineticCoefficient_pos (by norm_num))
  let T : Temperature := ⟨q⁻¹, inv_pos.2 hq⟩
  have hW (k : Mode) : Real.exp (-g k) ≤ oneParticleBoltzmannWeight L T k := by
    unfold oneParticleBoltzmannWeight
    change Real.exp (-g k) ≤ Real.exp (-momentumNorm L k ^ 2 / q⁻¹)
    rw [div_inv_eq_mul]
    apply Real.exp_le_exp.2
    have hh := hHalf k
    dsimp only [h, q] at *
    linarith only [hh, mul_nonneg hβ'.le hm.le]
  have hS : Summable (fun k ↦ idealLogWeight (g k)) := summable_idealDispersionLogPartition
    ((summable_oneParticleBoltzmannWeight L T).of_nonneg_of_le (fun _ ↦ Real.exp_nonneg _) hW)
  have hS' : Summable (fun k ↦ idealLogWeight (f k)) :=
    summable_idealDispersionLogPartition (summable_massiveIdealModeWeight L hβ' m)
  have hPoint (k : Mode) :
      idealLogWeight (g k) - idealLogWeight (f k) ≤ β * a * moment k := by
    have hG := (idealLogWeight_gap_difference_bounds ((hh₀ k).trans_le (hHalf k)) (hFg k)).2
    have hB : boseOccupation (g k) ≤ boseOccupation (h k) :=
      inv_anti₀ (sub_pos.2 (Real.one_lt_exp_iff.2 (hh₀ k)))
        (sub_le_sub_right (Real.exp_le_exp.2 (hHalf k)) _)
    have hZ : 0 ≤ boseOccupation (h k) := inv_nonneg.2 (sub_nonneg.2 (Real.one_le_exp (hh₀ k).le))
    have hΔ : f k - g k = β * a * lowMomentumMoment L P j k := by
      dsimp only [f, g, a, reducedLowModeGap]
      ring
    have hMoment : lowMomentumMoment L P j k ≤ momentumNorm L k ^ (2 + 2 * j) := by
      unfold lowMomentumMoment
      split
      · exact le_rfl
      · exact pow_nonneg (by unfold momentumNorm; positivity) _
    refine hG.trans ?_
    rw [hΔ, mul_assoc]
    change (β * a) * (lowMomentumMoment L P j k * boseOccupation (g k)) ≤
      (β * a) * (momentumNorm L k ^ (2 + 2 * j) * boseOccupation (h k))
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hB (lowMomentumMoment_nonneg L P j k)).trans
      (mul_le_mul_of_nonneg_right hMoment hZ)) (mul_nonneg hβ'.le ha.le)
  have hLo : 0 ≤ (∑' k, idealLogWeight (g k)) - (∑' k, idealLogWeight (f k)) :=
    sub_nonneg.2 (hS'.tsum_le_tsum (fun k ↦ sub_nonneg.1
      (idealLogWeight_gap_difference_bounds ((hh₀ k).trans_le (hHalf k)) (hFg k)).1) hS)
  obtain ⟨hMS, hM⟩ := hMom L hL hβ hm
  have hM' : (∑' k, moment k) ≤ C * L.val ^ 3 := hM
  have hU := hasSum_le hPoint (hS.sub hS').hasSum ((show Summable moment from hMS).hasSum.mul_left (β * a))
  rw [hS.tsum_sub hS'] at hU
  rw [massiveIdealLogPartition_eq_dispersion]
  exact ⟨hLo, hU.trans (mul_le_mul_of_nonneg_left hM' (mul_nonneg hβ'.le ha.le))⟩

end
end BoseEinstein
