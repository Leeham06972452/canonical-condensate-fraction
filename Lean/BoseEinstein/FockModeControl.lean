import BoseEinstein.FockModeEntropy
import BoseEinstein.IdealLogCutoffPressure
import BoseEinstein.IdealLowMomentumPressure

/-!
# Momentum bounds from the massive ideal entropy defect
-/

namespace BoseEinstein

noncomputable section

/-- The high-momentum contribution to the rescaled kinetic energy. -/
def highMomentumKinetic (L : SideLength) (P : ℝ) (k : Mode) : ℝ :=
  if P < momentumNorm L k then rescaledKineticCoefficient * momentumNorm L k ^ 2 else 0

/-- Measured Fock expectation of a one-body observable. -/
def FockSpectralTrial.modeExpectation {L : SideLength} {v : Interaction}
    (s : FockSpectralTrial L v) (g : Mode → ℝ) : ℝ :=
  ∑' k, s.modeProbability k * occupationGapEnergy g k.2.counts

/-- The massive ideal entropy defect in energy units. -/
def FockSpectralTrial.massiveReferenceDefect {L : SideLength} {v : Interaction}
    (s : FockSpectralTrial L v) (β m : ℝ) : ℝ :=
  s.idealEntropyDefect (idealModeGap L β m) / β

theorem FockSpectralTrial.modeExpectation_const_mul {L : SideLength} {v : Interaction}
    (s : FockSpectralTrial L v) (a : ℝ) (g : Mode → ℝ) :
    s.modeExpectation (fun k ↦ a * g k) = a * s.modeExpectation g := by
  unfold FockSpectralTrial.modeExpectation
  simp_rw [occupationGapEnergy_const_mul, mul_left_comm (s.modeProbability _) a, tsum_mul_left]

private theorem idealModeGap_le_affine (L : SideLength) (β m : ℝ) (k : Mode) :
    idealModeGap L β m k ≤ (β * rescaledKineticCoefficient) * momentumNorm L k ^ 2 + β * m := by
  dsimp only [idealModeGap]
  exact le_of_eq (by ring)

private theorem reducedHighModeGap_sub_highKinetic (L : SideLength) (β m ε P : ℝ) (k : Mode) :
    idealModeGap L β m k - (β * (1 - ε)) * highMomentumKinetic L P k =
      reducedHighModeGap L β m ε P k := by
  unfold reducedHighModeGap highMomentumKinetic
  split
  · unfold idealModeGap
    ring
  · rw [mul_zero, sub_zero]

set_option maxHeartbeats 1350000 in
/-- The high kinetic expectation is controlled by the physical Fock
entropy defect. At the logarithmic cutoff the additional pressure term
is quadratic in the dilute parameter. -/
theorem exists_fock_highMomentumKinetic_le_defect {β₀ ε : ℝ}
    (hβ₀ : 0 < β₀) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ∃ C > (0 : ℝ), ∃ u₀ > (0 : ℝ), ∀ (L : SideLength) (v : Interaction)
      (s : FockSpectralTrial L v) {u β m : ℝ}, 1 ≤ L.val → 0 < u → u ≤ u₀ → β₀ ≤ β → 0 < m →
      Summable s.weightedSectorEnergy →
      (1 - ε) * s.modeExpectation (highMomentumKinetic L (-Real.log u)) ≤
        s.massiveReferenceDefect β m + C * u ^ 2 * L.val ^ 3 := by
  obtain ⟨C, hC, u₀, hu₀, hPr⟩ := exists_logCutoff_highMomentum_pressure_bound hβ₀ hε hε₁
  refine ⟨C / β₀, div_pos hC hβ₀, u₀, hu₀, fun L v s {u β m} hL hu hu' hβ hm hE ↦ ?_⟩
  let T : Temperature := ⟨1, zero_lt_one⟩
  let P := -Real.log u
  let g := idealModeGap L β m
  let δ (k : Mode) := (β * (1 - ε)) * highMomentumKinetic L P k
  let g' := reducedHighModeGap L β m ε P
  have hβ' := hβ₀.trans_le hβ
  have hΔ (k) : g k - δ k = g' k := reducedHighModeGap_sub_highKinetic L β m ε P k
  have hδ (k) : 0 ≤ δ k := by
    refine mul_nonneg (mul_nonneg hβ'.le (sub_nonneg.2 hε₁)) ?_
    unfold highMomentumKinetic
    split
    · exact mul_nonneg rescaledKineticCoefficient_pos.le (sq_nonneg _)
    · exact le_rfl
  have hL' (k) : β * (ε * rescaledKineticCoefficient * momentumNorm L k ^ 2 + m) ≤ g' k := by
    unfold g' reducedHighModeGap
    split
    · exact le_rfl
    · unfold idealModeGap
      apply mul_le_mul_of_nonneg_left _ hβ'.le
      refine add_le_add ?_ le_rfl
      rw [mul_assoc]
      exact mul_le_of_le_one_left (mul_nonneg rescaledKineticCoefficient_pos.le (sq_nonneg _)) hε₁
  have hPos (k) : 0 < g k - δ k := by
    rw [hΔ]
    exact (mul_pos hβ' (add_pos_of_nonneg_of_pos
      (mul_nonneg (mul_nonneg hε.le rescaledKineticCoefficient_pos.le) (sq_nonneg _)) hm)).trans_le (hL' k)
  have hS : Summable (fun k ↦ Real.exp (-(g k - δ k))) := by
    apply summable_exp_neg_of_quadratic_gap_bound L (mul_pos (mul_pos hβ' hε) rescaledKineticCoefficient_pos)
    intro k
    rw [hΔ]
    have h := hL' k
    nlinarith only [h, mul_nonneg hβ'.le hm.le]
  have h := (s.expectedRemovedGap_le_defect T hE g δ hδ hPos hS (idealModeGap_le_affine L β m)).2
  change s.modeExpectation δ ≤ _ at h
  rw [show s.modeExpectation δ = (β * (1 - ε)) * s.modeExpectation (highMomentumKinetic L P) from
    s.modeExpectation_const_mul _ _] at h
  simp_rw [hΔ] at h
  have hLog : idealDispersionLogPartition g' - idealDispersionLogPartition g ≤ C * u ^ 2 * L.val ^ 3 := by
    have hh := hPr L hL hu hu' hβ hm
    rw [massiveIdealLogPartition_eq_dispersion] at hh
    exact hh
  have hBound := (div_le_div_of_nonneg_right
    (h.trans (add_le_add le_rfl hLog)) hβ'.le)
  have hLhs : (β * (1 - ε) * s.modeExpectation (highMomentumKinetic L P)) / β =
      (1 - ε) * s.modeExpectation (highMomentumKinetic L P) := by field_simp [hβ'.ne']
  rw [hLhs, add_div] at hBound
  change _ ≤ s.massiveReferenceDefect β m + _
  refine hBound.trans (add_le_add le_rfl ?_)
  calc
    _ = (C / β) * u ^ 2 * L.val ^ 3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left hC.le hβ₀ hβ) (sq_nonneg _)) (pow_nonneg L.property.le _)

set_option maxHeartbeats 1350000 in
/-- A low-momentum moment of any positive even degree is bounded by
volume plus the physical Fock entropy defect times the inverse tilt. -/
theorem exists_fock_lowMomentumMoment_le_defect {β₀ : ℝ} (hβ₀ : 0 < β₀) (j : ℕ) :
    ∃ C > (0 : ℝ), ∀ (L : SideLength) (v : Interaction)
      (s : FockSpectralTrial L v) {β m P : ℝ}, 1 ≤ L.val → β₀ ≤ β → 0 < m → 0 ≤ P →
      Summable s.weightedSectorEnergy →
      s.modeExpectation (lowMomentumMoment L P j) ≤ C * L.val ^ 3 +
        (lowMomentumTiltCoefficient P j)⁻¹ * s.massiveReferenceDefect β m := by
  obtain ⟨C, hC, hPr⟩ := exists_reducedLowModeGap_pressure_sub_bound hβ₀ j
  refine ⟨C, hC, fun L v s {β m P} hL hβ hm hP hE ↦ ?_⟩
  let T : Temperature := ⟨1, zero_lt_one⟩
  let g := idealModeGap L β m
  let a := lowMomentumTiltCoefficient P j
  let δ (k : Mode) := (β * a) * lowMomentumMoment L P j k
  let g' := reducedLowModeGap L β m P j
  have ha : 0 < a := lowMomentumTiltCoefficient_pos hP j
  have hβ' := hβ₀.trans_le hβ
  have hδ (k) : 0 ≤ δ k := mul_nonneg (mul_nonneg hβ'.le ha.le) (lowMomentumMoment_nonneg L P j k)
  have hΔ (k) : g k - δ k = g' k := by
    dsimp only [g, δ, a, g', reducedLowModeGap]
    ring
  have hL' (k : Mode) : β * (rescaledKineticCoefficient / 2 * momentumNorm L k ^ 2 + m) ≤ g k - δ k := by
    have h := mul_le_mul_of_nonneg_left (lowMomentumTilt_le_half_kinetic L hP j k) hβ'.le
    dsimp only [g, δ, a, idealModeGap]
    linarith only [h]
  have hPos (k) : 0 < g k - δ k :=
    (mul_pos hβ' (add_pos_of_nonneg_of_pos
      (mul_nonneg (div_nonneg rescaledKineticCoefficient_pos.le (by norm_num)) (sq_nonneg _)) hm)).trans_le (hL' k)
  have hS : Summable (fun k ↦ Real.exp (-(g k - δ k))) := by
    apply summable_exp_neg_of_quadratic_gap_bound L
      (mul_pos hβ' (div_pos rescaledKineticCoefficient_pos (by norm_num : (0 : ℝ) < 2)))
    intro k
    nlinarith only [hL' k, mul_nonneg hβ'.le hm.le]
  have h := (s.expectedRemovedGap_le_defect T hE g δ hδ hPos hS (idealModeGap_le_affine L β m)).2
  change s.modeExpectation δ ≤ _ at h
  rw [show s.modeExpectation δ = (β * a) * s.modeExpectation (lowMomentumMoment L P j) from
    s.modeExpectation_const_mul _ _] at h
  simp_rw [hΔ] at h
  have hLog : idealDispersionLogPartition g' - idealDispersionLogPartition g ≤ β * a * (C * L.val ^ 3) := by
    have hh := (hPr L hL hβ hm hP).2
    rw [massiveIdealLogPartition_eq_dispersion] at hh
    exact hh
  have hBound := h.trans (add_le_add le_rfl hLog)
  change s.modeExpectation (lowMomentumMoment L P j) ≤
    C * L.val ^ 3 + a⁻¹ * (s.idealEntropyDefect g / β)
  have hDiv : s.modeExpectation (lowMomentumMoment L P j) ≤
      (s.idealEntropyDefect g + β * a * (C * L.val ^ 3)) / (β * a) :=
    (le_div_iff₀ (mul_pos hβ' ha)).2 (by rw [mul_comm]; exact hBound)
  exact hDiv.trans_eq (by field_simp [hβ'.ne', ha.ne']; ring)

end
end BoseEinstein
