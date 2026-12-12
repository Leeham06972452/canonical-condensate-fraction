import BoseEinstein.LocalEquilibriumGlobalSupport

/-! The ideal reference defect controls multiple occupancy on the
auxiliary plateaus with the (uV/l) remainder used in the upper exchange. -/

namespace BoseEinstein

open MeasureTheory
open scoped BigOperators

open private cutoffTiltBound cutoffTiltBound_nonneg cutoffTilt_inv_mul_div_le
  from BoseEinstein.LocalEquilibriumGlobalSupport

noncomputable section

/-- The logarithmic momentum cutoff contributes a constant times the
ideal reference defect. The interaction term remains the local grid
pair energy, so it can be charged to the plateau saving. -/
theorem exists_localExchange_fockMultiple_bound
    (f : ℝ → ℝ) (hf : Measurable f) (hf₀ : ∀ r, 0 ≤ f r)
    {M R₀ : ℝ} (hM : ∀ r, ‖f r‖ ≤ M) (hSupp : ∀ r, R₀ < r → f r = 0)
    (hPos : 0 < ∫ x : Fin 3 → ℝ, f (positionDisplacementNorm x)) {β₀ : ℝ} (hβ₀ : 0 < β₀) :
    ∃ C u₀ : ℝ, 0 < C ∧ 0 < u₀ ∧
      ∀ (L : SideLength) (base : Fin 3 → ℝ) (I : Finset (Fin 3 → ℤ))
        {l u β m : ℝ}, 1 ≤ L.val → 0 < l → l ≤ 1 → 0 < u → u ≤ u₀ →
      u ≤ l ^ 2 → u * R₀ ≤ l / 2 → β₀ ≤ β → 0 < m →
      (∀ k ∈ I, localGridEnlargedCube (localGridOrigin base l k) l ⊆ localHalfOpenCube 0 L.val) →
      ∀ (v : Interaction), LocalTorusComparisonProfile v f u R₀ →
      ∀ s : FockSpectralTrial L v, Summable s.weightedSectorEnergy → 0 ≤ s.massiveReferenceDefect β m →
      (u / l ^ 3) * s.localGridMultipleCountMean base l I ≤ C *
        (s.localGridPairEnergyMean base l I + s.massiveReferenceDefect β m + (u / l) * L.val ^ 3) := by
  obtain ⟨A, B, C, D, D₀, D₁, D₂, u₀, hA, hB, hC, hD, hD₀, hD₁, hD₂, hu₀, hGrid⟩ :=
    exists_localTorusMultipleGrid_fockSpectral_defect_bound f hf hf₀ hM hSupp hPos hβ₀
  let G := cutoffTiltBound 0 + cutoffTiltBound 1 + cutoffTiltBound 2
  have hG : 0 ≤ G := add_nonneg (add_nonneg (cutoffTiltBound_nonneg 0) (cutoffTiltBound_nonneg 1))
    (cutoffTiltBound_nonneg 2)
  let W := 1 + A + B + C * G + B * D + C * (D₀ + D₁ + D₂)
  refine ⟨W, min u₀ 1, by dsimp only [W]; positivity, lt_min hu₀ zero_lt_one, ?_⟩
  intro L base I l u β m hL hl hl₁ hu hu' hul₂ hRad hβ hm hFit v hProfile s hEnergy hR
  let R := s.massiveReferenceDefect β m
  let U := s.localGridPairEnergyMean base l I
  let V := L.val ^ 3
  let q (j : ℕ) := (lowMomentumTiltCoefficient (-Real.log u) j)⁻¹
  have hV : 0 ≤ V := pow_nonneg L.property.le _
  have hU : 0 ≤ U := tsum_nonneg (s.weightedSectorObservable_nonneg
    (fun n hn ↦ ((s.sector n hn).localGridPairEnergyMean_hasSum base l I).2.1))
  change 0 ≤ R at hR
  have hu₁ := hu'.trans (min_le_right _ _)
  have hPow (n : ℕ) : l ^ n ≤ 1 := (pow_le_pow_left₀ hl.le hl₁ n).trans_eq (one_pow _)
  have hul : u ≤ l := hul₂.trans
    (by simpa only [pow_two, one_mul] using mul_le_mul_of_nonneg_right hl₁ hl.le)
  have hq (j : ℕ) : 0 ≤ q j := inv_nonneg.mpr
    (lowMomentumTiltCoefficient_pos (neg_nonneg.mpr (Real.log_nonpos hu.le hu₁)) j).le
  have hqBound : q 0 + l ^ 2 * q 1 + l ^ 4 * q 2 ≤ q 0 + q 1 + q 2 := by
    linarith only [mul_le_mul_of_nonneg_right (hPow 2) (hq 1), mul_le_mul_of_nonneg_right (hPow 4) (hq 2)]
  have hTilt : (u / l) * (q 0 + l ^ 2 * q 1 + l ^ 4 * q 2) ≤ G := calc
    _ ≤ (u / l) * (q 0 + q 1 + q 2) := mul_le_mul_of_nonneg_left hqBound (div_pos hu hl).le
    _ = q 0 * (u / l) + q 1 * (u / l) + q 2 * (u / l) := by ring
    _ ≤ G := add_le_add (add_le_add (cutoffTilt_inv_mul_div_le hu hu₁ hl hul₂ 0)
      (cutoffTilt_inv_mul_div_le hu hu₁ hl hul₂ 1)) (cutoffTilt_inv_mul_div_le hu hu₁ hl hul₂ 2)
  have hMom : D₀ + l ^ 2 * D₁ + l ^ 4 * D₂ ≤ D₀ + D₁ + D₂ := by
    linarith only [mul_le_mul_of_nonneg_right (hPow 2) hD₁.le, mul_le_mul_of_nonneg_right (hPow 4) hD₂.le]
  have hMomV := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hMom hV)
    (div_nonneg (mul_nonneg hC hu.le) hl.le)
  have hTiltR := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTilt hC) hR
  have hSq : u ^ 2 ≤ u / l := by
    apply (le_div_iff₀ hl).2
    have huSq : u ^ 2 ≤ u := by
      simpa only [pow_two, one_mul] using mul_le_mul_of_nonneg_right hu₁ hu.le
    calc
      _ ≤ u ^ 2 * 1 := mul_le_mul_of_nonneg_left hl₁ (sq_nonneg _)
      _ ≤ _ := by simpa only [mul_one] using huSq
  have hPressure := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hSq (mul_nonneg hB hD.le)) hV
  have hGrid' := hGrid L base I hL hl hu (hu'.trans (min_le_left _ _)) hul hRad hβ hm hFit v hProfile s hEnergy
  change (u / l ^ 3) * s.localGridMultipleCountMean base l I ≤ A * U + B * (R + D * u ^ 2 * V) +
    (C * u / l) * ((D₀ + l ^ 2 * D₁ + l ^ 4 * D₂) * V +
      (q 0 + l ^ 2 * q 1 + l ^ 4 * q 2) * R) at hGrid'
  have hCG := mul_nonneg hC hG
  have hBD := mul_nonneg hB hD.le
  have hCD : 0 ≤ C * (D₀ + D₁ + D₂) := by positivity
  have hAW : A ≤ W := by dsimp only [W]; linarith only [hB, hCG, hBD, hCD]
  have hBW : B + C * G ≤ W := by dsimp only [W]; linarith only [hA, hBD, hCD]
  have hCW : B * D + C * (D₀ + D₁ + D₂) ≤ W := by dsimp only [W]; linarith only [hA, hB, hCG]
  change (u / l ^ 3) * s.localGridMultipleCountMean base l I ≤ W * (U + R + (u / l) * V)
  have hReduced : (u / l ^ 3) * s.localGridMultipleCountMean base l I ≤
      A * U + (B + C * G) * R + (B * D + C * (D₀ + D₁ + D₂)) * ((u / l) * V) := by
    simp only [div_eq_mul_inv] at hGrid' hMomV hTiltR hPressure ⊢
    linarith only [hGrid', hMomV, hTiltR, hPressure]
  linarith only [hReduced, mul_le_mul_of_nonneg_right hAW hU,
    mul_le_mul_of_nonneg_right hBW hR, mul_le_mul_of_nonneg_right hCW (mul_nonneg (div_pos hu hl).le hV)]

/-- Sum the local auxiliary estimates and charge their pair energies to
the savings in the exchange free-energy balance. -/
theorem exchange_multiple_of_rough
    {I : Type*} (boxes : Finset I) (M U R V : I → ℝ)
    {u l E H n C D cap : ℝ} (hl : 0 < l) (hl₁ : l ≤ 1)
    (hH : 0 ≤ H) (hC : 0 ≤ C) (hD : 0 ≤ D) (hcap : 0 ≤ cap)
    (hBudget : 0 ≤ E + u * n)
    (hVolume : u * (∑ i ∈ boxes, V i) ≤ cap * H)
    (hLocal : ∀ i ∈ boxes, (u / l ^ 3) * M i ≤ C * (U i + R i + (u / l) * V i))
    (hRough : (∑ i ∈ boxes, (U i + R i)) ≤ D * (E + H + u * n)) :
    (u / l ^ 3) * (∑ i ∈ boxes, M i) ≤ C * (D + cap) * (E + H / l + u * n) := by
  have hScaledV : (u / l) * (∑ i ∈ boxes, V i) ≤ cap * (H / l) := by
    simpa only [mul_div_assoc, div_mul_eq_mul_div] using div_le_div_of_nonneg_right hVolume hl.le
  have hH' : H ≤ H / l := (le_div_iff₀ hl).2
    (by simpa only [mul_comm H, one_mul] using mul_le_mul_of_nonneg_right hl₁ hH)
  calc
    _ = ∑ i ∈ boxes, ((u / l ^ 3) * M i) := Finset.mul_sum boxes M _
    _ ≤ ∑ i ∈ boxes, (C * ((U i + R i) + (u / l) * V i)) := Finset.sum_le_sum hLocal
    _ = C * (∑ i ∈ boxes, (U i + R i)) + C * ((u / l) * ∑ i ∈ boxes, V i) := by
      simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    _ ≤ C * (D * (E + H + u * n)) + C * (cap * (H / l)) :=
      add_le_add (mul_le_mul_of_nonneg_left hRough hC) (mul_le_mul_of_nonneg_left hScaledV hC)
    _ ≤ C * (D + cap) * (E + H / l + u * n) := by
      have hD' : D * (E + H + u * n) ≤ D * (E + H / l + u * n) :=
        mul_le_mul_of_nonneg_left (by linarith only [hH']) hD
      have hcap' : cap * (H / l) ≤ cap * (E + H / l + u * n) := by
        exact mul_le_mul_of_nonneg_left (by linarith only [hBudget]) hcap
      linarith only [mul_le_mul_of_nonneg_left hD' hC, mul_le_mul_of_nonneg_left hcap' hC]

end
end BoseEinstein

