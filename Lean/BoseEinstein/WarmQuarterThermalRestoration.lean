import BoseEinstein.WarmQuarterThermalPressure
import BoseEinstein.CanonicalTerminalScaledCycleReturns

/-! The short-cycle floor and negative pressure on the same physical field. -/

namespace BoseEinstein

open Classical Filter MeasureTheory Set OAI.HardSphere
open scoped ENNReal Topology
open private canonicalTerminalCount_shortCycle_eq_sum from BoseEinstein.CanonicalTerminalShortCycleMean

noncomputable section

/-- The normalization defect for the actual probe and the ideal fixed-cycle reference. -/
def warmQuarterThermalNormalization (b : Box) (v : Interaction) (T : Temperature)
    (D : Set (Torus b.side)) (strength mass : ℝ) (n : ℕ) : ℝ :=
  Real.log (longProbe_idealMassivePartition b T mass (n + 1)).toReal +
    mass * b.particles - Real.log (interactionPartitionFunction b v T) +
    strength / T.val * ((b.particles : ℝ) * ((volume : Measure (Torus b.side)).real D / b.side.val ^ 3))

/-- The fixed cycle-length Poisson mean in the ideal massive comparison. -/
def warmQuarterThermalPoissonMean (b : Box) (T : Temperature) (mass : ℝ) (n : ℕ) : ℝ :=
  longProbe_freeCycleCoefficient b T (n + 1) * Real.exp (-(mass * (n + 1 : ℕ)))

/-- The exact zero-winding return density through the fixed thermal cutoff. -/
def warmQuarterThermalReturnDensity (b : Box) (T : Temperature) (P : ℕ) : ℝ :=
  ∑ n ∈ Finset.range P, euclideanCycleReturnWeight b T (n + 1) / b.volume

private theorem warmQuarter_activeCycleCosts (b : Box) (v : Interaction) (T : Temperature)
    {D : Set (Torus b.side)} (hD : MeasurableSet D) {strength mass μ δ : ℝ}
    (hs : 0 ≤ strength) (hm : 0 < mass) (hμ : 0 ≤ μ)
    (hδ : 0 < δ) (hδmax : δ ≤ 1 / 4) (hZ : 0 < interactionPartitionFunction b v T)
    (j : Fin (b.particles + 1)) (n : ℕ)
    (hActive : staticFieldMaxSectorRatio b v T (D.indicator 1) (-strength) μ =
      staticFieldSectorRatio b v T (D.indicator 1) (-strength) μ j)
    (hMass : mass * (n + 1 : ℕ) ≤ δ)
    (hPoisson : Real.exp (warmQuarterThermalNormalization b v T D strength mass n -
        (δ ^ 2 / 4) * warmQuarterThermalPoissonMean b T mass n) ≤ δ) :
    let Y := longProbe_fieldSectorPartition b v T D strength
    n + 1 ≤ j.val ∧ 1 - 3 * δ ≤ Y (j.val - (n + 1)) / Y j := by
  intro Y
  let norm := warmQuarterThermalNormalization b v T D strength mass n
  let mean := warmQuarterThermalPoissonMean b T mass n
  have hNorm₀ : 0 ≤ norm := add_nonneg (canonicalTerminalPoissonNormalization_nonneg b v T hm hZ _)
    (mul_nonneg (div_nonneg hs T.property.le) (mul_nonneg (Nat.cast_nonneg _)
      (div_nonneg measureReal_nonneg (pow_nonneg b.side.property.le _))))
  have hGap : norm - (δ ^ 2 / 4) * mean < 0 :=
    Real.exp_lt_one_iff.mp (hPoisson.trans_lt (hδmax.trans_lt (by norm_num)))
  have hMean : 0 < mean := pos_of_mul_pos_right (hNorm₀.trans_lt (sub_neg.mp hGap))
    (div_nonneg (sq_nonneg δ) (by norm_num))
  have hSmall : norm < mean := by
    have hε : δ ^ 2 / 4 ≤ 1 := by
      nlinarith only [hδmax, mul_nonneg hδ.le (sub_nonneg.mpr hδmax)]
    exact (sub_neg.mp hGap).trans_le (mul_le_of_le_one_left hMean.le hε)
  have hFit := warmQuarter_activeSector_cycleLength_le b v T hD hs hm hμ hZ j n hActive hSmall
  have hc := pos_of_mul_pos_left hMean (Real.exp_nonneg _)
  have hLower := warmQuarter_activeFieldPartitionRatio_ge b v T hD hs hm hμ hδ.le
    (hδmax.trans (by norm_num)) hZ j n hFit hc hActive
  change (1 - δ) * Real.exp (-(mass * (n + 1 : ℕ))) * (1 - Real.exp (norm - (δ ^ 2 / 4) * mean)) ≤
    Y (j.val - (n + 1)) / Y j at hLower
  have hDeficit := longProbe_partitionRatio_deficit_le (mul_nonneg hm.le (Nat.cast_nonneg _))
    hδ.le (hδmax.trans (by norm_num)) (Real.exp_nonneg _) hLower
  change Real.exp (norm - (δ ^ 2 / 4) * mean) ≤ δ at hPoisson
  exact ⟨hFit, by linarith only [hDeficit, hMass, hPoisson]⟩

set_option maxHeartbeats 2200000 in
/-- The active tilted sector restores the finite thermal return sum.
The field action and the local contact loss each cost at most δ.
The Poisson estimate costs at most 3δ, including the ideal mass
fugacity and the finite-volume concentration error. -/
theorem warmQuarter_activeShortFloor_of_insertions
    (b : Box) (v : Interaction) (T : Temperature)
    {D : Set (Torus b.side)} (hD : MeasurableSet D)
    {strength mass μ δ : ℝ} (hs : 0 ≤ strength) (hm : 0 < mass) (hμ : 0 ≤ μ)
    (hδ : 0 < δ) (hδmax : δ ≤ 1 / 4) (hZ : 0 < interactionPartitionFunction b v T)
    (j : Fin (b.particles + 1)) (P Q : ℕ) (hPQ : P ≤ Q)
    (hActive : staticFieldMaxSectorRatio b v T (D.indicator 1) (-strength) μ =
      staticFieldSectorRatio b v T (D.indicator 1) (-strength) μ j)
    (hField : strength * ((P : ℝ) * T.val⁻¹) ≤ δ) (hMass : mass * P ≤ δ)
    (hPoisson : ∀ n < P, Real.exp
      (warmQuarterThermalNormalization b v T D strength mass n -
        (δ ^ 2 / 4) * warmQuarterThermalPoissonMean b T mass n) ≤ δ)
    (hContact : ∀ n < P,
      warmQuarterCycleProposalLaw (b.withParticles j) v T D strength n
        (warmQuarterCycleInsertionLoss (b.withParticles j) v T D n) ≤
        ENNReal.ofReal (((volume : Measure (Torus b.side)).real D / b.volume) * δ)) :
    let B := b.withParticles j
    ((1 - δ) ^ 2 * (1 - 3 * δ) * warmQuarterThermalReturnDensity b T P) *
      (volume : Measure (Torus b.side)).real D ≤
      ∫ p, canonicalTerminalCount B D (fun i ↦ {σ | rootedCycleLength σ i ≤ Q}) p
        ∂canonicalStaticFieldTiltedLaw B v T (D.indicator 1) (-strength) := by
  intro B
  let V := (volume : Measure (Torus b.side)).real D
  let ν := canonicalStaticFieldTiltedLaw B v T (D.indicator 1) (-strength)
  let Y := longProbe_fieldSectorPartition b v T D strength
  have hP₀ : (0 : ℝ) ≤ 1 - δ := by linarith only [hδmax]
  have hRatio₀ : (0 : ℝ) ≤ 1 - 3 * δ := by linarith only [hδmax]
  have hCosts (n : ℕ) (hn : n < P) :
      n + 1 ≤ j.val ∧ 1 - 3 * δ ≤ Y (j.val - (n + 1)) / Y j :=
    warmQuarter_activeCycleCosts b v T hD hs hm hμ hδ hδmax hZ j n hActive
      ((mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.succ_le_of_lt hn) hm.le).trans hMass) (hPoisson n hn)
  have hFit : P ≤ B.particles := by
    by_contra! h
    exact (Nat.not_succ_le_self _) (hCosts B.particles h).1
  have hZB := wholePeriod_partition_pos_withParticles_le b v T hZ (Nat.le_of_lt_succ j.isLt)
  let _ := isProbabilityMeasure_canonicalLoopMeasure B v T hZB
  have hf : Measurable (D.indicator (1 : Torus B.side → ℝ)) := measurable_const.indicator hD
  have hF (x : Torus B.side) : |D.indicator (1 : Torus B.side → ℝ) x| ≤ 1 := by
    by_cases hx : x ∈ D <;> simp [hx]
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_staticFieldTiltedLaw _
    (measurable_canonicalStaticFieldOccupation B T hf) (abs_canonicalStaticFieldOccupation_le B T hF) _
  have hEach (n : ℕ) (hn : n ∈ Finset.range P) :
      ((1 - δ) ^ 2 * (1 - 3 * δ)) * (euclideanCycleReturnWeight b T (n + 1) / b.volume) * V ≤
        ∫ p, canonicalTerminalCount B D (fun i ↦ {σ | rootedCycleLength σ i = n + 1}) p ∂ν := by
    let k := n + 1
    have hnP := Finset.mem_range.mp hn
    obtain ⟨hnB, hR⟩ := hCosts n hnP
    have hBath := wholePeriod_partition_pos_withParticles_le B v T hZB (Nat.sub_le B.particles k)
    let accepted := (warmQuarterCycleProposalLaw B v T D strength n) (warmQuarterCycleInsertionEvent B v T D n)
    let q := Real.exp (-strength * ((k : ℝ) * T.val⁻¹))
    let d := euclideanCycleReturnWeight b T k
    have hAcc : (V / b.volume) * (1 - δ) ≤ accepted.toReal :=
      warmQuarterCycleInsertion_mass_ge_of_contactLoss B v T hD hD strength n hBath hδ.le (hContact n hnP)
    have hQ : 1 - δ ≤ q := by
      have htime : strength * ((k : ℝ) * T.val⁻¹) ≤ δ :=
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (by exact_mod_cast Nat.succ_le_of_lt hnP) (inv_nonneg.mpr T.property.le)) hs).trans hField
      have h := Real.add_one_le_exp (-strength * ((k : ℝ) * T.val⁻¹))
      dsimp only [q]
      linarith only [htime, h]
    have hd : 0 ≤ d := mul_nonneg b.volume_pos.le (pow_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) _)
    have hdEq : d = euclideanCycleReturnWeight B T k := rfl
    have hLower := warmQuarter_integral_tiltedTerminalCount_length_ge B v T hD hD hs n hnB hZB hBath
    have hY (m : ℕ) : longProbe_fieldSectorPartition B v T D strength m = Y m := rfl
    dsimp only at hLower
    rw [hY, hY] at hLower
    calc
      _ = (1 - δ) * d * (1 - 3 * δ) * ((V / b.volume) * (1 - δ)) := by dsimp only [d, k]; ring
      _ ≤ q * d * (Y (j.val - k) / Y j) * accepted.toReal :=
        mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hQ hd) hR hRatio₀
          (mul_nonneg (Real.exp_nonneg _) hd)) hAcc
          (mul_nonneg (div_nonneg measureReal_nonneg b.volume_pos.le) hP₀)
          (mul_nonneg (mul_nonneg (Real.exp_nonneg _) hd) (hRatio₀.trans hR))
      _ ≤ _ := by simpa only [q, k, hdEq, accepted, ν] using hLower
  have hInt (n : ℕ) := canonicalTerminalCount_integrable B D hD
    (fun i ↦ {σ | rootedCycleLength σ i = n + 1}) ν
  change _ ≤ ∫ p, canonicalTerminalCount B D (fun i ↦ {σ | rootedCycleLength σ i ≤ Q}) p ∂ν
  simp_rw [canonicalTerminalCount_shortCycle_eq_sum]
  rw [integral_finsetSum _ (fun n _ ↦ hInt n)]
  unfold warmQuarterThermalReturnDensity
  rw [Finset.mul_sum, Finset.sum_mul]
  exact (Finset.sum_le_sum hEach).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (le_min hFit hPQ)) fun n _ _ ↦
      integral_nonneg (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))

/-- Fixed-cycle restoration and the retained long supply give the negative
canonical pressure on the original probe field. The long and short roots
belong to the same maximizing sector and are split at the same cutoff. -/
theorem warmQuarter_canonicalStaticFieldPressure_le_of_insertions
    (b : Box) (v : Interaction) (T : Temperature)
    {D : Set (Torus b.side)} (hD : MeasurableSet D)
    {strength mass μ δ thermal margin long : ℝ}
    (hs : 0 ≤ strength) (hm : 0 < mass) (hμ : 0 ≤ μ)
    (hδ : 0 < δ) (hδmax : δ ≤ 1 / 4) (hZ : 0 < interactionPartitionFunction b v T)
    (j : Fin (b.particles + 1)) (P Q : ℕ) (hPQ : P ≤ Q)
    (hActive : staticFieldMaxSectorRatio b v T (D.indicator 1) (-strength) μ =
      staticFieldSectorRatio b v T (D.indicator 1) (-strength) μ j)
    (hSupport : ∀ k ≤ b.particles, canonicalFreeEnergy b v T - μ * k ≤
      canonicalFreeEnergy (b.withParticles (b.particles - k)) v T)
    (hField : strength * ((P : ℝ) * T.val⁻¹) ≤ δ) (hMass : mass * P ≤ δ)
    (hPoisson : ∀ n < P, Real.exp
      (warmQuarterThermalNormalization b v T D strength mass n -
        (δ ^ 2 / 4) * warmQuarterThermalPoissonMean b T mass n) ≤ δ)
    (hContact : ∀ n < P,
      warmQuarterCycleProposalLaw (b.withParticles j) v T D strength n
        (warmQuarterCycleInsertionLoss (b.withParticles j) v T D n) ≤
        ENNReal.ofReal (((volume : Measure (Torus b.side)).real D / b.volume) * δ))
    (hLong : let B := b.withParticles j
      long * (volume : Measure (Torus b.side)).real D ≤
        ∫ p, ((canonicalTerminalLongLabels B D Q p).card : ℝ)
          ∂canonicalStaticFieldTiltedLaw B v T (D.indicator 1) (-strength))
    (hMargin : thermal + margin ≤ long + (1 - δ) ^ 2 * (1 - 3 * δ) * warmQuarterThermalReturnDensity b T P) :
    canonicalStaticFieldPressure b v T (D.indicator 1) (-strength) ≤
      -strength * ((thermal + margin) * (volume : Measure (Torus b.side)).real D) := by
  have hShort := warmQuarter_activeShortFloor_of_insertions b v T hD hs hm hμ hδ hδmax hZ
    j P Q hPQ hActive hField hMass hPoisson hContact
  exact (canonicalStaticProbePressure_le_of_activeCycleRootCounts b v T hZ hD Q hs hSupport
    ⟨j, hActive, hLong, hShort⟩).trans
    (mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_right hMargin measureReal_nonneg) (neg_nonpos.mpr hs))

/-- At positive limiting inverse temperature the thermal cutoff and its
allowed losses can be fixed in advance, uniformly over all physical boxes. -/
theorem exists_eventually_warmQuarterThermalReturnCutoff {ι : Type*} {l : Filter ι}
    (T : ι → Temperature) {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε)
    (hTemp : Tendsto (fun i ↦ scaledInverseTemperature 1 (T i)) l (𝓝 β)) :
    ∃ P > 0, ∃ δ > (0 : ℝ), δ ≤ 1 / 4 ∧ ∀ᶠ i in l, ∀ b : Box,
      zetaThreeHalves * β ^ (-(3 / 2 : ℝ)) - ε ≤
        (1 - δ) ^ 2 * (1 - 3 * δ) * warmQuarterThermalReturnDensity b (T i) P := by
  let thermal := zetaThreeHalves * β ^ (-(3 / 2 : ℝ))
  let K (P : ℕ) := ∑ n ∈ Finset.range P, idealCycleCoefficient β n
  obtain ⟨P, hP, hK⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    ((tendsto_sum_idealCycleCoefficient hβ).eventually_const_lt
      (show thermal - ε / 4 < thermal by linarith only [hε]))).exists
  have hK₀ : 0 ≤ K P := Finset.sum_nonneg fun n _ ↦ (idealCycleCoefficient_pos hβ n).le
  let δ := min (1 / 8 : ℝ) (ε / (20 * (1 + K P)))
  have hDen : 0 < 20 * (1 + K P) := by positivity
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hε hDen)
  have hδ₁ : δ ≤ 1 / 8 := min_le_left _ _
  have hδCost : 5 * δ * K P ≤ ε / 4 := by
    have h := (le_div_iff₀ hDen).mp (min_le_right (1 / 8 : ℝ) (ε / (20 * (1 + K P))))
    change δ * (20 * (1 + K P)) ≤ ε at h
    nlinarith only [h, hδ]
  let factor := (1 - δ) ^ 2 * (1 - 3 * δ)
  have hFactor : 1 - 5 * δ ≤ factor := by
    have h := mul_nonneg (sq_nonneg δ) (show 0 ≤ 7 - 3 * δ by linarith only [hδ₁])
    dsimp only [factor]
    nlinarith only [h]
  have hLimit : thermal - ε < factor * K P := by
    have h := mul_le_mul_of_nonneg_right hFactor hK₀
    change thermal - ε / 4 < K P at hK
    nlinarith only [h, hK, hδCost, hε]
  have hTerm (n : ℕ) : Tendsto (fun i ↦ idealCycleCoefficient (scaledInverseTemperature 1 (T i)) n)
      l (𝓝 (idealCycleCoefficient β n)) := by
    unfold idealCycleCoefficient
    exact (hTemp.const_mul ((n : ℝ) + 1)).rpow_const (Or.inl (mul_pos (by positivity) hβ).ne')
  have hSeries := (tendsto_finsetSum (Finset.range P) (fun n _ ↦ hTerm n)).const_mul factor
  refine ⟨P, hP, δ, hδ, hδ₁.trans (by norm_num), ?_⟩
  filter_upwards [hSeries.eventually_const_lt hLimit] with i hi b
  have hSum : warmQuarterThermalReturnDensity b (T i) P =
      ∑ n ∈ Finset.range P, idealCycleCoefficient (scaledInverseTemperature 1 (T i)) n := by
    unfold warmQuarterThermalReturnDensity
    exact Finset.sum_congr rfl fun n _ ↦ by
      simpa only [one_mul] using euclideanCycleReturnWeight_div_densityVolume one_pos b (T i) n
  rw [hSum]
  exact hi.le

end
end BoseEinstein
