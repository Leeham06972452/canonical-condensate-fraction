import BoseEinstein.CanonicalExchangeSpatialLowerTail
import BoseEinstein.CanonicalTerminalShortCyclePressure
import BoseEinstein.ExchangeFillingTiltedShortCycles

/-! The actual repulsive-field deletion ratio at a fixed thermal cycle length. -/

namespace BoseEinstein

open Classical MeasureTheory ProbabilityTheory Set OAI.HardSphere
open scoped ENNReal
open private card_exactLengthLabels from BoseEinstein.LongProbePhysicalNumberRatio

noncomputable section

/-- At a maximizing sector the apparent extra normalization cost of
the repulsive probe is bounded by its exact unperturbed mean work. -/
theorem warmQuarter_activeFieldPartition_log_lower
    (b : Box) (v : Interaction) (T : Temperature)
    {D : Set (Torus b.side)} (hD : MeasurableSet D) (strength : ℝ)
    {μ : ℝ} (hμ : 0 ≤ μ) (hZ : 0 < interactionPartitionFunction b v T)
    (j : Fin (b.particles + 1))
    (hActive : staticFieldMaxSectorRatio b v T (D.indicator 1) (-strength) μ =
      staticFieldSectorRatio b v T (D.indicator 1) (-strength) μ j) :
    let Y := longProbe_fieldSectorPartition b v T D strength
    0 < Y j ∧
    Real.log (interactionPartitionFunction b v T) -
      strength / T.val * ((b.particles : ℝ) * ((volume : Measure (Torus b.side)).real D / b.side.val ^ 3)) ≤
      Real.log (Y j) := by
  intro Y
  let f : Torus b.side → ℝ := D.indicator 1
  have hf : Measurable f := measurable_const.indicator hD
  have hBound (x : Torus b.side) : |f x| ≤ 1 := by
    by_cases hx : x ∈ D <;> simp [f, hx]
  have hId (k : ℕ) : Y k = (canonicalStaticFieldLoopMeasure (b.withParticles k) v T f (-strength) univ).toReal :=
    congrArg ENNReal.toReal (exchangeFilling_longProbe_fieldPartition_eq (b.withParticles k) v T hD strength)
  have hRatio (k : ℕ) :
      staticFieldSectorRatio b v T f (-strength) μ k =
        Real.exp (μ * ((k : ℝ) - b.particles) / T.val) * Y k / interactionPartitionFunction b v T := by
    rw [staticFieldSectorRatio, ← hId]
  have hRef := (staticFieldSectorRatio_le_max b v T f (-strength) μ (Fin.last b.particles)).trans_eq hActive
  change staticFieldSectorRatio b v T f (-strength) μ b.particles ≤
    staticFieldSectorRatio b v T f (-strength) μ j at hRef
  rw [hRatio, hRatio, sub_self, mul_zero, zero_div, Real.exp_zero, one_mul] at hRef
  have hRef' := (div_le_div_iff_of_pos_right hZ).mp hRef
  let E := Real.exp (μ * ((j.val : ℝ) - b.particles) / T.val)
  have hE : E ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have hCount : (j.val : ℝ) ≤ b.particles := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hμ (sub_nonpos.mpr hCount)) T.property.le
  let M := canonicalStaticFieldOccupation b T f
  let P := canonicalLoopMeasure b v T
  let Q := staticFieldPartitionRatio P M (-strength / T.val)
  let _ := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  have hQ : 0 < Q := staticFieldPartitionRatio_pos P
    (measurable_canonicalStaticFieldOccupation b T hf) (abs_canonicalStaticFieldOccupation_le b T hBound) _
  have hYRef : Y b.particles = interactionPartitionFunction b v T * Q := by
    rw [hId]
    have h := canonicalStaticFieldLoopMeasure_univ b v T hf hBound hZ (-strength)
    cases b
    rw [h,
      ENNReal.toReal_ofReal (mul_nonneg hZ.le hQ.le)]
  have hYPos : 0 < Y j := by
    have hProduct := (show 0 < Y b.particles by rw [hYRef]; exact mul_pos hZ hQ).trans_le hRef'
    exact (mul_pos_iff.mp hProduct).elim And.right (fun h ↦ ((Real.exp_pos _).not_gt h.1).elim)
  have hYLe : Y b.particles ≤ Y j := hRef'.trans (mul_le_of_le_one_left hYPos.le hE)
  have hPress := (canonicalStaticFieldPressure_bounds b v T hf hBound hZ (-strength)).1
  rw [integral_canonicalStaticFieldOccupation_indicator b v T hZ hD] at hPress
  have hQLog : -strength / T.val *
      ((b.particles : ℝ) * ((volume : Measure (Torus b.side)).real D / b.side.val ^ 3)) ≤ Real.log Q := by
    change -strength * ((b.particles : ℝ) * (volume.real D / b.side.val ^ 3)) ≤ T.val * Real.log Q at hPress
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ T.property).mpr (by linarith only [hPress])
  have hRefPos : 0 < Y b.particles := by rw [hYRef]; exact mul_pos hZ hQ
  have hYLog := Real.log_le_log hRefPos hYLe
  rw [hYRef, Real.log_mul hZ.ne' hQ.ne'] at hYLog
  rw [neg_div, neg_mul] at hQLog
  exact ⟨hYPos, by linarith only [hQLog, hYLog]⟩

/-- The physical Poisson comparison retains its finite-volume lower bound
after the probe tilt, with only the unperturbed mean work added to its
normalization. The bound is valid for every maximizing sector. -/
theorem warmQuarter_activeFieldPartitionRatio_ge
    (b : Box) (v : Interaction) (T : Temperature)
    {D : Set (Torus b.side)} (hD : MeasurableSet D) {strength mass μ ε : ℝ}
    (hs : 0 ≤ strength) (hm : 0 < mass) (hμ : 0 ≤ μ) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hZ : 0 < interactionPartitionFunction b v T)
    (j : Fin (b.particles + 1)) (n : ℕ) (hj : n + 1 ≤ j.val)
    (hc : 0 < longProbe_freeCycleCoefficient b T (n + 1))
    (hActive : staticFieldMaxSectorRatio b v T (D.indicator 1) (-strength) μ =
      staticFieldSectorRatio b v T (D.indicator 1) (-strength) μ j) :
    let Y := longProbe_fieldSectorPartition b v T D strength
    let G := longProbe_idealMassivePartition b T mass (n + 1)
    let norm := Real.log G.toReal + mass * b.particles - Real.log (interactionPartitionFunction b v T) +
      strength / T.val * ((b.particles : ℝ) * ((volume : Measure (Torus b.side)).real D / b.side.val ^ 3))
    let mean := longProbe_freeCycleCoefficient b T (n + 1) * Real.exp (-(mass * (n + 1 : ℕ)))
    (1 - ε) * Real.exp (-(mass * (n + 1 : ℕ))) *
      (1 - Real.exp (norm - (ε ^ 2 / 4) * mean)) ≤ Y (j.val - (n + 1)) / Y j := by
  intro Y G norm mean
  have hNorm := warmQuarter_activeFieldPartition_log_lower b v T hD strength hμ hZ j hActive
  have hG : G ≠ 0 := (zero_lt_one.trans_le (one_le_longProbe_idealMassivePartition b T mass (n + 1))).ne'
  have hGtop : G ≠ ∞ := longProbe_idealMassivePartition_ne_top b T hm (n + 1)
  have hPoisson := longProbe_idealMassiveCycleCountLaw_eq_poisson b T mass n hG hGtop
  refine longProbe_fieldSectorPartitionRatio_ge b v T hD hs mass n j hj hNorm.1 hG hGtop hc hPoisson hε hε₁ ?_
  have hN : (j.val : ℝ) ≤ b.particles := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  have hMass := mul_le_mul_of_nonneg_left hN hm.le
  dsimp only [norm]
  linarith only [hMass, hNorm.2]

/-- If the normalization defect is smaller than the ideal Poisson mean,
every maximizing sector contains enough particles to remove one cycle of
the prescribed length. The zero-count atom gives this condition directly. -/
theorem warmQuarter_activeSector_cycleLength_le
    (b : Box) (v : Interaction) (T : Temperature)
    {D : Set (Torus b.side)} (hD : MeasurableSet D) {strength mass μ : ℝ}
    (hs : 0 ≤ strength) (hm : 0 < mass) (hμ : 0 ≤ μ)
    (hZ : 0 < interactionPartitionFunction b v T)
    (j : Fin (b.particles + 1)) (n : ℕ)
    (hActive : staticFieldMaxSectorRatio b v T (D.indicator 1) (-strength) μ =
      staticFieldSectorRatio b v T (D.indicator 1) (-strength) μ j)
    (hSmall : let G := longProbe_idealMassivePartition b T mass (n + 1)
      Real.log G.toReal + mass * b.particles - Real.log (interactionPartitionFunction b v T) +
        strength / T.val * ((b.particles : ℝ) * ((volume : Measure (Torus b.side)).real D / b.side.val ^ 3)) <
      longProbe_freeCycleCoefficient b T (n + 1) * Real.exp (-(mass * (n + 1 : ℕ)))) :
    n + 1 ≤ j.val := by
  let B := b.withParticles j
  let Y := longProbe_fieldPartition B v T D strength
  let G := longProbe_idealMassivePartition b T mass (n + 1)
  let P := longProbe_fieldCycleCountLaw B v T D strength (n + 1)
  let I := longProbe_idealMassiveCycleCountLaw b T mass (n + 1)
  let mean := longProbe_freeCycleCoefficient b T (n + 1) * Real.exp (-(mass * (n + 1 : ℕ)))
  let norm := Real.log G.toReal + mass * j.val - Real.log Y.toReal
  have hNorm := warmQuarter_activeFieldPartition_log_lower b v T hD strength hμ hZ j hActive
  have hY : Y ≠ 0 := (ENNReal.toReal_pos_iff.mp hNorm.1).1.ne'
  have hYtop : Y ≠ ∞ := longProbe_fieldPartition_ne_top B v T D hs
  have hG : G ≠ 0 := (zero_lt_one.trans_le (one_le_longProbe_idealMassivePartition b T mass (n + 1))).ne'
  have hGtop : G ≠ ∞ := longProbe_idealMassivePartition_ne_top b T hm (n + 1)
  have hPoisson : I = poissonMeasure (Real.toNNReal mean) :=
    longProbe_idealMassiveCycleCountLaw_eq_poisson b T mass n hG hGtop
  have hN : (j.val : ℝ) ≤ b.particles := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  have hMass := mul_le_mul_of_nonneg_left hN hm.le
  have hNormMean : norm < mean := by
    dsimp only [norm, mean, G, Y, B]
    have hLog := hNorm.2
    change _ ≤ Real.log (longProbe_fieldPartition (b.withParticles j) v T D strength).toReal at hLog
    dsimp only at hSmall
    linarith only [hMass, hLog, hSmall]
  by_contra! hj
  have hZero (σ : Equiv.Perm (Fin B.particles)) : (canonicalFullCycleType σ).count (n + 1) = 0 := by
    have hEmpty : Finset.univ.filter (fun i ↦ rootedCycleLength σ i = n + 1) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro i _ hi
      exact (not_le_of_gt hj) (hi ▸ rootedCycleLength_le σ i)
    have h := card_exactLengthLabels σ (n + 1)
    rw [hEmpty, Finset.card_empty] at h
    exact (Nat.mul_eq_zero.mp h.symm).resolve_left (Nat.succ_ne_zero _)
  have hAtom : P {0} = 1 := by
    have hMassEq : longProbe_fieldCycleCountMass B v T D strength (n + 1) {0} = Y := by
      simp only [longProbe_fieldCycleCountMass, Measure.smul_apply, Measure.finsetSum_apply,
        smul_eq_mul, hZero, Measure.dirac_apply_of_mem, mem_singleton, mul_one]
      rfl
    rw [show P = Y⁻¹ • longProbe_fieldCycleCountMass B v T D strength (n + 1) from rfl,
      Measure.smul_apply, smul_eq_mul, hMassEq, ENNReal.inv_mul_cancel hY hYtop]
  have hMean₀ : 0 ≤ mean := by
    unfold mean longProbe_freeCycleCoefficient
    exact mul_nonneg (div_nonneg (mul_nonneg b.volume_pos.le ENNReal.toReal_nonneg) (by positivity))
      (Real.exp_nonneg _)
  have hIdealAtom : I {0} = ENNReal.ofReal (Real.exp (-mean)) := by
    rw [hPoisson, poissonMeasure_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one,
      Real.coe_toNNReal _ hMean₀]
  have hDom : P ≤ ENNReal.ofReal (Real.exp norm) • I :=
    longProbe_fieldCycleCountLaw_le_ideal b v T D hs mass (n + 1) j hY hG hGtop
  have hContr := hDom ({0} : Set ℕ)
  rw [hAtom, Measure.smul_apply, smul_eq_mul, hIdealAtom, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
    ← Real.exp_add, ← ENNReal.ofReal_one] at hContr
  have hExp : (1 : ℝ) ≤ Real.exp (norm + -mean) := (ENNReal.ofReal_le_ofReal_iff (Real.exp_nonneg _)).mp hContr
  exact (not_le_of_gt (Real.exp_lt_one_iff.mpr (by linarith only [hNormMean]))) hExp

end
end BoseEinstein
