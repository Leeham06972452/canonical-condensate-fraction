import BoseEinstein.CanonicalTerminalDistinctCycleKernels
import BoseEinstein.CanonicalTerminalShortCycleMean
import BoseEinstein.LongProbePhysicalNumberRatio
import BoseEinstein.SparseFieldWeightedSector

/-! Short-cycle subtraction in the repulsive field used for coarse filling. -/

namespace BoseEinstein

open Classical Filter MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal
open private lintegral_free_closedTerminalRootWeight splitLoopPathSample_root_inr sum_ite_subtype
  from BoseEinstein.CanonicalTerminalDistinctCycleKernels
open private canonicalTerminalCount_shortCycle_eq_sum from BoseEinstein.CanonicalTerminalShortCycleMean

noncomputable section

private theorem canonicalStaticFieldOccupation_indicator_mul_time (b : Box) (T : Temperature)
    {D : Set (Torus b.side)} (hD : MeasurableSet D) (p : CanonicalLoopSample b) :
    T.val⁻¹ * canonicalStaticFieldOccupation b T (D.indicator 1) p =
      shortCycleOccupationTime b (T.val⁻¹ / 2) p.1 D p.2 := by
  have hHalf (ω : ConfigurationPath b.particles b.side) :
      staticFieldHalfOccupation b (D.indicator 1) ω = ∑ i, branchProbeOccupation b D ω i := by
    unfold staticFieldHalfOccupation branchProbeOccupation
    apply integral_finsetSum
    intro i _
    have h : Measurable (fun u : Time ↦ D.indicator (1 : Torus b.side → ℝ) (ω u i)) :=
      (measurable_const.indicator hD).comp ((continuous_apply i).comp ω.continuous).measurable
    exact Integrable.of_bound h.aestronglyMeasurable 1
      (.of_forall fun u ↦ by by_cases hu : ω u i ∈ D <;> simp [hu])
  have hFalse : canonicalLoopHalfPath b T false p =
      firstOccupationBranch b (T.val⁻¹ / 2) p.2 := rfl
  have hTrue : canonicalLoopHalfPath b T true p =
      secondOccupationBranch b (T.val⁻¹ / 2) p.1 p.2 := rfl
  rw [canonicalStaticFieldOccupation, hHalf, hHalf, hFalse, hTrue, shortCycleOccupationTime]
  ring

private theorem canonicalStaticFieldLoopMeasure_indicator (b : Box) (v : Interaction) (T : Temperature)
    {D : Set (Torus b.side)} (hD : MeasurableSet D) (s : ℝ) :
    canonicalStaticFieldLoopMeasure b v T (D.indicator 1) (-s) =
      (permutationLoopMeasure b v (T.val⁻¹ / 2)).withDensity
        (fun p ↦ longProbe_pathFieldWeight b (T.val⁻¹ / 2) s p.1 D p.2) := by
  unfold canonicalStaticFieldLoopMeasure
  congr 1
  funext p
  unfold longProbe_pathFieldWeight
  rw [← canonicalStaticFieldOccupation_indicator_mul_time b T hD]
  congr 2
  ring

private theorem lintegral_exchangeFilling_staticFieldLoopMeasure_indicator
    (b : Box) (v : Interaction) (T : Temperature)
    {D : Set (Torus b.side)} (hD : MeasurableSet D) (s : ℝ)
    {G : CanonicalLoopSample b → ℝ≥0∞} (hG : Measurable G) :
    let t := T.val⁻¹ / 2
    (∫⁻ p, G p ∂canonicalStaticFieldLoopMeasure b v T (D.indicator 1) (-s)) =
      (b.particles.factorial : ℝ≥0∞)⁻¹ *
        ∑ σ : Equiv.Perm (Fin b.particles), ∫⁻ p,
          longProbe_pathFieldWeight b t s σ D p * G (σ, p) ∂fixedPermutationLoopMeasure b v t σ := by
  intro t
  let W (p : CanonicalLoopSample b) := longProbe_pathFieldWeight b t s p.1 D p.2
  have hW : Measurable W := measurable_from_prod_countable_right fun σ ↦
    measurable_longProbe_pathFieldWeight b t s σ hD
  rw [canonicalStaticFieldLoopMeasure_indicator b v T hD,
    lintegral_withDensity_eq_lintegral_mul _ hW hG, permutationLoopMeasure,
    lintegral_smul_measure, lintegral_finsetSum_measure, smul_eq_mul,
    ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)), ENNReal.ofReal_natCast]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ lintegral_map (hW.mul hG) (measurable_const.prodMk measurable_id)

/-- The field partition used by closed-cycle deletion is the static path partition. -/
theorem exchangeFilling_longProbe_fieldPartition_eq (b : Box) (v : Interaction) (T : Temperature)
    {D : Set (Torus b.side)} (hD : MeasurableSet D) (s : ℝ) :
    longProbe_fieldPartition b v T D s = canonicalStaticFieldLoopMeasure b v T (D.indicator 1) (-s) univ := by
  have h := lintegral_exchangeFilling_staticFieldLoopMeasure_indicator b v T hD s
    (G := fun _ ↦ (1 : ℝ≥0∞)) measurable_const
  rw [lintegral_const, one_mul] at h
  rw [h]
  simp only [mul_one, longProbe_fieldPartition, longProbe_weightedPathPartition]

private theorem sum_exchangeFilling_closedTerminalLengthWeight_le
    (b : Box) (v : Interaction) (T : Temperature)
    {A D : Set (Torus b.side)} (hA : MeasurableSet A) (hD : MeasurableSet D)
    {s : ℝ} (hs : 0 ≤ s) (n : ℕ) (hn : n + 1 ≤ b.particles) :
    let t := T.val⁻¹ / 2
    (∑ σ, ∫⁻ p, longProbe_pathFieldWeight b t s σ D p * closedTerminalLengthWeight b σ A (n + 1) p
        ∂fixedPermutationLoopMeasure b v t σ) ≤
      (b.particles.factorial : ℝ≥0∞) *
        (longProbe_fieldPartition (b.withParticles (b.particles - (n + 1))) v T D s *
          closedTerminalReturn b.side A t n) := by
  intro t
  let N := b.particles
  let B := b.withParticles (N - (n + 1))
  let Z := longProbe_fieldPartition B v T D s
  let V := closedTerminalReturn b.side A t n
  let F (σ : Equiv.Perm (Fin N)) (j : Fin N) :=
    ∫⁻ p, longProbe_pathFieldWeight b t s σ D p * closedTerminalRootWeight b A j p
      ∂fixedPermutationLoopMeasure b v t σ
  let G (τ : Equiv.Perm (Fin (N - (n + 1)))) :=
    ∫⁻ p, longProbe_pathFieldWeight B t s τ D p ∂fixedPermutationLoopMeasure B v t τ
  have ht : 0 < t := div_pos (inv_pos.mpr T.property) (by norm_num)
  have hZ : (∑ τ, G τ) = ((N - (n + 1)).factorial : ℝ≥0∞) * Z := by
    change _ = ((N - (n + 1)).factorial : ℝ≥0∞) * (((N - (n + 1)).factorial : ℝ≥0∞)⁻¹ * _)
    rw [← mul_assoc, ENNReal.mul_inv_cancel (by positivity) (by simp), one_mul]
  have hFac : ((N - 1).descFactorial n : ℝ≥0∞) * ((N - (n + 1)).factorial : ℝ≥0∞) =
      (N.pred.factorial : ℝ≥0∞) := by
    have h : (N - 1).descFactorial n * (N - (n + 1)).factorial = N.pred.factorial := by
      rw [show N - (n + 1) = N - 1 - n by omega, show N.pred = N - 1 from rfl, mul_comm]
      exact Nat.factorial_mul_descFactorial (by omega)
    exact_mod_cast h
  have hRoot (j : Fin N) :
      (∑ σ : {σ : Equiv.Perm (Fin N) // rootedCycleLength σ j = n + 1}, F σ.val j) ≤
        (N.pred.factorial : ℝ≥0∞) * (Z * V) := by
    refine (sum_rootedCycle_at_length_le_bathFunctional j n (fun σ ↦ F σ j)
      (fun τ ↦ G τ * V) ?_).trans_eq ?_
    · intro l π
      let σ := rootedCycleCombine ⟨l.val, l.property.1, π⟩
      let τ := (rootedTailBathIndexEquiv l).symm.permCongr π
      let e := rootedTailLabelEquiv l
      let C := b.withParticles (n + 1)
      have hb := rootedTailLabelEquiv_bath_apply l π
      have hc := rootedTailLabelEquiv_cycle_apply l π
      have h := longProbe_lintegral_weightedLoopDeletion_le b v ht.le e σ τ (finRotate (n + 1)) hb hc
        (longProbe_pathFieldWeight b t s σ D) (longProbe_pathFieldWeight B t s τ D)
        (measurable_longProbe_pathFieldWeight B t s τ hD)
        (longProbe_pathFieldWeight_le_bath b ht.le hs e σ τ hb D)
        (closedTerminalRootWeight C A 0) (measurable_closedTerminalRootWeight C hA 0)
      rw [lintegral_free_closedTerminalRootWeight b hA ht n] at h
      have hTest (p : LoopPathSample b) :
          closedTerminalRootWeight C A 0 (splitLoopPathSample b e p).2 =
            closedTerminalRootWeight b A j p := by
        dsimp only [C]
        rw [splitLoopPathSample_root_inr b e A 0,
          show e (.inr 0) = j from rootedTailLabelEquiv_root l]
      simpa only [hTest] using h
    · rw [← Finset.sum_mul, hZ]
      calc
        _ = (((N - 1).descFactorial n : ℝ≥0∞) * ((N - (n + 1)).factorial : ℝ≥0∞)) * (Z * V) :=
          by ac_rfl
        _ = _ := by rw [hFac]
  have hFact : (N : ℝ≥0∞) * (N.pred.factorial : ℝ≥0∞) = (N.factorial : ℝ≥0∞) := by
    have hEq : N.pred + 1 = N := Nat.succ_pred_eq_of_pos (by omega)
    exact_mod_cast (show N.factorial = N * N.pred.factorial from hEq ▸ Nat.factorial_succ N.pred).symm
  calc
    _ = ∑ σ : Equiv.Perm (Fin N), ∑ j : Fin N,
        if rootedCycleLength σ j = n + 1 then F σ j else 0 := by
      apply Finset.sum_congr rfl
      intro σ _
      simp only [closedTerminalLengthWeight, Finset.mul_sum]
      rw [lintegral_finsetSum]
      · apply Finset.sum_congr rfl
        intro j _
        by_cases hj : rootedCycleLength σ j = n + 1 <;> simp [hj, F]
      · intro j _
        apply (measurable_longProbe_pathFieldWeight b t s σ hD).mul
        by_cases hj : rootedCycleLength σ j = n + 1
        · simpa only [ite_eq_left hj] using measurable_closedTerminalRootWeight b hA j
        · simp only [ite_eq_right hj, measurable_const]
    _ = ∑ j : Fin N, ∑ σ : {σ : Equiv.Perm (Fin N) // rootedCycleLength σ j = n + 1}, F σ.val j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ sum_ite_subtype _ _
    _ ≤ ∑ _j : Fin N, (N.pred.factorial : ℝ≥0∞) * (Z * V) := Finset.sum_le_sum fun j _ ↦ hRoot j
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, hFact]

private theorem ofReal_terminalCount_rootedCycleLength (b : Box) (A : Set (Torus b.side))
    (n : ℕ) (p : CanonicalLoopSample b) :
    ENNReal.ofReal (canonicalTerminalCount b A (fun j ↦ {σ | rootedCycleLength σ j = n + 1}) p) =
      closedTerminalLengthWeight b p.1 A (n + 1) p.2 := by
  unfold canonicalTerminalCount closedTerminalLengthWeight
  rw [ENNReal.ofReal_sum_of_nonneg]
  · apply Finset.sum_congr rfl
    intro j _
    by_cases hA : p.2.1.2 j ∈ A <;>
      by_cases hLength : rootedCycleLength p.1 j = n + 1 <;>
      simp [closedTerminalRootWeight, canonicalPhaseZeroPosition, closedCycleRootPosition,
        Set.indicator, hA, hLength]
  · intro j _
    exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) p

private theorem exchangeFilling_integral_of_normalized_mass {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} {G : Ω → ℝ} (hG : Integrable G ν) (hG₀ : ∀ p, 0 ≤ G p)
    {Z bath volume heat : ℝ≥0∞} (hZ : Z ≠ 0) (hBath : bath ≠ ∞)
    (hVolume : volume ≠ ∞) (hHeat : heat ≠ ∞)
    (h : (∫⁻ p, ENNReal.ofReal (G p) ∂ν) ≤ Z⁻¹ * (bath * (volume * heat))) :
    (∫ p, G p ∂ν) ≤ volume.toReal * heat.toReal * (bath.toReal / Z.toReal) := by
  have hTop := ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hZ)
    (ENNReal.mul_ne_top hBath (ENNReal.mul_ne_top hVolume hHeat))
  calc
    _ = (∫⁻ p, ENNReal.ofReal (G p) ∂ν).toReal := by
      rw [← ofReal_integral_eq_lintegral_ofReal hG (.of_forall hG₀),
        ENNReal.toReal_ofReal (integral_nonneg hG₀)]
    _ ≤ (Z⁻¹ * (bath * (volume * heat))).toReal := ENNReal.toReal_mono hTop h
    _ = _ := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv]
      ring

set_option maxHeartbeats 1500000 in
/-- The local phase-zero density of length-`n+1` cycles in a repulsive
field is bounded by the free return times the perturbed bath ratio.
The observation region may differ from the field's support. -/
theorem integral_exchangeFilling_tiltedTerminalCount_length_le
    (b : Box) (v : Interaction) (T : Temperature)
    {A D : Set (Torus b.side)} (hA : MeasurableSet A) (hD : MeasurableSet D)
    {s : ℝ} (hs : 0 ≤ s) (n : ℕ) (hn : n + 1 ≤ b.particles)
    (hZ : 0 < interactionPartitionFunction b v T) :
    let f := D.indicator (1 : Torus b.side → ℝ)
    let Z := canonicalStaticFieldLoopMeasure b v T f (-s) univ
    let Zbath := canonicalStaticFieldLoopMeasure (b.withParticles (b.particles - (n + 1))) v T f (-s) univ
    (∫ p, canonicalTerminalCount b A (fun j ↦ {σ | rootedCycleLength σ j = n + 1}) p
        ∂canonicalStaticFieldTiltedLaw b v T f (-s)) ≤
      (volume : Measure (Torus b.side)).real A *
        (freeTorusHeatKernel b.side ((n + 1 : ℕ) * T.val⁻¹) 0 0).toReal *
        (Zbath.toReal / Z.toReal) := by
  intro f Z Zbath
  let t := T.val⁻¹ / 2
  let ν := canonicalStaticFieldTiltedLaw b v T f (-s)
  let G := canonicalTerminalCount b A (fun j ↦ {σ | rootedCycleLength σ j = n + 1})
  have hf : Measurable f := measurable_const.indicator hD
  have hC (x : Torus b.side) : |f x| ≤ 1 := by
    by_cases hx : x ∈ D <;> simp [f, hx]
  let _ := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  let _ : IsProbabilityMeasure ν :=
    isProbabilityMeasure_staticFieldTiltedLaw (canonicalLoopMeasure b v T)
      (measurable_canonicalStaticFieldOccupation b T hf) (abs_canonicalStaticFieldOccupation_le b T hC) (-s / T.val)
  have hG : Integrable G ν := canonicalTerminalCount_integrable b A hA _ ν
  have hG₀ (p : CanonicalLoopSample b) : 0 ≤ G p := by
    exact Finset.sum_nonneg (fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) p)
  have hMeas : Measurable (fun p ↦ ENNReal.ofReal (G p)) := by
    simp_rw [G, ofReal_terminalCount_rootedCycleLength]
    exact measurable_from_prod_countable_right fun σ ↦
      measurable_closedTerminalLengthWeight b σ hA (n + 1)
  have hPositive : Z ≠ 0 := by
    rw [show Z = canonicalStaticFieldLoopMeasure b v T f (-s) univ from rfl,
      canonicalStaticFieldLoopMeasure_univ b v T hf hC hZ]
    apply (ENNReal.ofReal_pos.mpr (mul_pos hZ _)).ne'
    exact staticFieldPartitionRatio_pos (canonicalLoopMeasure b v T)
      (measurable_canonicalStaticFieldOccupation b T hf) (abs_canonicalStaticFieldOccupation_le b T hC) _
  have hZbath : Zbath ≠ ∞ := by
    dsimp only [Zbath, f]
    rw [← exchangeFilling_longProbe_fieldPartition_eq (b.withParticles (b.particles - (n + 1))) v T hD s]
    exact longProbe_fieldPartition_ne_top _ _ _ _ hs
  have hBound : (∫⁻ p, ENNReal.ofReal (G p) ∂ν) ≤
      Z⁻¹ * (Zbath * closedTerminalReturn b.side A t n) := by
    rw [show ν = Z⁻¹ • canonicalStaticFieldLoopMeasure b v T f (-s) from
      canonicalStaticFieldTiltedLaw_eq_normalize b v T hf hC hZ (-s),
      lintegral_smul_measure, smul_eq_mul]
    apply mul_le_mul_of_nonneg_left _ zero_le
    rw [show f = D.indicator 1 from rfl,
      lintegral_exchangeFilling_staticFieldLoopMeasure_indicator b v T hD s hMeas]
    simp_rw [G, ofReal_terminalCount_rootedCycleLength]
    have h := mul_le_mul_of_nonneg_left
      (sum_exchangeFilling_closedTerminalLengthWeight_le b v T hA hD hs n hn)
      (show 0 ≤ (b.particles.factorial : ℝ≥0∞)⁻¹ from zero_le)
    rw [← mul_assoc, ENNReal.inv_mul_cancel (by positivity) (by simp), one_mul,
      exchangeFilling_longProbe_fieldPartition_eq (b.withParticles (b.particles - (n + 1))) v T hD s] at h
    exact h
  have hTime : 2 * t = T.val⁻¹ := by dsimp [t]; ring
  rw [closedTerminalReturn, hTime] at hBound
  have hn₀ : (0 : ℝ) < (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
  have hHeat := freeTorusHeatKernel_ne_top b.side (mul_pos hn₀ (inv_pos.mpr T.property)) 0 0
  exact exchangeFilling_integral_of_normalized_mass hG hG₀ hPositive hZbath
    (measure_ne_top _ _) hHeat hBound

/-- Maximal fugacity weight bounds the relative partition mass of every
sector obtained by deleting a cycle from the active sector. -/
theorem exchangeFilling_staticField_activeDeletionRatio_le
    (b : Box) (v : Interaction) (T : Temperature)
    {f : Torus b.side → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C)
    (s μ : ℝ) (j : Fin (b.particles + 1)) (n : ℕ) (hn : n + 1 ≤ j.val)
    (hZ : 0 < interactionPartitionFunction b v T)
    (hActive : staticFieldMaxSectorRatio b v T f s μ = staticFieldSectorRatio b v T f s μ j) :
    (canonicalStaticFieldLoopMeasure (b.withParticles (j.val - (n + 1))) v T f s univ).toReal /
      (canonicalStaticFieldLoopMeasure (b.withParticles j) v T f s univ).toReal ≤
      Real.exp (μ * (n + 1 : ℕ) / T.val) := by
  let k : Fin (b.particles + 1) := ⟨j.val - (n + 1), (Nat.sub_le _ _).trans_lt j.isLt⟩
  let Z (i : Fin (b.particles + 1)) :=
    (canonicalStaticFieldLoopMeasure (b.withParticles i) v T f s univ).toReal
  let e (i : Fin (b.particles + 1)) := μ * ((i.val : ℝ) - b.particles) / T.val
  have hActivePos := hActive ▸ staticFieldMaxSectorRatio_pos b v T hf hC s μ hZ
  change 0 < Real.exp (e j) * Z j / interactionPartitionFunction b v T at hActivePos
  have hZj : 0 < Z j := by
    have hm : 0 < Real.exp (e j) * Z j := by
      simpa only [zero_mul] using (lt_div_iff₀ hZ).mp hActivePos
    rcases mul_pos_iff.mp hm with h | h
    · exact h.2
    · exact ((Real.exp_pos _).not_gt h.1).elim
  have hMax := (staticFieldSectorRatio_le_max b v T f s μ k).trans_eq hActive
  change Real.exp (e k) * Z k / interactionPartitionFunction b v T ≤
    Real.exp (e j) * Z j / interactionPartitionFunction b v T at hMax
  have hCmp := (div_le_div_iff_of_pos_right hZ).mp hMax
  have hExponent : e j - e k = μ * (n + 1 : ℕ) / T.val := by
    dsimp only [e, k]
    rw [Nat.cast_sub hn]
    ring
  change Z k / Z j ≤ _
  rw [← hExponent, Real.exp_sub]
  apply (div_le_iff₀ hZj).mpr
  calc
    Z k ≤ (Real.exp (e j) * Z j) / Real.exp (e k) :=
      (le_div_iff₀ (Real.exp_pos _)).mpr (by simpa only [mul_comm] using hCmp)
    _ = _ := by ring

/-- In an active repulsively tilted sector, all short cycles together
contribute at most the thermal return sum times the coarse observation volume. -/
theorem integral_exchangeFilling_activeShortCount_le
    (b : Box) (v : Interaction) (T : Temperature)
    {A D : Set (Torus b.side)} (hA : MeasurableSet A) (hD : MeasurableSet D)
    {s : ℝ} (hs : 0 ≤ s) (μ : ℝ) (j : Fin (b.particles + 1)) (P : ℕ)
    (hZ : 0 < interactionPartitionFunction b v T)
    (hActive : staticFieldMaxSectorRatio b v T (D.indicator 1) (-s) μ =
      staticFieldSectorRatio b v T (D.indicator 1) (-s) μ j) :
    let B := b.withParticles j
    (∫ p, canonicalTerminalCount B A (fun i ↦ {σ | rootedCycleLength σ i ≤ P}) p
        ∂canonicalStaticFieldTiltedLaw B v T (D.indicator 1) (-s)) ≤
      (volume : Measure (Torus b.side)).real A *
        ∑ n ∈ Finset.range P,
          (freeTorusHeatKernel b.side ((n + 1 : ℕ) * T.val⁻¹) 0 0).toReal *
            Real.exp (μ * (n + 1 : ℕ) / T.val) := by
  intro B
  let f := D.indicator (1 : Torus b.side → ℝ)
  let ν := canonicalStaticFieldTiltedLaw B v T f (-s)
  have hf : Measurable f := measurable_const.indicator hD
  have hC (x : Torus b.side) : |f x| ≤ 1 := by by_cases hx : x ∈ D <;> simp [f, hx]
  have hZj : 0 < interactionPartitionFunction B v T :=
    interactionPartitionFunction_pos_of_staticFieldSectorRatio_pos b v T (f := f) (-s) μ j
      (hActive ▸ staticFieldMaxSectorRatio_pos b v T hf hC (-s) μ hZ)
  let _ := isProbabilityMeasure_canonicalLoopMeasure B v T hZj
  let _ : IsProbabilityMeasure ν :=
    isProbabilityMeasure_staticFieldTiltedLaw (canonicalLoopMeasure B v T)
      (measurable_canonicalStaticFieldOccupation B T hf) (abs_canonicalStaticFieldOccupation_le B T hC) (-s / T.val)
  let F (n : ℕ) := canonicalTerminalCount B A (fun i ↦ {σ | rootedCycleLength σ i = n + 1})
  let K (n : ℕ) := (freeTorusHeatKernel b.side ((n + 1 : ℕ) * T.val⁻¹) 0 0).toReal
  have hInt (n : ℕ) : Integrable (F n) ν := canonicalTerminalCount_integrable B A hA _ ν
  change (∫ p, _ ∂ν) ≤ _
  simp_rw [canonicalTerminalCount_shortCycle_eq_sum]
  rw [integral_finsetSum _ (fun n _ ↦ hInt n)]
  calc
    _ ≤ ∑ n ∈ Finset.range (min B.particles P),
        (volume : Measure (Torus b.side)).real A * K n * Real.exp (μ * (n + 1 : ℕ) / T.val) := by
      apply Finset.sum_le_sum
      intro n hn
      have hnB : n + 1 ≤ B.particles := (Finset.mem_range.mp hn).trans_le (min_le_left _ _)
      apply (integral_exchangeFilling_tiltedTerminalCount_length_le B v T hA hD hs n hnB hZj).trans
      exact mul_le_mul_of_nonneg_left
        (exchangeFilling_staticField_activeDeletionRatio_le b v T hf hC (-s) μ j n hnB hZ hActive)
        (mul_nonneg measureReal_nonneg ENNReal.toReal_nonneg)
    _ ≤ _ := by
      simp only [K, Finset.mul_sum, mul_assoc]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun _ hn ↦ Finset.mem_range.mpr ((Finset.mem_range.mp hn).trans_le (min_le_right _ _)))
        (fun _ _ _ ↦ by positivity)

end
end BoseEinstein
