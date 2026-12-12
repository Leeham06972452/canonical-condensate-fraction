import BoseEinstein.WarmQuarterThermalCycleInsertion
import BoseEinstein.WarmQuarterActiveCycleRatio
import BoseEinstein.SparseProbeFixedReadout
import BoseEinstein.SparseFieldWholePeriodCutWeight

/-! Local thermal restoration and the repulsive pressure at the same field. -/

namespace BoseEinstein

open Classical MeasureTheory Set ProbabilityTheory OAI.HardSphere OAI.HardSphere.Wiener
open OAI.HardSphere.PathCutoff
open scoped ENNReal

noncomputable section

/-- The proposal uses the actual field-tilted bath and an independent,
uniformly rooted zero-winding cycle. -/
def warmQuarterCycleProposalLaw (b : Box) (v : Interaction) (T : Temperature)
    (D : Set (Torus b.side)) (strength : ℝ) (n : ℕ) :
    Measure (CanonicalLoopSample (b.withParticles (b.particles - (n + 1))) ×
      LoopPathSample (b.withParticles (n + 1))) :=
  (canonicalStaticFieldTiltedLaw (b.withParticles (b.particles - (n + 1))) v T (D.indicator 1) (-strength)).prod
    (zeroWindingCycleLaw b (T.val⁻¹ / 2) (Nat.succ_pos n))

/-- The complement inside the root event is precisely the contact loss. -/
def warmQuarterCycleInsertionLoss (b : Box) (v : Interaction) (T : Temperature)
    (A : Set (Torus b.side)) (n : ℕ) :
    Set (CanonicalLoopSample (b.withParticles (b.particles - (n + 1))) ×
      LoopPathSample (b.withParticles (n + 1))) :=
  ((fun p ↦ closedCycleRootPosition (b.withParticles (n + 1)) 0 p.2) ⁻¹' A) ∩
    (separatedBathAndCycle b v (T.val⁻¹ / 2) (b.particles - (n + 1)) (n + 1))ᶜ

private theorem warmQuarterCycle_nonneg_partitionMass (b : Box) (v : Interaction) (T : Temperature)
    {D : Set (Torus b.side)} (hD : MeasurableSet D) {strength : ℝ} (hs : 0 ≤ strength)
    (hZ : 0 < interactionPartitionFunction b v T) :
    let Z := canonicalStaticFieldLoopMeasure b v T (D.indicator 1) (-strength) univ
    Z ≠ 0 ∧ Z ≠ ∞ := by
  intro Z
  have hf : Measurable (D.indicator (1 : Torus b.side → ℝ)) := measurable_const.indicator hD
  have hC (x : Torus b.side) : |D.indicator (1 : Torus b.side → ℝ) x| ≤ 1 := by
    by_cases hx : x ∈ D <;> simp [hx]
  let _ := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  have hQ := staticFieldPartitionRatio_pos (canonicalLoopMeasure b v T)
    (measurable_canonicalStaticFieldOccupation b T hf) (abs_canonicalStaticFieldOccupation_le b T hC)
    (-strength / T.val)
  refine ⟨?_, ?_⟩
  · change canonicalStaticFieldLoopMeasure b v T (D.indicator 1) (-strength) univ ≠ 0
    rw [canonicalStaticFieldLoopMeasure_univ b v T hf hC hZ]
    exact (ENNReal.ofReal_pos.mpr (mul_pos hZ hQ)).ne'
  · rw [show Z = _ from (exchangeFilling_longProbe_fieldPartition_eq b v T hD strength).symm]
    exact longProbe_fieldPartition_ne_top b v T D hs

set_option maxHeartbeats 1500000 in
/-- Normalizing both physical sectors gives the local exact-length count in
terms of the true tilted deletion ratio and separated zero-winding proposals. -/
theorem warmQuarter_integral_tiltedTerminalCount_length_ge
    (b : Box) (v : Interaction) (T : Temperature) {D A : Set (Torus b.side)}
    (hD : MeasurableSet D) (hA : MeasurableSet A) {strength : ℝ} (hs : 0 ≤ strength)
    (n : ℕ) (hn : n + 1 ≤ b.particles) (hZ : 0 < interactionPartitionFunction b v T)
    (hBath : 0 < interactionPartitionFunction (b.withParticles (b.particles - (n + 1))) v T) :
    let Y := longProbe_fieldSectorPartition b v T D strength
    let accepted := (warmQuarterCycleProposalLaw b v T D strength n) (warmQuarterCycleInsertionEvent b v T A n)
    Real.exp (-strength * ((n + 1 : ℕ) * T.val⁻¹)) * euclideanCycleReturnWeight b T (n + 1) *
      (Y (b.particles - (n + 1)) / Y b.particles) * accepted.toReal ≤
      ∫ p, canonicalTerminalCount b A (fun i ↦ {σ | rootedCycleLength σ i = n + 1}) p
        ∂canonicalStaticFieldTiltedLaw b v T (D.indicator 1) (-strength) := by
  intro Y accepted
  let B := b.withParticles (b.particles - (n + 1))
  let f : Torus b.side → ℝ := D.indicator 1
  let M := canonicalStaticFieldLoopMeasure b v T f (-strength)
  let Mb := canonicalStaticFieldLoopMeasure B v T f (-strength)
  let ν := canonicalStaticFieldTiltedLaw b v T f (-strength)
  let νb := canonicalStaticFieldTiltedLaw B v T f (-strength)
  let cycle := zeroWindingCycleLaw b (T.val⁻¹ / 2) (Nat.succ_pos n)
  let S := warmQuarterCycleInsertionEvent b v T A n
  let G := canonicalTerminalCount b A (fun i ↦ {σ | rootedCycleLength σ i = n + 1})
  let X := ENNReal.ofReal (Real.exp (-strength * ((n + 1 : ℕ) * T.val⁻¹)))
  let d := ENNReal.ofReal (euclideanCycleReturnWeight b T (n + 1))
  have hf : Measurable f := measurable_const.indicator hD
  have hC (x : Torus b.side) : |f x| ≤ 1 := by by_cases hx : x ∈ D <;> simp [f, hx]
  obtain ⟨hM, _⟩ := warmQuarterCycle_nonneg_partitionMass b v T hD hs hZ
  obtain ⟨hMb, hMbTop⟩ := warmQuarterCycle_nonneg_partitionMass B v T hD hs hBath
  let _ := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_staticFieldTiltedLaw _
    (measurable_canonicalStaticFieldOccupation b T hf) (abs_canonicalStaticFieldOccupation_le b T hC) _
  have hν : ν = (M univ)⁻¹ • M := canonicalStaticFieldTiltedLaw_eq_normalize b v T hf hC hZ _
  have hνb : νb = (Mb univ)⁻¹ • Mb := canonicalStaticFieldTiltedLaw_eq_normalize B v T hf hC hBath _
  have hAcc : (Mb univ) * accepted = (Mb.prod cycle) S := by
    change (Mb univ) * (νb.prod cycle) S = _
    rw [hνb, Measure.prod_smul_left, Measure.smul_apply, smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel hMb hMbTop, one_mul]
  have h := warmQuarter_lintegral_tiltedTerminalCount_length_ge b v T hD hA hs n hn
  change X * d * ((Mb.prod cycle) S) ≤ ∫⁻ p, ENNReal.ofReal (G p) ∂M at h
  rw [← hAcc] at h
  have hBound : X * d * ((Mb univ) / (M univ)) * accepted ≤ ∫⁻ p, ENNReal.ofReal (G p) ∂ν := by
    rw [hν, lintegral_smul_measure, smul_eq_mul]
    exact (show X * d * ((Mb univ) / (M univ)) * accepted = (M univ)⁻¹ * (X * d * ((Mb univ) * accepted)) by
      rw [div_eq_mul_inv]; ac_rfl).trans_le (mul_le_mul' le_rfl h)
  have hG := canonicalTerminalCount_integrable b A hA (fun i ↦ {σ | rootedCycleLength σ i = n + 1}) ν
  have hG₀ (p : CanonicalLoopSample b) : 0 ≤ G p :=
    Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  rw [← ofReal_integral_eq_lintegral_ofReal hG (.of_forall hG₀)] at hBound
  have hReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hBound
  have hInt₀ : 0 ≤ ∫ p, canonicalTerminalCount b A (fun i ↦ {σ | rootedCycleLength σ i = n + 1}) p ∂ν :=
    integral_nonneg hG₀
  rw [ENNReal.toReal_ofReal hInt₀] at hReal
  have hd : 0 ≤ euclideanCycleReturnWeight b T (n + 1) :=
    mul_nonneg b.volume_pos.le (pow_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) _)
  have hBathY : Y (b.particles - (n + 1)) = (Mb univ).toReal :=
    congrArg ENNReal.toReal (exchangeFilling_longProbe_fieldPartition_eq B v T hD strength)
  have hFullY : Y b.particles = (M univ).toReal := by
    have h := congrArg ENNReal.toReal (exchangeFilling_longProbe_fieldPartition_eq b v T hD strength)
    cases b
    exact h
  simpa only [X, d, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_ofReal (Real.exp_nonneg _),
    ENNReal.toReal_ofReal hd, hBathY, hFullY] using hReal

private theorem map_warmQuarter_zeroWindingCycle_root (b : Box) (t : ℝ) (n : ℕ) :
    (zeroWindingCycleLaw b t (Nat.succ_pos n)).map (closedCycleRootPosition (b.withParticles (n + 1)) 0) =
      uniformInsertedRoot b.side := by
  let C := b.withParticles (n + 1)
  let N := (uniformInsertedRoot b.side).prod Bridge.law
  let F := zeroWindingCycleSample b t (Nat.succ_pos n)
  let r := closedCycleRootPosition C 0
  have hF : Measurable F := measurable_zeroWindingCycleSample b t (Nat.succ_pos n)
  have hr : Measurable r := measurable_closedCycleRootPosition C 0
  have hEnd : ∀ᵐ β : Bridge.Noise ∂Bridge.law, ∀ a : Fin 3, β a 0 = 0 :=
    ae_all_iff.mpr fun a ↦
      ((measurePreserving_eval (fun _ : Fin 3 ↦ bridgeLaw) a).quasiMeasurePreserving.ae bridge_endpoints).mono
        fun _ h ↦ h.1
  have hRoot : r ∘ F =ᵐ[N] Prod.fst := by
    filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae hEnd] with p hp
    funext a
    change zeroWindingCyclePos b t (n + 1) p.1 p.2 (meshTime (cycleEvenIdx (0 : Fin (n + 1))) 0) a = p.1 a
    have hTime : meshTime (cycleEvenIdx (0 : Fin (n + 1))) 0 = 0 := by
      apply Subtype.ext
      simp [meshTime, cycleEvenIdx]
    rw [hTime]
    simp [zeroWindingCyclePos, hp a]
  change (N.map F).map r = _
  rw [Measure.map_map hr hF, Measure.map_congr hRoot]
  exact measurePreserving_fst.map_eq

set_option maxHeartbeats 1300000 in
/-- Local contact losses are paid in units of the exact observed root volume.
The remaining mass is measured under the physical tilted bath, without
changing the field or the bridge proposal. -/
theorem warmQuarterCycleInsertion_mass_ge_of_contactLoss
    (b : Box) (v : Interaction) (T : Temperature) {D A : Set (Torus b.side)}
    (hD : MeasurableSet D) (hA : MeasurableSet A) (strength : ℝ) (n : ℕ)
    (hBath : 0 < interactionPartitionFunction (b.withParticles (b.particles - (n + 1))) v T)
    {loss : ℝ} (hLoss₀ : 0 ≤ loss)
    (hLoss : warmQuarterCycleProposalLaw b v T D strength n (warmQuarterCycleInsertionLoss b v T A n) ≤
      ENNReal.ofReal (((volume : Measure (Torus b.side)).real A / b.volume) * loss)) :
    ((volume : Measure (Torus b.side)).real A / b.volume) * (1 - loss) ≤
      (warmQuarterCycleProposalLaw b v T D strength n (warmQuarterCycleInsertionEvent b v T A n)).toReal := by
  let B := b.withParticles (b.particles - (n + 1))
  let C := b.withParticles (n + 1)
  let f : Torus b.side → ℝ := D.indicator 1
  let ν := canonicalStaticFieldTiltedLaw B v T f (-strength)
  let M := zeroWindingCycleLaw b (T.val⁻¹ / 2) (Nat.succ_pos n)
  let P := ν.prod M
  let r := closedCycleRootPosition C 0
  let root : Set (CanonicalLoopSample B × LoopPathSample C) := (r ∘ Prod.snd) ⁻¹' A
  let clear := separatedBathAndCycle b v (T.val⁻¹ / 2) (b.particles - (n + 1)) (n + 1)
  let S := warmQuarterCycleInsertionEvent b v T A n
  let L := warmQuarterCycleInsertionLoss b v T A n
  have hf : Measurable f := measurable_const.indicator hD
  have hC (x : Torus b.side) : |f x| ≤ 1 := by by_cases hx : x ∈ D <;> simp [f, hx]
  let _ := isProbabilityMeasure_canonicalLoopMeasure B v T hBath
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_staticFieldTiltedLaw _
    (measurable_canonicalStaticFieldOccupation B T hf) (abs_canonicalStaticFieldOccupation_le B T hC) _
  let _ : IsProbabilityMeasure P := by unfold P M; infer_instance
  have hr : Measurable r := measurable_closedCycleRootPosition C 0
  have hRoot : P root = ENNReal.ofReal ((volume : Measure (Torus b.side)).real A / b.volume) := by
    have hRect : root = univ ×ˢ (r ⁻¹' A) := by ext p; simp [root]
    rw [hRect, Measure.prod_prod, measure_univ, one_mul, ← Measure.map_apply hr hA]
    change (M.map r) A = _
    rw [show M.map r = _ from map_warmQuarter_zeroWindingCycle_root b _ n, uniformInsertedRoot,
      Measure.smul_apply, smul_eq_mul, ENNReal.ofReal_div_of_pos b.volume_pos,
      measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _), div_eq_mul_inv, mul_comm]
    rfl
  have hClear : MeasurableSet clear := measurableSet_separatedBathAndCycle b v _ _ _
  have hL : MeasurableSet L := ((hr.comp measurable_snd) hA).inter hClear.compl
  have hSep : Disjoint S L := by
    exact Set.disjoint_left.mpr fun _ hp hq ↦ hq.2 hp.1
  have hUnion : S ∪ L = root := by
    ext p
    change (p ∈ clear ∩ root ∨ p ∈ root ∩ clearᶜ) ↔ p ∈ root
    simp only [Set.mem_inter_iff, Set.mem_compl_iff]
    tauto
  have hSum : P S + P L = P root := (measure_union hSep hL).symm.trans (congrArg P hUnion)
  have hSumReal := congrArg ENNReal.toReal hSum
  rw [ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _), hRoot,
    ENNReal.toReal_ofReal (div_nonneg measureReal_nonneg b.volume_pos.le)] at hSumReal
  have hLossReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hLoss
  rw [ENNReal.toReal_ofReal (mul_nonneg (div_nonneg measureReal_nonneg b.volume_pos.le) hLoss₀)] at hLossReal
  change _ ≤ (P S).toReal
  change (P L).toReal ≤ _ at hLossReal
  linarith only [hSumReal, hLossReal]

end
end BoseEinstein
