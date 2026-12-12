import BoseEinstein.OpenArmCanonicalSubperiodProjectedDiameter
import BoseEinstein.FreePathCoverTail
import BoseEinstein.SingletonFreeLaw

/-! # The localized terminal suffix tail under the free singleton law -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Classical

open private measurable_canonicalSubperiodDiameterLoss integral_bounded_on_liftedBranch
  from BoseEinstein.OpenArmCanonicalSurvivingDiagonalLower

noncomputable section

set_option synthInstance.maxSize 512

private def scaledSingletonIncrements (t : ℝ) (w : CoordinatePaths 1) : HalfIncrementPath :=
  fun j ↦ Real.sqrt (2 * t) • w (0, j)

private theorem measurePreserving_scaledSingletonIncrements (t : ℝ) :
    MeasurePreserving (scaledSingletonIncrements t) (coordinateWiener 1) (freeHalfIncrementLaw t) := by
  let e : Fin 3 ≃ Fin 1 × Fin 3 :=
    { toFun := fun j ↦ (0, j)
      invFun := Prod.snd
      left_inv := fun _ ↦ rfl
      right_inv := fun j ↦ Prod.ext (Subsingleton.elim _ _) rfl }
  let scale (w : HalfIncrementPath) (j : Fin 3) := Real.sqrt (2 * t) • w j
  have hs : Measurable (fun c : C(Time, ℝ) ↦ Real.sqrt (2 * t) • c) := by fun_prop
  have hScale : MeasurePreserving scale (Measure.pi (fun _ : Fin 3 ↦ wiener)) (freeHalfIncrementLaw t) := by
    refine ⟨Measurable.of_eval fun j ↦ hs.comp (measurable_pi_apply j), ?_⟩
    unfold scale freeHalfIncrementLaw freeIncrementCoordinateLaw
    rw [Measure.pi_map_pi (fun _ ↦ hs.aemeasurable)]
  exact hScale.comp (measurePreserving_piCongrLeft (fun _ : Fin 3 ↦ wiener) e.symm)

private def halfIncrementDiameterFail (R : ℝ) : Set HalfIncrementPath :=
  {w | ∃ s u : Time, R < openArmLiftedNorm ((fun j ↦ w j s) - (fun j ↦ w j u))}

private theorem measurableSet_halfIncrementDiameterFail (R : ℝ) : MeasurableSet (halfIncrementDiameterFail R) := by
  have he (s : Time) : Continuous (fun w : HalfIncrementPath ↦ fun j ↦ w j s) :=
    continuous_pi fun j ↦ (continuous_eval_const s).comp (continuous_apply j)
  have hOpen (s u : Time) : IsOpen {w : HalfIncrementPath |
      R < openArmLiftedNorm ((fun j ↦ w j s) - (fun j ↦ w j u))} :=
    isOpen_lt continuous_const (continuous_openArmLiftedNorm.comp ((he s).sub (he u)))
  rw [show halfIncrementDiameterFail R = ⋃ s : Time, ⋃ u : Time, {w : HalfIncrementPath |
    R < openArmLiftedNorm ((fun j ↦ w j s) - (fun j ↦ w j u))} by
    ext w; simp only [halfIncrementDiameterFail, mem_ofPred_eq, mem_iUnion]]
  exact (isOpen_iUnion fun s ↦ isOpen_iUnion fun u ↦ hOpen s u).measurableSet

private theorem exists_freeHalfIncrementLaw_diameter_tail :
    ∃ (c : ℝ) (C : ℝ≥0∞), 0 < c ∧ C < ∞ ∧ ∀ {r R : ℝ}, 0 < r → 0 ≤ R →
      freeHalfIncrementLaw r (halfIncrementDiameterFail R) ≤ C * ENNReal.ofReal (Real.exp (-c * R ^ 2 / r)) := by
  obtain ⟨c, C, hc, hC, hTail⟩ := MarkedSegment.exists_wiener_liftedDiameter_tail
  refine ⟨c, C, hc, hC, ?_⟩
  intro r R hr hR
  rw [← (measurePreserving_scaledSingletonIncrements r).measure_preimage
    (measurableSet_halfIncrementDiameterFail R).nullMeasurableSet]
  refine (measure_mono (t := {w | ∃ s u : Time, R < MarkedSegment.liftedSeparation
      (MarkedSegment.scaledWienerPath r w) s u}) ?_).trans (hTail hr hR)
  rintro w ⟨s, u, h⟩
  have hNorm : openArmLiftedNorm ((fun j ↦ scaledSingletonIncrements r w j s) -
      (fun j ↦ scaledSingletonIncrements r w j u)) =
      MarkedSegment.liftedEuclideanSeparation (MarkedSegment.scaledWienerPath r w) s u := by
    rw [openArmLiftedNorm, EuclideanSpace.norm_eq, MarkedSegment.liftedEuclideanSeparation]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    change ‖(MarkedSegment.scaledWienerPath r w) (0, j) s - (MarkedSegment.scaledWienerPath r w) (0, j) u‖ ^ 2 = _
    rw [Real.norm_eq_abs, sq_abs]
  exact ⟨s, u, (h.trans_eq hNorm).trans_le (MarkedSegment.liftedEuclideanSeparation_le _ _ _)⟩

private theorem freeTrajectory_suffix_fail_imp (L : SideLength) (t : ℝ) (u : Time) (R : ℝ)
    (w : CoordinatePaths 1) (x : Configuration ⟨1, L⟩)
    (h : (freeTrajectory 1 L t w x).comp (suffixTime u) ∈ openArmProjectedDiameterFail L R) :
    (splitIncrementPath u (scaledSingletonIncrements t w)).2 ∈ halfIncrementDiameterFail R := by
  obtain ⟨s, z, h⟩ := h
  let w₀ := scaledSingletonIncrements t w
  let a (k : Time) (j : Fin 3) := w₀ j (suffixTime u k)
  have hT (k : Time) : (freeTrajectory 1 L t w x).comp (suffixTime u) k 0 =
      x 0 + localTorusPositionProject L (a k) := rfl
  rw [hT s, hT z, show torusDistance L (x 0 + localTorusPositionProject L (a s))
      (x 0 + localTorusPositionProject L (a z)) =
        torusDistance L (localTorusPositionProject L (a s)) (localTorusPositionProject L (a z)) from by
          simp only [torusDistance, Pi.add_apply, dist_add_left]] at h
  have hh := h.trans_le (torusDistance_localTorusPositionProject_le L (a s) (a z))
  have hEq : (fun j ↦ (splitIncrementPath u w₀).2 j s) - (fun j ↦ (splitIncrementPath u w₀).2 j z) = a s - a z := by
    funext j
    change w₀ j (suffixTime u s) - w₀ j u - (w₀ j (suffixTime u z) - w₀ j u) =
      w₀ j (suffixTime u s) - w₀ j (suffixTime u z)
    ring
  have hNorm (d : Fin 3 → ℝ) : positionDisplacementNorm d = openArmLiftedNorm d := by
    rw [positionDisplacementNorm, openArmLiftedNorm, EuclideanSpace.norm_eq]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    change d j ^ 2 = ‖d j‖ ^ 2
    rw [Real.norm_eq_abs, sq_abs]
  refine ⟨s, z, ?_⟩
  change R < openArmLiftedNorm ((fun j ↦ (splitIncrementPath u w₀).2 j s) - (fun j ↦ (splitIncrementPath u w₀).2 j z))
  rw [hEq, ← hNorm]
  exact hh

set_option maxHeartbeats 1300000 in
/-- A short terminal suffix has a Gaussian diameter tail conditional on
the terminal point belonging to any measurable region. Integration over
the starting point gives exactly the volume of that region. -/
theorem exists_freePathLaw_terminalSubperiodProjectedDiameter_tail :
    ∃ (c : ℝ) (C : ℝ≥0∞), 0 < c ∧ C < ∞ ∧ ∀ (L : SideLength) {l r : ℝ}
      (hl : 0 < l) (hr : 0 < r) {R : ℝ}, 0 ≤ R → ∀ {Q : Set (Torus L)}, MeasurableSet Q →
      freePathLaw 1 L (l + r) (terminalSubperiodProjectedDiameterEvent L (subperiodCutTime l r hl hr) R Q) ≤
        (volume : Measure (Torus L)) Q * (C * ENNReal.ofReal (Real.exp (-c * R ^ 2 / r))) := by
  obtain ⟨c, C, hc, hC, hTail⟩ := exists_freeHalfIncrementLaw_diameter_tail
  refine ⟨c, C, hc, hC, ?_⟩
  intro L l r hl hr R hR Q hQ
  let t := l + r
  let u := subperiodCutTime l r hl hr
  let B : Box := ⟨1, L⟩
  let E := terminalSubperiodProjectedDiameterEvent L u R Q
  let ν := (volume : Measure (Configuration B))
  let μ := coordinateWiener 1
  let ψ (w : CoordinatePaths 1) := (splitIncrementPath u (scaledSingletonIncrements t w)).2
  let S := ψ ⁻¹' halfIncrementDiameterFail R
  let G (p : CoordinatePaths 1 × Configuration B) := freeTrajectory 1 L t p.1 p.2
  let V := (volume : Measure (Torus L)) Q
  have hE : MeasurableSet E := measurableSet_terminalSubperiodProjectedDiameterEvent L u R hQ
  have hψ : MeasurePreserving ψ μ (freeHalfIncrementLaw r) := by
    have hu : u = splitTime l r hl hr := rfl
    unfold ψ
    rw [hu]
    exact measurePreserving_snd.comp ((measurePreserving_splitIncrementPath hl hr).comp
      (measurePreserving_scaledSingletonIncrements t))
  have hS : MeasurableSet S := hψ.measurable (measurableSet_halfIncrementDiameterFail R)
  have hG : Measurable G := (freeTrajectory_continuous 1 L t).measurable
  have hSection (w : CoordinatePaths 1) : ν {x | G (w, x) ∈ E} ≤ S.indicator (fun _ ↦ V) w := by
    by_cases hw : w ∈ S
    · rw [indicator_of_mem hw]
      let a : Torus L := localTorusPositionProject L (fun j ↦ scaledSingletonIncrements t w j 1)
      have hm : MeasurePreserving (fun x : Configuration B ↦ x 0 + a) ν volume :=
        (measurePreserving_torus_translate_singleton L a).comp (measurePreserving_singletonConfiguration_apply B)
      have hSet : {x : Configuration B | G (w, x) ∈ E} ⊆ (fun x : Configuration B ↦ x 0 + a) ⁻¹' Q := by
        intro x hx
        exact hx.1
      exact (measure_mono hSet).trans_eq (hm.measure_preimage hQ.nullMeasurableSet)
    · rw [indicator_of_notMem hw]
      have hEmpty : {x : Configuration B | G (w, x) ∈ E} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro x hx
        exact hw (freeTrajectory_suffix_fail_imp L t u R w x hx.2)
      exact le_of_eq (by rw [hEmpty, measure_empty])
  change (μ.prod ν).map G E ≤ _
  rw [Measure.map_apply hG hE, Measure.prod_apply (hE.preimage hG)]
  refine (lintegral_mono hSection).trans ?_
  rw [lintegral_indicator_const hS, hψ.measure_preimage (measurableSet_halfIncrementDiameterFail R).nullMeasurableSet]
  exact mul_le_mul' le_rfl (hTail hr hR)

set_option maxHeartbeats 1300000 in
/-- In the dilute hard-sphere regime the actual canonical diameter loss,
normalized by the region volume, is exponentially small uniformly in box
size. The bound uses the full interaction through the singleton factorial
comparison and does not broaden the interaction-free part of the bath. -/
theorem exists_uniform_canonicalSubperiodDiameterLoss_gaussian
    (a : {a : ℝ // 0 < a}) (T : Temperature) {D : ℝ} (hD : 0 < D) (hDilute : 8 * D * (20 * a.val) ^ 3 ≤ 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (b : Box), 20 * a.val ≤ b.side.val → 1 ≤ b.side.val →
      (b.particles : ℝ) ≤ D * b.volume → ∀ {l r : ℝ}, 0 < l → ∀ hr : 0 < r, l + r = T.val⁻¹ / 2 →
      ∀ {radius : ℝ}, 0 ≤ radius → radius / 8 < b.side.val / 2 →
      ∀ (regularity clearance : ℝ) (anchorCap visitorCap : ℕ) {Q : Set (Torus b.side)}, MeasurableSet Q →
      0 < (volume : Measure (Torus b.side)).real Q →
      canonicalSubperiodBranchAverage b (.hardSphere a) T l hr (fun _ _ p ↦
        (canonicalSubperiodDiameterLoss b r radius regularity clearance anchorCap visitorCap Q p : ℝ) /
          (volume : Measure (Torus b.side)).real Q) ≤ C * Real.exp (-c * radius ^ 2 / r) := by
  obtain ⟨c, C, hc, hC, hTail⟩ := exists_freePathLaw_terminalSubperiodProjectedDiameter_tail
  obtain ⟨K, hK, hDom⟩ := exists_uniform_hardSphereHalfFactorialDomination a T hD hDilute
  refine ⟨c / 64, 1 + 2 * K * C.toReal, by positivity, by positivity, ?_⟩
  intro b hL hSide hN l r hl hr ht radius hRad hScale regularity clearance anchorCap visitorCap Q hQ hVol
  let μ := canonicalSubperiodLiftedMeasure b (.hardSphere a) T l hr
  let f := canonicalSubperiodDiameterLoss b r radius regularity clearance anchorCap visitorCap Q
  let vol := (volume : Measure (Torus b.side)).real Q
  let V := (volume : Measure (Torus b.side)) Q
  let A := terminalSubperiodProjectedDiameterEvent b.side (subperiodCutTime l r hl hr) (radius / 8) Q
  let e := Real.exp (-c * (radius / 8) ^ 2 / r)
  have hF : Measurable f := measurable_canonicalSubperiodDiameterLoss b r radius regularity clearance anchorCap visitorCap hQ
  have hf (τ σ : Equiv.Perm (Fin b.particles)) : Integrable (fun p ↦ (f p : ℝ) / vol)
      (canonicalSubperiodLiftedBranchMeasure b (.hardSphere a) l hr τ σ) := by
    refine integral_bounded_on_liftedBranch b (.hardSphere a) hl hr τ σ
      (((measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).comp hF).div_const vol) (M := (b.particles : ℝ) / vol) ?_
    intro p
    have hp : f p ≤ b.particles := (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
    rw [Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) hVol.le)]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hp) hVol.le
  rw [canonicalSubperiodBranchAverage_eq_integral b (.hardSphere a) T hr (fun p ↦ (f p : ℝ) / vol) hf]
  have hLoss : (∫⁻ p, (f p : ℝ≥0∞) ∂μ) ≤ 2 * ENNReal.ofReal K * (V * (C * ENNReal.ofReal e)) := by
    calc
      _ ≤ 2 * canonicalHalfFactorialPathMeasure b (.hardSphere a) T 1 A :=
        lintegral_canonicalSubperiodDiameterLoss_le_halfFactorial b (.hardSphere a) T
          hl hr ht hRad hScale regularity clearance anchorCap visitorCap hQ
      _ ≤ 2 * ENNReal.ofReal K * freePathLaw 1 b.side (T.val⁻¹ / 2) A := by
        have hh := (hDom b hL hSide hN 1) A
        rw [pow_one, Measure.smul_apply, smul_eq_mul] at hh
        rw [mul_assoc]
        exact mul_le_mul' le_rfl hh
      _ ≤ _ := by
        rw [← ht]
        exact mul_le_mul' le_rfl (hTail b.side hl hr (by positivity) hQ)
  have hTop : 2 * ENNReal.ofReal K * (V * (C * ENNReal.ofReal e)) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top (measure_ne_top (volume : Measure (Torus b.side)) Q)
        (ENNReal.mul_ne_top hC.ne ENNReal.ofReal_ne_top))
  have hfN : Measurable (fun p ↦ (f p : ℝ≥0∞)) := (measurable_of_countable (fun n : ℕ ↦ (n : ℝ≥0∞))).comp hF
  have hR := integral_toReal (μ := μ) hfN.aemeasurable
    (Filter.Eventually.of_forall fun p ↦ ENNReal.natCast_lt_top (n := f p))
  have hReal : (∫ p, (f p : ℝ) ∂μ) ≤ 2 * K * (vol * (C.toReal * e)) := by
    have h := ENNReal.toReal_mono hTop hLoss
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hK.le, ENNReal.toReal_ofReal (Real.exp_nonneg _)] at h
    exact (by simpa only [ENNReal.toReal_natCast] using hR :
      (∫ p, (f p : ℝ) ∂μ) = (∫⁻ p, (f p : ℝ≥0∞) ∂μ).toReal).trans_le h
  change (∫ p, (f p : ℝ) / vol ∂μ) ≤ _
  rw [integral_div]
  have he : e = Real.exp (-(c / 64) * radius ^ 2 / r) := by
    unfold e
    congr 1
    ring
  rw [← he]
  apply (div_le_iff₀ hVol).mpr
  exact hReal.trans (by nlinarith [mul_nonneg hVol.le (Real.exp_nonneg (-c * (radius / 8) ^ 2 / r))])

end
end BoseEinstein
