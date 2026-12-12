import BoseEinstein.LocalCubeCoercivity
import BoseEinstein.LocalCubePoincare
import BoseEinstein.LocalCubeSobolevSix
import BoseEinstein.LocalPotentialMass

/-!
# One-partner coercivity for a smooth wave on a cube
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

private theorem memLp_of_integrable_nonneg_rpow {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} {p : ℝ} (hp : 0 < p) (hf : AEStronglyMeasurable f μ) (hf₀ : ∀ x, 0 ≤ f x)
    (hfp : Integrable (fun x ↦ f x ^ p) μ) : MemLp f (ENNReal.ofReal p) μ := by
  apply (integrable_norm_rpow_iff hf (by simpa using hp) ENNReal.ofReal_ne_top).1
  simpa only [ENNReal.toReal_ofReal hp.le, Real.norm_of_nonneg (hf₀ _)] using hfp

private theorem cube_centeredDerivative {w : (Fin 3 → ℝ) → ℂ} (hw : ContDiff ℝ 1 w) (c : ℂ) :
    fderiv ℝ (fun x ↦ w x - c) = fderiv ℝ w := by
  funext x
  exact ((hw.differentiable one_ne_zero x).hasFDerivAt.sub_const c).fderiv

set_option maxHeartbeats 1500000 in
/-- The potential-weighted fluctuation is controlled by the derivative norm
and the three-halves norm of the potential. -/
theorem integral_localClosedCube_weightedFluctuation (o : Fin 3 → ℝ) {l : ℝ} (hl : 0 < l)
    (w : (Fin 3 → ℝ) → ℂ) (hw : ContDiff ℝ 1 w) (V : (Fin 3 → ℝ) → ℝ)
    (hV₀ : ∀ x, 0 ≤ V x) (hV : Measurable V)
    (hVp : IntegrableOn (fun x ↦ V x ^ (3 / 2 : ℝ)) (localClosedCube o l)) :
    let c := ∫ x, w x ∂localCubeProbability o l
    (∫ x in localClosedCube o l, V x * ‖w x - c‖ ^ 2) ≤
      (∫ x in localClosedCube o l, V x ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) *
        (49 * ∫ x in localClosedCube o l, ‖fderiv ℝ w x‖ ^ 2) := by
  let Q := localClosedCube o l
  let μ := (volume : Measure (Fin 3 → ℝ)).restrict Q
  let c := ∫ x, w x ∂localCubeProbability o l
  let v (x : Fin 3 → ℝ) := w x - c
  let D := ∫ x, ‖v x‖ ^ 2 ∂μ
  let K := ∫ x, ‖fderiv ℝ w x‖ ^ 2 ∂μ
  let A := ∫ x, ‖v x‖ ^ 6 ∂μ
  have hv : ContDiff ℝ 1 v := hw.sub contDiff_const
  have hK₀ : 0 ≤ K := integral_nonneg (fun _ ↦ sq_nonneg _)
  have hA₀ : 0 ≤ A := integral_nonneg (fun _ ↦ by positivity)
  have hP : D ≤ 9 * l ^ 2 * K := integral_localClosedCube_poincare o hl w hw
  have hL6 := integral_cube_sobolev_six o hl v hv
  change A ^ (1 / 6 : ℝ) ≤ Real.sqrt D / l + 4 * Real.sqrt (∫ x, ‖fderiv ℝ v x‖ ^ 2 ∂μ) at hL6
  rw [cube_centeredDerivative hw c] at hL6
  have hD : Real.sqrt D / l ≤ 3 * Real.sqrt K := by
    apply (div_le_iff₀ hl).2
    calc
      _ ≤ Real.sqrt (9 * l ^ 2 * K) := Real.sqrt_le_sqrt hP
      _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9),
                   Real.sqrt_sq hl.le, show Real.sqrt 9 = 3 by norm_num]; ring
  have hA6 : A ^ (1 / 6 : ℝ) ≤ 7 * Real.sqrt K := by
    linarith only [hL6, hD]
  have hA3 : A ^ (1 / 3 : ℝ) ≤ 49 * K := by
    have hSq := pow_le_pow_left₀ (Real.rpow_nonneg hA₀ _) hA6 2
    have heq : (A ^ (1 / 6 : ℝ)) ^ 2 = A ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hA₀, show (1 / 6 : ℝ) * 2 = 1 / 3 by norm_num]
    rw [heq, mul_pow, Real.sq_sqrt hK₀] at hSq
    norm_num at hSq ⊢
    exact hSq
  let g (x : Fin 3 → ℝ) := ‖v x‖ ^ 2
  have hg : Continuous g := hv.continuous.norm.pow 2
  have hg₀ (x : Fin 3 → ℝ) : 0 ≤ g x := sq_nonneg _
  have hgPow (x : Fin 3 → ℝ) : g x ^ (3 : ℝ) = ‖v x‖ ^ 6 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    change (‖v x‖ ^ 2) ^ 3 = _
    ring
  have hgInt : Integrable (fun x ↦ g x ^ (3 : ℝ)) μ := by
    simp_rw [hgPow]
    exact (hv.continuous.norm.pow 6).continuousOn.integrableOn_compact (isCompact_localClosedCube o l)
  have hp : Real.HolderConjugate (3 / 2) 3 := by rw [Real.holderConjugate_iff]; norm_num
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg hp (Eventually.of_forall hV₀) (Eventually.of_forall hg₀)
    (memLp_of_integrable_nonneg_rpow hp.pos hV.aestronglyMeasurable hV₀ hVp)
    (memLp_of_integrable_nonneg_rpow hp.symm.pos hg.aestronglyMeasurable hg₀ hgInt)
  simp only [hgPow, show (1 : ℝ) / (3 / 2) = 2 / 3 by norm_num] at hH
  exact hH.trans (mul_le_mul_of_nonneg_left hA3 (Real.rpow_nonneg (integral_nonneg (fun x ↦
    Real.rpow_nonneg (hV₀ x) _)) _))

/-- The localized inverse-square radial potential around one partner. -/
def localScaledRadialPotential (f : ℝ → ℝ) (u : ℝ) (y x : Fin 3 → ℝ) : ℝ :=
  (u ^ 2)⁻¹ * f (positionDisplacementNorm (x - y) / u)

theorem integrable_localScaledRadialPotential (f : ℝ → ℝ) {u : ℝ} (hu : 0 < u)
    (y : Fin 3 → ℝ) (hf : Integrable (fun x ↦ f (positionDisplacementNorm x))) :
    Integrable (localScaledRadialPotential f u y) := by
  let F (x : Fin 3 → ℝ) := f (positionDisplacementNorm x)
  have heq (x : Fin 3 → ℝ) : f (positionDisplacementNorm x / u) = F (u⁻¹ • x) := by
    change _ = f (positionDisplacementNorm (u⁻¹ • x))
    rw [positionDisplacementNorm_smul _ _ (inv_nonneg.2 hu.le), div_eq_mul_inv, mul_comm]
  have hInt := (hf.comp_smul (inv_ne_zero hu.ne')).const_mul ((u ^ 2)⁻¹)
  have h := (measurePreserving_add_right (volume : Measure (Fin 3 → ℝ)) (-y)).integrable_comp_of_integrable hInt
  change Integrable (fun x : Fin 3 → ℝ ↦ (u ^ 2)⁻¹ * F (u⁻¹ • (x + -y))) at h
  change Integrable (fun x : Fin 3 → ℝ ↦ (u ^ 2)⁻¹ * f (positionDisplacementNorm (x - y) / u))
  simpa only [heq, sub_eq_add_neg] using h

/-- Centering a dilated potential on a partner preserves its total mass. -/
theorem integral_localScaledRadialPotential (f : ℝ → ℝ) {u : ℝ} (hu : 0 < u)
    (y : Fin 3 → ℝ) (hf : Measurable f) :
    (∫ x, localScaledRadialPotential f u y x) =
      u * ∫ x : Fin 3 → ℝ, f (positionDisplacementNorm x) := by
  let G (x : Fin 3 → ℝ) := (u ^ 2)⁻¹ * f (positionDisplacementNorm x / u)
  have hG : Measurable G := measurable_const.mul
    (hf.comp (continuous_positionDisplacementNorm.div_const u).measurable)
  have hShift := measurePreserving_add_right (volume : Measure (Fin 3 → ℝ)) (-y)
  have h := integral_map (μ := volume) hShift.measurable.aemeasurable hG.aestronglyMeasurable
  rw [hShift.map_eq] at h
  calc
    _ = ∫ x, G (x + -y) := by simp only [localScaledRadialPotential, G, sub_eq_add_neg]
    _ = ∫ x, G x := h.symm
    _ = _ := integral_localRadialPotential_dilation f hu

private theorem localScaledRadialPotential_rpow (f : ℝ → ℝ) (hf₀ : ∀ r, 0 ≤ f r) {u : ℝ}
    (hu : 0 < u) (y x : Fin 3 → ℝ) :
    localScaledRadialPotential f u y x ^ (3 / 2 : ℝ) =
      (u ^ 3)⁻¹ * f (positionDisplacementNorm (x - y) / u) ^ (3 / 2 : ℝ) := by
  have hcoef : ((u ^ 2)⁻¹ : ℝ) ^ (3 / 2 : ℝ) = (u ^ 3)⁻¹ := by
    rw [Real.inv_rpow (sq_nonneg u)]
    congr 1
    calc
      _ = u ^ ((2 : ℝ) * (3 / 2)) := by rw [Real.rpow_mul hu.le, Real.rpow_two]
      _ = _ := by rw [show (2 : ℝ) * (3 / 2) = (3 : ℕ) by norm_num, Real.rpow_natCast]
  rw [localScaledRadialPotential, Real.mul_rpow (inv_nonneg.2 (sq_nonneg u)) (hf₀ _), hcoef]

private theorem integrable_localScaledRadialPotential_rpow (f : ℝ → ℝ) (hf₀ : ∀ r, 0 ≤ f r)
    {u : ℝ} (hu : 0 < u) (y : Fin 3 → ℝ)
    (hf : Integrable (fun x ↦ f (positionDisplacementNorm x) ^ (3 / 2 : ℝ))) :
    Integrable (fun x ↦ localScaledRadialPotential f u y x ^ (3 / 2 : ℝ)) := by
  have h := (integrable_localScaledRadialPotential (fun r ↦ f r ^ (3 / 2 : ℝ)) hu y hf).const_mul u⁻¹
  simp_rw [localScaledRadialPotential_rpow f hf₀ hu, localScaledRadialPotential] at h ⊢
  convert h using 1
  funext x
  rw [← mul_assoc]
  congr 1
  field_simp [hu.ne']

/-- The integral of the three-halves power is unchanged by the physical
inverse-square dilation of a radial potential. -/
theorem integral_localScaledRadialPotential_rpow (f : ℝ → ℝ) (hf₀ : ∀ r, 0 ≤ f r)
    {u : ℝ} (hu : 0 < u) (y : Fin 3 → ℝ) (hf : Measurable f) :
    (∫ x, localScaledRadialPotential f u y x ^ (3 / 2 : ℝ)) =
      ∫ x : Fin 3 → ℝ, f (positionDisplacementNorm x) ^ (3 / 2 : ℝ) := by
  let F (x : Fin 3 → ℝ) := f (positionDisplacementNorm x) ^ (3 / 2 : ℝ)
  let G (x : Fin 3 → ℝ) := F (u⁻¹ • x)
  have hG : Measurable G := ((hf.comp continuous_positionDisplacementNorm.measurable).pow_const _).comp
    (continuous_const_smul _).measurable
  have heq (x : Fin 3 → ℝ) : f (positionDisplacementNorm (x - y) / u) ^ (3 / 2 : ℝ) = G (x + -y) := by
    change _ = f (positionDisplacementNorm (u⁻¹ • (x + -y))) ^ (3 / 2 : ℝ)
    rw [positionDisplacementNorm_smul _ _ (inv_nonneg.2 hu.le), ← sub_eq_add_neg, div_eq_mul_inv, mul_comm]
  have hShift := measurePreserving_add_right (volume : Measure (Fin 3 → ℝ)) (-y)
  have hTrans : (∫ x, G (x + -y)) = ∫ x, G x := by
    have h := integral_map (μ := volume) hShift.measurable.aemeasurable hG.aestronglyMeasurable
    rw [hShift.map_eq] at h
    exact h.symm
  have hDim : Module.finrank ℝ (Fin 3 → ℝ) = 3 := by simp
  have hScale := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (Fin 3 → ℝ)) F hu.le
  rw [hDim, smul_eq_mul] at hScale
  change (∫ x, G x) = u ^ 3 * ∫ x, F x at hScale
  simp_rw [localScaledRadialPotential_rpow f hf₀ hu, heq]
  rw [integral_const_mul, hTrans, hScale, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hu.ne'), one_mul]

/-- In a cube containing the partner, the mass bound and the critical
potential norm give one-partner coercivity with scale-independent constants. -/
theorem localCube_coercivity_radial (o y : Fin 3 → ℝ) {l u R : ℝ}
    (hl : 0 < l) (hu : 0 < u) (hul : u ≤ l) (hy : y ∈ localClosedCube o l)
    (hR : u * R ≤ l / 2) (f : ℝ → ℝ) (hf : Measurable f) (hf₀ : ∀ r, 0 ≤ f r)
    (hSupp : ∀ r, R < r → f r = 0)
    (hInt : Integrable (fun x ↦ f (positionDisplacementNorm x)))
    (hIntₚ : Integrable (fun x ↦ f (positionDisplacementNorm x) ^ (3 / 2 : ℝ)))
    (hPos : 0 < ∫ x : Fin 3 → ℝ, f (positionDisplacementNorm x))
    (w : (Fin 3 → ℝ) → ℂ) (hw : ContDiff ℝ 1 w) :
    let Q := localClosedCube o l
    let c₀ := (∫ x : Fin 3 → ℝ, f (positionDisplacementNorm x)) / 8
    let C₁ := 49 * (∫ x : Fin 3 → ℝ, f (positionDisplacementNorm x) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ)
    (u / l ^ 3) * (∫ x in Q, ‖w x‖ ^ 2) ≤
      (4 / c₀) * (∫ x in Q, localScaledRadialPotential f u y x * ‖w x‖ ^ 2) +
        (4 * C₁ / c₀ + 18) * ∫ x in Q, ‖fderiv ℝ w x‖ ^ 2 := by
  let Q := localClosedCube o l
  let μ := (volume : Measure (Fin 3 → ℝ)).restrict Q
  let c := ∫ x, w x ∂localCubeProbability o l
  let V := localScaledRadialPotential f u y
  let fₛ (r : ℝ) := (u ^ 2)⁻¹ * f (r / u)
  let c₀ := (∫ x : Fin 3 → ℝ, f (positionDisplacementNorm x)) / 8
  let C₁ := 49 * (∫ x : Fin 3 → ℝ, f (positionDisplacementNorm x) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ)
  let K := ∫ x, ‖fderiv ℝ w x‖ ^ 2 ∂μ
  have hQ := isCompact_localClosedCube o l
  let _ : IsFiniteMeasure μ := ⟨by rw [show μ univ = volume Q from Measure.restrict_apply_univ Q]; exact hQ.measure_lt_top⟩
  have hVol : μ.real univ = l ^ 3 := by
    rw [measureReal_def, show μ univ = volume Q from Measure.restrict_apply_univ Q,
      volume_localClosedCube o hl.le, ENNReal.toReal_ofReal (pow_nonneg hl.le _)]
  have hV₀ (x : Fin 3 → ℝ) : 0 ≤ V x := mul_nonneg (inv_nonneg.2 (sq_nonneg u)) (hf₀ _)
  have hV : Measurable V := measurable_const.mul (hf.comp
    (((continuous_positionDisplacementNorm.comp (continuous_id.sub continuous_const)).div_const u).measurable))
  have hVInt : Integrable V := integrable_localScaledRadialPotential f hu y hInt
  have hVp : Integrable (fun x ↦ V x ^ (3 / 2 : ℝ)) :=
    integrable_localScaledRadialPotential_rpow f hf₀ hu y hIntₚ
  have hWV {g : (Fin 3 → ℝ) → ℝ} (hg : Continuous g) : Integrable (fun x ↦ V x * g x) μ := by
    obtain ⟨M, hM⟩ := hQ.bddAbove_image hg.norm.continuousOn
    exact hVInt.integrableOn.mul_bdd hg.aestronglyMeasurable (by
      filter_upwards [ae_restrict_mem hQ.measurableSet] with x hx
      exact hM ⟨x, hx, rfl⟩)
  have hMass : c₀ * u ≤ ∫ x, V x ∂μ := by
    have hs : Integrable (fun x ↦ fₛ (positionDisplacementNorm x)) := by
      have h := integrable_localScaledRadialPotential f hu 0 hInt
      change Integrable (fun x : Fin 3 → ℝ ↦ (u ^ 2)⁻¹ * f (positionDisplacementNorm (x - 0) / u)) at h
      simpa only [sub_zero] using h
    have h := radialPotential_cube_mass_ge o y (fun j ↦ hy j (mem_univ j)) hR fₛ
      (measurable_const.mul (hf.comp (continuous_id.div_const u).measurable))
      (fun r ↦ mul_nonneg (inv_nonneg.2 (sq_nonneg u)) (hf₀ _))
      (fun r hr ↦ by
        change (u ^ 2)⁻¹ * f (r / u) = 0
        rw [hSupp _ ((lt_div_iff₀ hu).2 (by linarith only [hr])), mul_zero]) hs
    change (∫ x : Fin 3 → ℝ, (u ^ 2)⁻¹ * f (positionDisplacementNorm x / u)) / 8 ≤ ∫ x, V x ∂μ at h
    rw [integral_localRadialPotential_dilation f hu] at h
    exact (show c₀ * u = (u * ∫ x : Fin 3 → ℝ, f (positionDisplacementNorm x)) / 8 by dsimp only [c₀]; ring)
      ▸ h
  have hWF : (∫ x, V x * ‖w x - c‖ ^ 2 ∂μ) ≤ C₁ * K := by
    have h := integral_localClosedCube_weightedFluctuation o hl w hw V hV₀ hV hVp.integrableOn
    change (∫ x, V x * ‖w x - c‖ ^ 2 ∂μ) ≤ (∫ x, V x ^ (3 / 2 : ℝ) ∂μ) ^ (2 / 3 : ℝ) * (49 * K) at h
    have hI := setIntegral_le_integral (s := Q) hVp
      (Eventually.of_forall (fun x ↦ Real.rpow_nonneg (hV₀ x) _))
    change (∫ x, V x ^ (3 / 2 : ℝ) ∂μ) ≤ ∫ x, V x ^ (3 / 2 : ℝ) at hI
    rw [integral_localScaledRadialPotential_rpow f hf₀ hu y hf] at hI
    refine h.trans ((mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (integral_nonneg (fun x ↦
      Real.rpow_nonneg (hV₀ x) _)) hI (by norm_num)) (by dsimp only [K]; positivity)).trans_eq ?_)
    dsimp only [C₁]
    ring
  have h₀ : 0 < c₀ := div_pos hPos (by norm_num)
  have hK : 0 ≤ K := integral_nonneg (fun _ ↦ sq_nonneg _)
  have h := localCube_coercivity_of_fluctuation μ w V c hl hu hul h₀ (by norm_num : 0 ≤ (9 : ℝ))
    hK hVol (Eventually.of_forall hV₀) hVInt.integrableOn
    (hWV (hw.continuous.norm.pow 2)) (hWV ((hw.continuous.sub continuous_const).norm.pow 2))
    ((hw.continuous.norm.pow 2).continuousOn.integrableOn_compact hQ)
    (((hw.continuous.sub continuous_const).norm.pow 2).continuousOn.integrableOn_compact hQ)
    hMass hWF (integral_localClosedCube_poincare o hl w hw)
  simpa only [show (2 : ℝ) * 9 = 18 by norm_num] using h

end
end BoseEinstein
