import BoseEinstein.LocalCubeRadialCoercivity

/-!
# Freezing the low-momentum wave in an occupied cube
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- A bounded radial profile of finite range is integrable in three dimensions. -/
theorem integrable_radialProfile_of_bounded (f : ℝ → ℝ) (hf : Measurable f) {R C : ℝ}
    (hb : ∀ r, ‖f r‖ ≤ C) (hs : ∀ r, R < r → f r = 0) :
    Integrable (fun x ↦ f (positionDisplacementNorm x)) := by
  let B : Set (Fin 3 → ℝ) := univ.pi (fun _ ↦ Icc (-R) R)
  let F (x : Fin 3 → ℝ) := f (positionDisplacementNorm x)
  have hB : IsCompact B := isCompact_univ_pi (fun _ ↦ isCompact_Icc)
  have hF : Measurable F := hf.comp continuous_positionDisplacementNorm.measurable
  have hInt : IntegrableOn F B := Measure.integrableOn_of_bounded hB.measure_lt_top.ne
    hF.aestronglyMeasurable (Eventually.of_forall (fun _ ↦ hb _))
  have h₀ (x : Fin 3 → ℝ) (hx : x ∉ B) : F x = 0 := by
    apply hs
    by_contra! h
    exact hx (fun i _ ↦ abs_le.1 ((coordinate_abs_le_positionDisplacementNorm x i).trans h))
  have hEq : B.indicator F = F := by
    funext x
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, h₀ x hx]
  change Integrable F
  rw [← hEq]
  exact hInt.integrable_indicator hB.measurableSet

/-- The three-halves power of a bounded nonnegative radial profile of finite range is integrable. -/
theorem integrable_radialProfile_threeHalves_of_bounded (f : ℝ → ℝ) (hf : Measurable f)
    {R C : ℝ} (hf₀ : ∀ r, 0 ≤ f r) (hb : ∀ r, f r ≤ C) (hs : ∀ r, R < r → f r = 0) :
    Integrable (fun x ↦ f (positionDisplacementNorm x) ^ (3 / 2 : ℝ)) := by
  refine integrable_radialProfile_of_bounded (R := R) (C := C ^ (3 / 2 : ℝ))
    (fun r ↦ f r ^ (3 / 2 : ℝ)) (hf.pow_const _) ?_ ?_
  · intro r
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hf₀ r) _)]
    exact Real.rpow_le_rpow (hf₀ r) (hb r) (by norm_num)
  · intro r hr
    rw [hs r hr, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]

private theorem norm_sub_le_localClosedCube_width (o : Fin 3 → ℝ) {l : ℝ} (hl : 0 ≤ l)
    {x y : Fin 3 → ℝ} (hx : x ∈ localClosedCube o l) (hy : y ∈ localClosedCube o l) :
    ‖x - y‖ ≤ l := by
  apply (pi_norm_le_iff_of_nonneg hl).2
  intro j
  have hX : x j ∈ Icc (o j) (o j + l) := hx j (mem_univ j)
  have hY : y j ∈ Icc (o j) (o j + l) := hy j (mem_univ j)
  change ‖x j - y j‖ ≤ l
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith only [hX.1, hY.2], by linarith only [hX.2, hY.1]⟩

theorem norm_localClosedCube_lowWaveDifference_le (o y : Fin 3 → ℝ) {l B : ℝ}
    (hl : 0 ≤ l) (hB : 0 ≤ B) (hy : y ∈ localClosedCube o l)
    (low : (Fin 3 → ℝ) → ℂ) (hLow : ContDiff ℝ 1 low)
    (hBound : ∀ x ∈ localClosedCube o l, ‖fderiv ℝ low x‖ ≤ B) :
    ∀ x ∈ localClosedCube o l, ‖low x - low y‖ ≤ B * l := by
  have hQ : Convex ℝ (localClosedCube o l) := convex_pi (fun _ _ ↦ convex_Icc _ _)
  intro x hx
  exact (hQ.norm_image_sub_le_of_norm_fderiv_le
    (fun x _ ↦ hLow.differentiable one_ne_zero x) hBound hy hx).trans
      (mul_le_mul_of_nonneg_left (norm_sub_le_localClosedCube_width o hl hx hy) hB)

set_option maxHeartbeats 1800000 in
/-- One occupied cube controls the particle mass using only high-momentum
derivatives, the physical interaction, and the oscillation of the low wave. -/
theorem localCube_freezeLowWave (o y : Fin 3 → ℝ) {l u R B : ℝ}
    (hl : 0 < l) (hu : 0 < u) (hul : u ≤ l) (hy : y ∈ localClosedCube o l)
    (hR : u * R ≤ l / 2) (f : ℝ → ℝ) (hf : Measurable f) (hf₀ : ∀ r, 0 ≤ f r)
    (hSupp : ∀ r, R < r → f r = 0)
    (hInt : Integrable (fun x ↦ f (positionDisplacementNorm x)))
    (hIntₚ : Integrable (fun x ↦ f (positionDisplacementNorm x) ^ (3 / 2 : ℝ)))
    (hPos : 0 < ∫ x : Fin 3 → ℝ, f (positionDisplacementNorm x))
    (high low : (Fin 3 → ℝ) → ℂ) (hHigh : ContDiff ℝ 1 high) (hLow : ContDiff ℝ 1 low)
    (hB : 0 ≤ B) (hBound : ∀ x ∈ localClosedCube o l, ‖fderiv ℝ low x‖ ≤ B) :
    let Q := localClosedCube o l
    let c₀ := (∫ x : Fin 3 → ℝ, f (positionDisplacementNorm x)) / 8
    let C₁ := 49 * (∫ x : Fin 3 → ℝ, f (positionDisplacementNorm x) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ)
    (u / l ^ 3) * (∫ x in Q, ‖high x + low x‖ ^ 2) ≤
      (16 / c₀) * (∫ x in Q, localScaledRadialPotential f u y x * ‖high x + low x‖ ^ 2) +
        (8 * C₁ / c₀ + 36) * (∫ x in Q, ‖fderiv ℝ high x‖ ^ 2) +
        130 * (u * (B * l) ^ 2) := by
  let Q := localClosedCube o l
  let μ := (volume : Measure (Fin 3 → ℝ)).restrict Q
  let M := ∫ x : Fin 3 → ℝ, f (positionDisplacementNorm x)
  let c₀ := M / 8
  let C₁ := 49 * (∫ x : Fin 3 → ℝ, f (positionDisplacementNorm x) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ)
  let D := (B * l) ^ 2
  let V := localScaledRadialPotential f u y
  let w (x : Fin 3 → ℝ) := high x + low y
  let ψ (x : Fin 3 → ℝ) := high x + low x
  let K := ∫ x, ‖fderiv ℝ high x‖ ^ 2 ∂μ
  let U := ∫ x, V x * ‖ψ x‖ ^ 2 ∂μ
  have hd : ∀ x ∈ Q, ‖low x - low y‖ ^ 2 ≤ D := fun x hx ↦
    pow_le_pow_left₀ (norm_nonneg _) (norm_localClosedCube_lowWaveDifference_le o y hl.le hB hy low hLow hBound x hx) 2
  have hQ := isCompact_localClosedCube o l
  let _ : IsFiniteMeasure μ := ⟨(Measure.restrict_apply_univ Q).trans_lt hQ.measure_lt_top⟩
  have hVol : μ.real univ = l ^ 3 := by
    rw [measureReal_def, show μ univ = volume Q from Measure.restrict_apply_univ Q,
      volume_localClosedCube o hl.le, ENNReal.toReal_ofReal (pow_nonneg hl.le _)]
  have hw : ContDiff ℝ 1 w := hHigh.add contDiff_const
  have hψ : Continuous ψ := hHigh.continuous.add hLow.continuous
  have hV₀ (x : Fin 3 → ℝ) : 0 ≤ V x := mul_nonneg (inv_nonneg.2 (sq_nonneg u)) (hf₀ _)
  have hV : Integrable V := integrable_localScaledRadialPotential f hu y hInt
  have hW {g : (Fin 3 → ℝ) → ℝ} (hg : Continuous g) : Integrable g μ :=
    hg.continuousOn.integrableOn_compact hQ
  have hWV {g : (Fin 3 → ℝ) → ℝ} (hg : Continuous g) : Integrable (fun x ↦ V x * g x) μ := by
    obtain ⟨C, hC⟩ := hQ.bddAbove_image hg.norm.continuousOn
    exact hV.integrableOn.mul_bdd hg.aestronglyMeasurable (by
      filter_upwards [ae_restrict_mem hQ.measurableSet] with x hx
      exact hC ⟨x, hx, rfl⟩)
  have hψPoint (x : Fin 3 → ℝ) (hx : x ∈ Q) : ‖ψ x‖ ^ 2 ≤ 2 * ‖w x‖ ^ 2 + 2 * D := by
    have heq : w x + (low x - low y) = ψ x := by dsimp only [w, ψ]; abel
    exact heq ▸ (norm_sq_add_le_two (w x) (low x - low y)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hd x hx) (by norm_num)))
  have hψMass : (∫ x, ‖ψ x‖ ^ 2 ∂μ) ≤ 2 * (∫ x, ‖w x‖ ^ 2 ∂μ) + (2 * D) * l ^ 3 := by
    have hw₂ : Integrable (fun x ↦ 2 * ‖w x‖ ^ 2) μ := (hW (hw.continuous.norm.pow 2)).const_mul 2
    have h := integral_mono_ae (hW (hψ.norm.pow 2)) (hw₂.add (integrable_const (2 * D))) (by
      filter_upwards [ae_restrict_mem hQ.measurableSet] with x hx using hψPoint x hx)
    change (∫ x, ‖ψ x‖ ^ 2 ∂μ) ≤ ∫ x, 2 * ‖w x‖ ^ 2 + 2 * D ∂μ at h
    rwa [integral_add hw₂ (integrable_const (2 * D)), integral_const_mul,
      integral_const, hVol, smul_eq_mul, mul_comm (l ^ 3)] at h
  have hwPoint (x : Fin 3 → ℝ) (hx : x ∈ Q) : ‖w x‖ ^ 2 ≤ 2 * ‖ψ x‖ ^ 2 + 2 * D := by
    have heq : ψ x + (low y - low x) = w x := by dsimp only [w, ψ]; abel
    have h := norm_sq_add_le_two (ψ x) (low y - low x)
    rw [heq, norm_sub_rev (low y) (low x)] at h
    exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hd x hx) (by norm_num)))
  have hWMass : (∫ x, V x * ‖w x‖ ^ 2 ∂μ) ≤ 2 * U + (2 * D) * (u * M) := by
    have hU₂ : Integrable (fun x ↦ 2 * (V x * ‖ψ x‖ ^ 2)) μ := (hWV (hψ.norm.pow 2)).const_mul 2
    have hD₂ : Integrable (fun x ↦ (2 * D) * V x) μ := hV.integrableOn.const_mul _
    have h := integral_mono_ae (hWV (hw.continuous.norm.pow 2)) (hU₂.add hD₂) (by
      filter_upwards [ae_restrict_mem hQ.measurableSet] with x hx
      have hh := mul_le_mul_of_nonneg_left (hwPoint x hx) (hV₀ x)
      change V x * ‖w x‖ ^ 2 ≤ 2 * (V x * ‖ψ x‖ ^ 2) + (2 * D) * V x
      linarith only [hh])
    change (∫ x, V x * ‖w x‖ ^ 2 ∂μ) ≤ ∫ x, 2 * (V x * ‖ψ x‖ ^ 2) + (2 * D) * V x ∂μ at h
    rw [integral_add hU₂ hD₂, integral_const_mul, integral_const_mul] at h
    have hTop : (∫ x, V x ∂μ) ≤ u * M := by
      have hInt := setIntegral_le_integral (s := Q) hV (Eventually.of_forall hV₀)
      exact hInt.trans_eq (integral_localScaledRadialPotential f hu y hf)
    exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hTop (by positivity)))
  have hLow := localCube_coercivity_radial o y hl hu hul hy hR f hf hf₀ hSupp hInt hIntₚ hPos w hw
  change (u / l ^ 3) * (∫ x, ‖w x‖ ^ 2 ∂μ) ≤
    (4 / c₀) * (∫ x, V x * ‖w x‖ ^ 2 ∂μ) +
      (4 * C₁ / c₀ + 18) * (∫ x, ‖fderiv ℝ w x‖ ^ 2 ∂μ) at hLow
  have hDer : fderiv ℝ w = fderiv ℝ high := by
    funext x
    exact ((hHigh.differentiable one_ne_zero x).hasFDerivAt.add_const (low y)).fderiv
  rw [hDer] at hLow
  have hc₀ : 0 < c₀ := div_pos hPos (by norm_num)
  have hScaledψ := mul_le_mul_of_nonneg_left hψMass
    (show 0 ≤ u / l ^ 3 from div_nonneg hu.le (pow_nonneg hl.le 3))
  have hChanged := mul_le_mul_of_nonneg_left hWMass (div_nonneg (by norm_num : (0 : ℝ) ≤ 4) hc₀.le)
  change (u / l ^ 3) * (∫ x, ‖ψ x‖ ^ 2 ∂μ) ≤ (16 / c₀) * U +
    (8 * C₁ / c₀ + 36) * K + 130 * (u * D)
  calc
    _ ≤ (u / l ^ 3) * (2 * (∫ x, ‖w x‖ ^ 2 ∂μ) + (2 * D) * l ^ 3) := hScaledψ
    _ = 2 * ((u / l ^ 3) * (∫ x, ‖w x‖ ^ 2 ∂μ)) + 2 * u * D := by field_simp [hl.ne']
    _ ≤ 2 * ((4 / c₀) * (2 * U + (2 * D) * (u * M)) + (4 * C₁ / c₀ + 18) * K) + 2 * u * D := by
      exact add_le_add (mul_le_mul_of_nonneg_left (hLow.trans (add_le_add hChanged le_rfl)) (by norm_num)) le_rfl
    _ = _ := by
      have hM : M = 8 * c₀ := by dsimp only [c₀]; ring
      rw [hM]
      field_simp [hc₀.ne']
      ring

end
end BoseEinstein
