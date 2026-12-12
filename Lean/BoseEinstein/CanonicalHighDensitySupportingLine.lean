import BoseEinstein.LocalEquilibriumGlobalSupport
import BoseEinstein.CanonicalPhysicalCountTail

/-! # The canonical supporting line beyond a fixed density ceiling -/

namespace BoseEinstein

open Filter Set MeasureTheory
open scoped Topology

open private exists_densityDilation_countProfile from BoseEinstein.CanonicalPhysicalCountTail
open private trialUpper_canonicalIdealPressure_eq from BoseEinstein.TrialUpperCritical

noncomputable section

private theorem exists_eventually_canonicalSpecificFreeEnergy_add_idealPressure_ge_of_comparisonProfile
    {ι : Type*} {l : Filter ι} (f : ℝ → ℝ) (hf : Measurable f) (hf₀ : ∀ r, 0 ≤ f r)
    {M R₀ : ℝ} (hM : ∀ r, ‖f r‖ ≤ M) (hSupp : ∀ r, R₀ < r → f r = 0)
    (hPos : 0 < ∫ x : Fin 3 → ℝ, f (positionDisplacementNorm x))
    (v : ι → Interaction) (β u : ι → ℝ) (hβPos : ∀ i, 0 < β i) {β₀ : ℝ} (hβ₀ : 0 < β₀)
    (hβ : ∀ᶠ i in l, β₀ ≤ β i) (hu : ∀ i, 0 < u i) (hu₀ : Tendsto u l (𝓝 0))
    (hProfile : ∀ i, LocalTorusComparisonProfile (v i) f (u i) R₀) (A : ℝ) :
    let T (i : ι) : Temperature := ⟨(β i * rescaledKineticCoefficient)⁻¹,
      inv_pos.mpr (mul_pos (hβPos i) rescaledKineticCoefficient_pos)⟩
    ∃ C > 0, ∀ᶠ i in l, ∀ᶠ b in thermodynamic 1, ∀ j : ℕ,
      0 < interactionPartitionFunction (b.withParticles j) (v i) (T i) →
      (A * (b.withParticles j).density - C) * u i ≤
        canonicalSpecificFreeEnergy (b.withParticles j) (v i) (T i) + canonicalIdealPressure (T i) := by
  intro T
  obtain ⟨a, C, u₀, ha, hC, hu₀pos, hEstimate⟩ :=
    exists_highDensity_canonicalFreeEnergy_bound f hf hf₀ hM hSupp hPos hβ₀
  let c := rescaledKineticCoefficient
  have hc : 0 < c := rescaledKineticCoefficient_pos
  let q := |A| * c + 1
  have hq : 0 < q := add_pos_of_nonneg_of_pos (mul_nonneg (abs_nonneg A) hc.le) one_pos
  let x := min 1 (a / q)
  have hx : 0 < x := lt_min zero_lt_one (div_pos ha hq)
  have hx₁ : x ≤ 1 := min_le_left _ _
  have hxq : x * q ≤ a := (le_div_iff₀ hq).mp (min_le_right _ _)
  have hx₃ : x ^ 3 ≤ x := calc
    _ = x ^ 2 * x := by ring
    _ ≤ 1 ^ 2 * x := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.le hx₁ 2) hx.le
    _ = _ := by ring
  have hSlope : c * A + 1 ≤ a / x ^ 3 := calc
    _ ≤ q := by
      dsimp only [q]
      rw [mul_comm c A]
      exact add_le_add_left (mul_le_mul_of_nonneg_right (le_abs_self A) hc.le) 1
    _ ≤ _ := (le_div_iff₀ (pow_pos hx 3)).mpr (by
      rw [mul_comm q]
      exact (mul_le_mul_of_nonneg_right hx₃ hq.le).trans hxq)
  have hRad : ∀ᶠ i in l, u i * R₀ < x / 2 := by
    have h := hu₀.mul_const R₀
    rw [zero_mul] at h
    exact h.eventually_lt_const (half_pos hx)
  refine ⟨(C / x ^ 6 + 1) / c, by positivity, ?_⟩
  filter_upwards [hβ, hu₀.eventually_lt_const hu₀pos, hu₀.eventually_lt_const (sq_pos_of_pos hx), hRad]
    with i hβi hSmall hMesh hSupport
  have hContinuum := massiveIdealContinuumLogPressure_le (hβPos i) (hu i).le
  have hPressure := (tendsto_order.1 (tendsto_massiveIdealLogPartition_per_volume 1 (hβPos i) (hu i))).2
    (idealContinuumLogPressure (β i) + β i * u i)
    (hContinuum.trans_lt (lt_add_of_pos_right _ (mul_pos (hβPos i) (hu i))))
  have hIdeal : c * canonicalIdealPressure (T i) = idealContinuumLogPressure (β i) / β i := by
    have h : canonicalIdealPressure (T i) = (idealContinuumLogPressure (β i) / β i) / c :=
      trialUpper_canonicalIdealPressure_eq (hβPos i)
    rw [h, mul_comm, div_mul_cancel₀ _ hc.ne']
  filter_upwards [(tendsto_side_thermodynamic 1).eventually (eventually_ge_atTop 1),
    (tendsto_side_thermodynamic 1).eventually (eventually_ge_atTop (14 * x)), hPressure]
    with b hSide hLarge hP j hZ
  let B := b.withParticles j
  let V := B.volume
  have hV : 0 < V := B.volume_pos
  have h := hEstimate B (v i) hβi hSide hx hx₁ hLarge (hu i) hSmall.le hMesh.le hSupport.le
    (hu i) (hProfile i) hZ
  have hVol := div_le_div_of_nonneg_right h hV.le
  have hMass : (a * (u i / x ^ 3) - u i) * (B.particles : ℝ) / V =
      (a / x ^ 3 - 1) * u i * B.density := by
    change (a * (u i / x ^ 3) - u i) * (B.particles : ℝ) / V =
      (a / x ^ 3 - 1) * u i * ((B.particles : ℝ) / V)
    ring
  rw [sub_div, add_div, hMass, mul_div_cancel_right₀ _ hV.ne'] at hVol
  have hOut : (a / x ^ 3 - 1) * u i * B.density - C / x ^ 6 * u i ≤
      c * canonicalSpecificFreeEnergy B (v i) (T i) +
        (massiveIdealLogPartition B.side (β i) (u i) / V) / β i := by
    convert hVol using 1 <;> (try simp only [canonicalSpecificFreeEnergy]) <;> ring
  have hP' : (massiveIdealLogPartition B.side (β i) (u i) / V) / β i ≤
      c * canonicalIdealPressure (T i) + u i := by
    apply (div_le_iff₀ (hβPos i)).mpr
    rw [hIdeal, add_mul, div_mul_cancel₀ _ (hβPos i).ne', mul_comm (u i)]
    exact hP.le
  have hTerms := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (show c * A ≤ a / x ^ 3 - 1 by linarith only [hSlope]) (hu i).le)
    (show 0 ≤ B.density from div_nonneg (Nat.cast_nonneg _) hV.le)
  apply (mul_le_mul_iff_right₀ hc).mp
  change c * ((A * B.density - (C / x ^ 6 + 1) / c) * u i) ≤ _
  rw [show c * ((A * B.density - (C / x ^ 6 + 1) / c) * u i) =
      (c * A) * u i * B.density - (C / x ^ 6 + 1) * u i by field_simp [hc.ne']]
  linarith only [hOut, hP', hTerms]

/-- In density-one units the physical canonical free energy plus the massless
ideal pressure dominates an affine function with any prescribed slope in units
of the dilated scattering length. The intercept is uniform in the dilute limit. -/
theorem exists_eventually_canonicalSpecificFreeEnergy_add_idealPressure_ge_of_densityDilation
    {ι : Type*} {l : Filter ι} (v : Interaction) (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i) (T : ι → Temperature)
    (hρ₀ : Tendsto ρ l (𝓝 0)) {β₀ : ℝ} (hβ₀ : 0 < β₀)
    (hβ : ∀ᶠ i in l, β₀ ≤ scaledInverseTemperature (ρ i) (T i)) (A : ℝ) :
    let w (i : ι) := v.densityDilation (hρ i)
    let τ (i : ι) := densityDilationTemperature (hρ i) (T i)
    let u (i : ι) := (w i).scatteringLength
    ∃ C > 0, ∀ᶠ i in l, ∀ᶠ b in thermodynamic 1, ∀ j : ℕ,
      0 < interactionPartitionFunction (b.withParticles j) (w i) (τ i) →
      (A * (b.withParticles j).density - C) * u i ≤
        canonicalSpecificFreeEnergy (b.withParticles j) (w i) (τ i) + canonicalIdealPressure (τ i) := by
  intro w τ u
  let δ (i : ι) := ρ i ^ (1 / 3 : ℝ)
  have hδ (i : ι) : 0 < δ i := Real.rpow_pos_of_pos (hρ i) _
  have hδ₀ : Tendsto δ l (𝓝 0) := by
    have hPow := (Real.continuousAt_rpow_const 0 (1 / 3 : ℝ) (Or.inr (by norm_num))).tendsto.comp hρ₀
    simpa only [δ, Function.comp_def, Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] using hPow
  obtain ⟨f, M, R₀, hf, hf₀, hM, hSupp, hPos, hProfile⟩ := exists_densityDilation_countProfile v
  obtain ⟨C, hC, hAffine⟩ := exists_eventually_canonicalSpecificFreeEnergy_add_idealPressure_ge_of_comparisonProfile
    f hf hf₀ hM hSupp hPos w (fun i ↦ scaledInverseTemperature (ρ i) (T i)) δ
    (fun i ↦ scaledInverseTemperature_pos (hρ i) (T i)) hβ₀ hβ hδ hδ₀ (fun i ↦ hProfile (hρ i))
    (A * v.scatteringLength)
  have ha := v.scatteringLength_pos
  refine ⟨C / v.scatteringLength, div_pos hC ha, ?_⟩
  filter_upwards [hAffine] with i hi
  filter_upwards [hi] with b hb j hj
  have h := hb j hj
  change (A * (b.withParticles j).density - C / v.scatteringLength) * u i ≤ _
  rw [show u i = δ i * v.scatteringLength from v.scatteringLength_densityDilation (hρ i)]
  calc
    _ = (A * v.scatteringLength * (b.withParticles j).density - C) * δ i := by
      field_simp [ha.ne']
    _ ≤ _ := h

/-- A fixed density ceiling excludes all higher particle sectors from the
canonical supporting line, with a strictly positive excess per unit volume.
The bulk reference value and the slope are bounded in scattering-length units. -/
theorem exists_densityCeiling_eventually_canonicalSupportingLine_of_densityDilation
    {ι : Type*} {l : Filter ι} (v : Interaction) (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i) (T : ι → Temperature)
    (hρ₀ : Tendsto ρ l (𝓝 0)) {β₀ : ℝ} (hβ₀ : 0 < β₀)
    (hβ : ∀ᶠ i in l, β₀ ≤ scaledInverseTemperature (ρ i) (T i))
    (s : ι → ℝ) (K : ℝ) :
    let w (i : ι) := v.densityDilation (hρ i)
    let τ (i : ι) := densityDilationTemperature (hρ i) (T i)
    let u (i : ι) := (w i).scatteringLength
    (∀ᶠ i in l, s i ≤ K * u i) →
    (∀ᶠ i in l, canonicalBulkFreeEnergy (w i) (τ i) 1 + canonicalIdealPressure (τ i) ≤ K * u i) →
    ∃ D > 1, ∀ᶠ i in l, ∀ᶠ b in thermodynamic 1, ∀ j : ℕ, D < (b.withParticles j).density →
      ((canonicalFreeEnergy b (w i) (τ i) + s i * ((j : ℝ) - b.particles) + u i * b.volume : ℝ) : EReal) ≤
        canonicalFreeEnergyEReal (b.withParticles j) (w i) (τ i) := by
  intro w τ u hSlope hUpper
  let δ (i : ι) := ρ i ^ (1 / 3 : ℝ)
  have hδ₀ : Tendsto δ l (𝓝 0) := by
    have hPow := (Real.continuousAt_rpow_const 0 (1 / 3 : ℝ) (Or.inr (by norm_num))).tendsto.comp hρ₀
    simpa only [δ, Function.comp_def, Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] using hPow
  have hu (i : ι) : u i = δ i * v.scatteringLength := v.scatteringLength_densityDilation (hρ i)
  have hu₀ : Tendsto u l (𝓝 0) := by
    rw [show u = fun i ↦ δ i * v.scatteringLength from funext hu]
    simpa only [zero_mul] using hδ₀.mul_const v.scatteringLength
  let R := confinementRange v / v.scatteringLength
  have hRange (i : ι) : confinementRange (w i) = R * u i := by
    rw [hu i, confinementRange_densityDilation]
    have hScale : (densityDilationScale (hρ i)).val = δ i := by
      change (ρ i ^ (-(1 / 3 : ℝ)))⁻¹ = _
      rw [Real.rpow_neg (hρ i).le, inv_inv]
    rw [hScale]
    dsimp only [R]
    field_simp [v.scatteringLength_pos.ne']
  have hPack := eventually_canonicalPacking_of_scatteringRange (D := 3) w hu₀
    (Eventually.of_forall fun i ↦ (hRange i).le)
  obtain ⟨C, _, hAffine⟩ :=
    exists_eventually_canonicalSpecificFreeEnergy_add_idealPressure_ge_of_densityDilation v ρ hρ T hρ₀ hβ₀ hβ (K + 1)
  let D := max 2 (C + 2)
  refine ⟨D, (one_lt_two (α := ℝ)).trans_le (le_max_left _ _), ?_⟩
  filter_upwards [hPack, hSlope, hUpper, hAffine] with i hPacki hSi hUi hAi
  have hui : 0 < u i := (w i).scatteringLength_pos
  let P := canonicalIdealPressure (τ i)
  let f := canonicalBulkFreeEnergy (w i) (τ i)
  let F (b : Box) := canonicalSpecificFreeEnergy b (w i) (τ i)
  have hBulk := ((canonicalPacking_bulk_limits (w i) (τ i) hPacki).2 1 (by norm_num)).1
  have hRefLim : Tendsto (fun b : Box ↦ F b + P - s i * (b.density - 1))
      (thermodynamic 1) (𝓝 (f 1 + P)) := by
    simpa only [F, P, f, sub_self, mul_zero, sub_zero] using
      (hBulk.add_const P).sub (((tendsto_density_thermodynamic 1).sub_const 1).const_mul (s i))
  have hRef := (tendsto_order.1 hRefLim).2 (K * u i + u i) (hUi.trans_lt (lt_add_of_pos_right _ hui))
  filter_upwards [hRef, hAi] with b hb hAb j hj
  refine canonicalFreeEnergyEReal_ge_of_pos_partition (w i) (τ i) (fun hZ ↦ ?_)
  let B := b.withParticles j
  have hD : C + 2 ≤ B.density := (le_max_right _ _).trans hj.le
  have hOne : 1 ≤ B.density := (one_lt_two (α := ℝ)).le.trans ((le_max_left _ _).trans hj.le)
  have hA := hAb j hZ
  have hMul := mul_le_mul_of_nonneg_right hD hui.le
  have hTilt := mul_le_mul_of_nonneg_right hSi (sub_nonneg.mpr hOne)
  have hGap : F b + s i * (B.density - b.density) + u i ≤ F B := by
    change ((K + 1) * B.density - C) * u i ≤ F B + P at hA
    linarith only [hb, hA, hMul, hTilt]
  apply (div_le_div_iff_of_pos_right b.volume_pos).mp
  change canonicalFreeEnergy b (w i) (τ i) / b.volume +
    s i * ((j : ℝ) / b.volume - (b.particles : ℝ) / b.volume) + u i ≤
      canonicalFreeEnergy B (w i) (τ i) / b.volume at hGap
  convert hGap using 1
  field_simp [b.volume_pos.ne']

end
end BoseEinstein
