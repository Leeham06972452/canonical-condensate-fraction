import BoseEinstein.IdealAnnulusInteractingPressure
import BoseEinstein.CuttingGibbsEnergy

/-!
# Leading free energy at diverging scaled inverse temperature

The finite-temperature lower partition bound controls the mean energy
of a colder reference family through the partition function at double
temperature. The Gibbs comparison then gives the physical free energy
bound at every larger inverse temperature.
-/

namespace BoseEinstein

open Filter
open scoped Topology

noncomputable section

private def referenceScaledTemperature (ρ β : ℝ) (hρ : 0 < ρ) (hβ : 0 < β) : Temperature :=
  ⟨(4 * Real.pi) / (densityLength ρ ^ 2 * β),
    div_pos (by positivity) (mul_pos (pow_pos (densityLength_pos hρ) 2) hβ)⟩

private theorem inverse_referenceScaledTemperature (ρ β : ℝ) (hρ : 0 < ρ) (hβ : 0 < β) :
    scaledInverseTemperature ρ (referenceScaledTemperature ρ β hρ hβ) = β := by
  unfold scaledInverseTemperature referenceScaledTemperature
  field_simp [(densityLength_pos hρ).ne', Real.pi_ne_zero, hβ.ne']

private theorem inverse_doubleTemperature (ρ : ℝ) (T : Temperature) :
    scaledInverseTemperature ρ (doubleTemperature T) = scaledInverseTemperature ρ T / 2 := by
  unfold scaledInverseTemperature doubleTemperature
  rw [div_div]
  congr 1
  ring

private theorem logPartition_le_heatTrace (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T) :
    Real.log (interactionPartitionFunction b v T) ≤ (b.particles : ℝ) * Real.log 2 + oneParticleHeatTrace b.side T := by
  have hz : 0 < (1 / 2 : ℝ) ^ b.particles := by positivity
  have h : (1 / 2 : ℝ) ^ b.particles * interactionPartitionFunction b v T ≤
      Real.exp (oneParticleHeatTrace b.side T) :=
    (mul_le_mul_of_nonneg_left (interactionPartitionFunction_le_ideal b v T) hz.le).trans
      (by simpa only [show 2 * (1 / 2 : ℝ) = 1 by norm_num, one_mul] using
        idealPartitionFunction_fugacity_bound b T (z := 1 / 2) (by norm_num) le_rfl)
  have hlog := Real.log_le_log (mul_pos hz hZ) h
  rw [Real.log_mul hz.ne' hZ.ne', Real.log_pow, Real.log_exp,
    Real.log_div (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0), Real.log_one, zero_sub] at hlog
  linarith only [hlog]

/-- As the scaled inverse temperature diverges, the interacting canonical
free energy is bounded above by a vanishing multiple of the rescaled
volume and energy unit. This is the cold edge of the leading bound. -/
theorem eventually_coldInteractingLogPartition_normalized_ge {ι : Type*} {l : Filter ι}
    (v : Interaction) (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i) (hρ₀ : Tendsto ρ l (𝓝 0))
    (T : ι → Temperature) (hCold : Tendsto (fun i ↦ scaledInverseTemperature (ρ i) (T i)) l atTop) :
    ∀ η > (0 : ℝ), ∀ᶠ i in l, ∀ᶠ b in thermodynamic (ρ i),
      -η ≤ Real.log (interactionPartitionFunction b v (T i)) /
        (scaledInverseTemperature (ρ i) (T i) * (scaledBox (hρ i) b).volume) := by
  intro η hη
  let C : ℝ := 2 * Real.log 2 + 8
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hCriticalLimit : Tendsto (fun β : ℝ ↦ zetaThreeHalves * β ^ (-(3 / 2 : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (show 0 < (3 / 2 : ℝ) by norm_num)).const_mul zetaThreeHalves
  obtain ⟨β₀, hβCap, hB⟩ := ((eventually_ge_atTop (max 2 (2 * (1 + C) / η))).and
    ((tendsto_order.1 hCriticalLimit).2 1 zero_lt_one)).exists
  have hβ₂ : 2 ≤ β₀ := (le_max_left _ _).trans hβCap
  have hβ₀ : 0 < β₀ := (by norm_num : (0 : ℝ) < 2).trans_le hβ₂
  have hβCost : 2 * (1 + C) / β₀ ≤ η := by
    apply (div_le_iff₀ hβ₀).2
    have h := (div_le_iff₀ hη).1 ((le_max_right _ _).trans hβCap)
    linarith only [h]
  have hβCost' : 1 / β₀ ≤ η := (div_le_div_of_nonneg_right (by linarith only [hC]) hβ₀.le).trans hβCost
  let R (i : ι) := referenceScaledTemperature (ρ i) β₀ (hρ i) hβ₀
  have hR (i : ι) : scaledInverseTemperature (ρ i) (R i) = β₀ :=
    inverse_referenceScaledTemperature (ρ i) β₀ (hρ i) hβ₀
  have hRlim : Tendsto (fun i ↦ scaledInverseTemperature (ρ i) (R i)) l (𝓝 β₀) :=
    tendsto_const_nhds.congr' (Eventually.of_forall fun i ↦ (hR i).symm)
  have hRpart := eventually_interactingLogPartition_ge_idealPressure v ρ hρ hρ₀ R hβ₀ hRlim hB.le 1 one_pos
  have hTooCold := (tendsto_atTop.1 hCold) β₀
  filter_upwards [hRpart, hTooCold, eventually_hardSphere_admissible v ρ hρ₀] with i hBelow hColdI hAdmissible
  let B := scaledBox (hρ i)
  let d := densityLength (ρ i)
  have hd : 0 < d := densityLength_pos (hρ i)
  have hWarm : (T i).val ≤ (R i).val := by
    have h := hColdI
    rw [← hR i] at h
    unfold scaledInverseTemperature at h
    exact le_of_not_gt fun ht ↦
      (div_lt_div_of_pos_left (show 0 < 4 * Real.pi by positivity)
        (mul_pos (pow_pos hd 2) (R i).property)
        (mul_lt_mul_of_pos_left ht (pow_pos hd 2))).not_ge h
  have hBig : ∀ᶠ b in thermodynamic (ρ i), 1 ≤ thermalSide b (doubleTemperature (R i)) := by
    let a := Real.sqrt (doubleTemperature (R i)).val / (2 * Real.sqrt Real.pi)
    have ha : 0 < a := div_pos (Real.sqrt_pos.2 (doubleTemperature (R i)).property) (by positivity)
    filter_upwards [(tendsto_atTop.1 (tendsto_side_thermodynamic (ρ i))) a⁻¹] with b hb
    rw [show thermalSide b (doubleTemperature (R i)) = b.side.val * a from mul_div_assoc _ _ _]
    exact (by simpa only [inv_mul_cancel₀ ha.ne'] using mul_le_mul_of_nonneg_right hb ha.le)
  have hNlim := (tendsto_order.1 ((tendsto_density_thermodynamic 1).comp (tendsto_scaledBox (hρ i)))).2 2 one_lt_two
  filter_upwards [hBelow, hAdmissible, hBig, hNlim] with b hLow hA hBigb hDen
  let V := (B b).volume
  let E := (4 * Real.pi) * V / d ^ 2
  have hV : 0 < V := (B b).volume_pos
  have hE : 0 < E := div_pos (mul_pos (by positivity) hV) (pow_pos hd 2)
  have hK (S : Temperature) : 0 < interactionPartitionFunction b v S := by
    cases v with
    | bounded w => exact boundedPartitionFunction_pos b w S
    | hardSphere a =>
      have := hardSphereL2_nontrivial_of_domain_nonempty b (hA a rfl)
      exact hardSpherePartitionFunction_pos b a S
  have hIdealNonneg : 0 ≤ idealContinuumLogPressure (scaledInverseTemperature (ρ i) (R i)) := by
    unfold idealContinuumLogPressure zetaFiveHalves
    exact mul_nonneg (Real.rpow_nonneg (scaledInverseTemperature_pos (hρ i) (R i)).le _)
      (tsum_nonneg fun n ↦ Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1) _)
  have hRefLog : -V ≤ Real.log (interactionPartitionFunction b v (R i)) := by
    have hh : -1 ≤ Real.log (interactionPartitionFunction b v (R i)) / V := by
      change idealContinuumLogPressure (scaledInverseTemperature (ρ i) (R i)) ≤
        Real.log (interactionPartitionFunction b v (R i)) / V + 1 at hLow
      linarith only [hIdealNonneg, hLow]
    simpa only [neg_mul, one_mul] using (le_div_iff₀ hV).1 hh
  have hTex : (R i).val * V = E / β₀ := by
    dsimp only [R, referenceScaledTemperature, E, d]
    field_simp [(densityLength_pos (hρ i)).ne', hβ₀.ne']
  have hFRef : canonicalFreeEnergy b v (R i) ≤ E / β₀ := by
    unfold canonicalFreeEnergy
    rw [← hTex]
    have h := mul_le_mul_of_nonpos_left hRefLog (neg_nonpos.2 (R i).property.le)
    simpa only [neg_mul_neg] using h
  have hTherm : thermalVolume b (doubleTemperature (R i)) ≤ V := by
    rw [thermalVolume_eq_scaled b _ (hρ i), inverse_doubleTemperature, hR i]
    exact mul_le_of_le_one_right hV.le (Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hβ₂]) (by norm_num))
  have hQ : oneParticleHeatTrace b.side (doubleTemperature (R i)) ≤ 8 * V := by
    calc
      _ ≤ (1 + thermalSide b (doubleTemperature (R i))) ^ 3 := oneParticleHeatTrace_le _ _
      _ ≤ (2 * thermalSide b (doubleTemperature (R i))) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
      _ = 8 * thermalVolume b (doubleTemperature (R i)) := by rw [thermalVolume, mul_pow]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hTherm (by norm_num)
  have hCount : (b.particles : ℝ) ≤ 2 * V := by
    have h : (b.particles : ℝ) / V < 2 := hDen
    exact ((div_lt_iff₀ hV).1 h).le
  have hWarmLog : Real.log (interactionPartitionFunction b v (doubleTemperature (R i))) ≤ C * V :=
    (logPartition_le_heatTrace b v _ (hK _)).trans (by
      dsimp only [C]
      rw [add_mul, mul_assoc, mul_comm (Real.log 2) V, ← mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_right hCount (Real.log_nonneg (by norm_num))) hQ)
  have hF₂ : -(2 * C) * (E / β₀) ≤ canonicalFreeEnergy b v (doubleTemperature (R i)) := by
    unfold canonicalFreeEnergy
    rw [show (doubleTemperature (R i)).val = 2 * (R i).val from rfl, ← hTex]
    calc
      _ = -(2 * (R i).val) * (C * V) := by ring
      _ ≤ _ := mul_le_mul_of_nonpos_left hWarmLog (neg_nonpos.2 (mul_nonneg (by norm_num) (R i).property.le))
  have hEnergy : canonicalMeanEnergy b v (R i) ≤ η * E := by
    calc
      _ ≤ 2 * canonicalFreeEnergy b v (R i) - canonicalFreeEnergy b v (doubleTemperature (R i)) :=
        canonicalMeanEnergy_le_doubleFreeEnergy b v _ (hK _)
      _ ≤ 2 * (E / β₀) - (-(2 * C) * (E / β₀)) := by linarith only [hFRef, hF₂]
      _ = (2 * (1 + C) / β₀) * E := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hβCost hE.le
  have hColdF : canonicalFreeEnergy b v (T i) ≤ η * E := by
    let t := (T i).val / (R i).val
    have ht₀ : 0 ≤ t := div_nonneg (T i).property.le (R i).property.le
    have ht₁ : 0 ≤ 1 - t := sub_nonneg.2 ((div_le_one (R i).property).2 hWarm)
    have hFR : canonicalFreeEnergy b v (R i) ≤ η * E :=
      hFRef.trans (by simpa only [one_div, div_eq_mul_inv, mul_comm, mul_one] using mul_le_mul_of_nonneg_right hβCost' hE.le)
    calc
      _ ≤ t * canonicalFreeEnergy b v (R i) + (1 - t) * canonicalMeanEnergy b v (R i) :=
        canonicalFreeEnergy_le_reference_meanEnergy b v _ _ (hK _)
      _ ≤ t * (η * E) + (1 - t) * (η * E) := add_le_add
        (mul_le_mul_of_nonneg_left hFR ht₀) (mul_le_mul_of_nonneg_left hEnergy ht₁)
      _ = _ := by ring
  let β := scaledInverseTemperature (ρ i) (T i)
  have hβ : 0 < β := scaledInverseTemperature_pos (hρ i) (T i)
  have hScale : (β * V) * (T i).val = E := by
    dsimp only [β, E, d]
    unfold scaledInverseTemperature
    field_simp [(densityLength_pos (hρ i)).ne', (T i).property.ne']
  change -η ≤ Real.log (interactionPartitionFunction b v (T i)) / (β * V)
  apply (le_div_iff₀ (mul_pos hβ hV)).2
  apply (mul_le_mul_iff_of_pos_right (T i).property).1
  rw [mul_assoc, hScale]
  unfold canonicalFreeEnergy at hColdF
  linarith only [hColdF]

/-- At the cold edge the ideal pressure itself tends to zero in
rescaled energy units, so the normalized bound can retain the ideal term. -/
theorem eventually_coldInteractingPressure_ge_ideal {ι : Type*} {l : Filter ι}
    (v : Interaction) (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i) (hρ₀ : Tendsto ρ l (𝓝 0))
    (T : ι → Temperature) (hCold : Tendsto (fun i ↦ scaledInverseTemperature (ρ i) (T i)) l atTop) :
    ∀ η > (0 : ℝ), ∀ᶠ i in l, ∀ᶠ b in thermodynamic (ρ i),
      let β := scaledInverseTemperature (ρ i) (T i)
      idealContinuumLogPressure β / β ≤ Real.log (interactionPartitionFunction b v (T i)) /
        (β * (scaledBox (hρ i) b).volume) + η := by
  intro η hη
  let β (i : ι) := scaledInverseTemperature (ρ i) (T i)
  have h₁ : Tendsto (fun i ↦ idealContinuumLogPressure (β i)) l (𝓝 0) := by
    simpa only [Function.comp_def, idealContinuumLogPressure, zero_mul] using
      (tendsto_rpow_neg_atTop (show 0 < (3 / 2 : ℝ) by norm_num)).comp hCold |>.mul_const zetaFiveHalves
  have h₂ : Tendsto (fun i ↦ idealContinuumLogPressure (β i) / β i) l (𝓝 0) := by
    simpa only [Function.comp_def, div_eq_mul_inv, zero_mul] using h₁.mul (tendsto_inv_atTop_zero.comp hCold)
  filter_upwards [(tendsto_order.1 h₂).2 _ (half_pos hη),
    eventually_coldInteractingLogPartition_normalized_ge v ρ hρ hρ₀ T hCold (η / 2) (half_pos hη)] with i hi hx
  filter_upwards [hx] with b hb
  change idealContinuumLogPressure (β i) / β i ≤ _ + η
  linarith only [hi, hb]

end
end BoseEinstein
