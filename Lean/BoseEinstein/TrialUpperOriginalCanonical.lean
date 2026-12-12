import BoseEinstein.TrialUpperDensityDilation

/-! The sharp supercritical upper bound in the original physical variables. -/

namespace BoseEinstein

open Filter Set
open scoped Topology

noncomputable section

set_option maxHeartbeats 1350000 in
/-- The finite-volume canonical free energy has the sharp upper first-order
bound in the thermodynamic-then-dilute order, at a fixed positive distance
above the limiting ideal critical density. -/
theorem eventually_trialUpper_original_canonicalFreeEnergy_le {ι : Type*} {l : Filter ι}
    (v : Interaction) (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i) (T : ι → Temperature)
    (hρ₀ : Tendsto ρ l (𝓝 0)) {β₀ b₀ : ℝ} (hβ₀ : 0 < β₀)
    (hβ : ∀ᶠ i in l, β₀ ≤ scaledInverseTemperature (ρ i) (T i))
    (hb : Tendsto (fun i ↦ zetaThreeHalves * (scaledInverseTemperature (ρ i) (T i)) ^ (-(3 / 2 : ℝ))) l (𝓝 b₀))
    (hb₀ : b₀ < 1) :
    ∀ ε > (0 : ℝ), ∀ᶠ i in l, ∀ᶠ B in thermodynamic (ρ i),
      let β := scaledInverseTemperature (ρ i) (T i)
      let V := (scaledBox (hρ i) B).volume
      let u := (ρ i) ^ (1 / 3 : ℝ) * v.scatteringLength
      let b := zetaThreeHalves * β ^ (-(3 / 2 : ℝ))
      (canonicalFreeEnergy B v (T i) / (β * (T i).val * V) + idealContinuumLogPressure β / β) / u ≤
        localScatteringPolynomial b 1 + ε := by
  intro ε hε
  let w (i : ι) := v.densityDilation (hρ i)
  let β (i : ι) := scaledInverseTemperature (ρ i) (T i)
  let b (i : ι) := zetaThreeHalves * (β i) ^ (-(3 / 2 : ℝ))
  let u (i : ι) := (w i).scatteringLength
  let S (i : ι) := densityDilationTemperature (hρ i) (T i)
  let c := rescaledKineticCoefficient
  let P (i : ι) := idealContinuumLogPressure (β i) / β i
  let Rmax := confinementRange v / v.scatteringLength
  let η := (1 - b₀) / 2
  have hc : 0 < c := rescaledKineticCoefficient_pos
  have ha := v.scatteringLength_pos
  have hη : 0 < η := half_pos (sub_pos.2 hb₀)
  have hWindow : η ≤ 1 - b₀ := (half_lt_self (sub_pos.2 hb₀)).le
  have hUeq (i : ι) : u i = (ρ i) ^ (1 / 3 : ℝ) * v.scatteringLength :=
    v.scatteringLength_densityDilation (hρ i)
  have hu : Tendsto u l (𝓝 0) := by
    rw [show u = fun i ↦ (ρ i) ^ (1 / 3 : ℝ) * v.scatteringLength from funext hUeq]
    have hPow := (Real.continuousAt_rpow_const 0 (1 / 3 : ℝ) (Or.inr (by norm_num))).tendsto.comp hρ₀
    simpa only [Function.comp_apply, Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0), zero_mul] using
      hPow.mul_const v.scatteringLength
  have huPos (i : ι) : 0 < u i := (w i).scatteringLength_pos
  have hRange : ∀ᶠ i in l, confinementRange (w i) ≤ Rmax * u i := Eventually.of_forall fun i ↦ by
    change confinementRange (v.densityDilation (hρ i)) ≤ Rmax * (v.densityDilation (hρ i)).scatteringLength
    rw [confinementRange_densityDilation, Interaction.densityDilation, Interaction.scatteringLength_canonicalKineticDilation]
    dsimp only [Rmax]
    exact le_of_eq (by field_simp [ha.ne'])
  have hBulk := eventually_trialUpper_canonicalBulkFreeEnergy_le w β (fun _ ↦ 1)
    (fun i ↦ scaledInverseTemperature_pos (hρ i) (T i)) hβ₀ hβ hu (Eventually.of_forall huPos) hRange
    hb tendsto_const_nhds zero_lt_one hη hWindow (half_pos hε)
  have hPack := eventually_canonicalPacking_of_scatteringRange w (D := 2) hu hRange
  filter_upwards [hBulk, hPack] with i hi hp
  let F := canonicalBulkFreeEnergy (w i) (S i) 1
  have hThermo := ((canonicalPacking_bulk_limits (w i) (S i) hp).2 1
    (show (1 : ℝ) ∈ Ioo 0 2 from ⟨zero_lt_one, one_lt_two⟩)).1
  have hTol : 0 < ε / 2 * u i / c := div_pos (mul_pos (half_pos hε) (huPos i)) hc
  have hNear := (tendsto_order.1 hThermo).2 (F + (ε / 2 * u i / c)) (lt_add_of_pos_right F hTol)
  have hUpper : (c * F + P i) / u i ≤ localScatteringPolynomial (b i) 1 + ε / 2 := hi
  filter_upwards [(tendsto_scaledBox (hρ i)).eventually hNear] with B hB
  let G := canonicalSpecificFreeEnergy (scaledBox (hρ i) B) (w i) (S i)
  have hG : c * G ≤ c * F + ε / 2 * u i := by
    have h := mul_le_mul_of_nonneg_left hB.le hc.le
    exact h.trans_eq (by field_simp [hc.ne'])
  have hLocal : (c * G + P i) / u i ≤ localScatteringPolynomial (b i) 1 + ε := calc
    _ ≤ (c * F + ε / 2 * u i + P i) / u i :=
      div_le_div_of_nonneg_right (add_le_add hG le_rfl) (huPos i).le
    _ = (c * F + P i) / u i + ε / 2 := by field_simp [(huPos i).ne']; ring
    _ ≤ _ := by linarith only [hUpper]
  dsimp only
  rw [← canonicalSpecificFreeEnergy_densityDilation B v (T i) (hρ i), ← hUeq i]
  exact hLocal

end
end BoseEinstein
