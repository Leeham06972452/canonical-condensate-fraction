import BoseEinstein.CanonicalPhysicalWeylLimit
import BoseEinstein.SharpScatteringErrorAbsorptionFreeEnergy
import BoseEinstein.RescaledIdealThermalBounds

/-! # Cold reference entropy from vanishing measured kinetic density -/

namespace BoseEinstein

open Filter MeasureTheory
open scoped ENNReal Topology
open private occupationGapEnergy_idealModeGap from BoseEinstein.SharpScatteringErrorAbsorptionFreeEnergy
open private SectorSpectralTrial.entropy_nonneg from BoseEinstein.FockSpectralComparison

noncomputable section

private theorem modeExpectation_kinetic_eq {L : SideLength} {v : Interaction}
    (s : FockSpectralTrial L v) :
    s.modeExpectation (fun k ↦ rescaledKineticCoefficient * momentumNorm L k ^ 2) =
      rescaledKineticCoefficient * ∑' k : GrandOccupation, s.modeProbability k * occupationKineticEnergy L k.2 := by
  rw [s.modeExpectation_const_mul]
  congr 1
  apply tsum_congr
  intro k
  rw [occupationKineticEnergy_eq_sum]
  rfl

private theorem idealEntropyDefect_kinetic_upper {L : SideLength} {v : Interaction}
    (s : FockSpectralTrial L v) {β m : ℝ} (hE : Summable s.weightedSectorEnergy) :
    s.idealEntropyDefect (idealModeGap L β m) ≤
      β * s.modeExpectation (fun k ↦ rescaledKineticCoefficient * momentumNorm L k ^ 2) +
        (β * m) * s.meanParticles + massiveIdealLogPartition L β m := by
  let c := rescaledKineticCoefficient
  let K := ∑' k : GrandOccupation, s.modeProbability k * occupationKineticEnergy L k.2
  have hSum := ((s.modeMeanKinetic_summable hE).hasSum.mul_left (β * c)).add
    (s.modeMeanParticles_hasSum.mul_left (β * m))
  have hExp : (∑' k : GrandOccupation, s.modeProbability k * occupationGapEnergy (idealModeGap L β m) k.2.counts) =
      (β * c) * K + (β * m) * s.meanParticles := by
    refine (tsum_congr (fun k ↦ ?_)).trans hSum.tsum_eq
    rw [occupationGapEnergy_idealModeGap]
    ring
  have hS : 0 ≤ s.entropy := by
    unfold FockSpectralTrial.entropy FockSpectralTrial.weightedSectorEntropy
    apply add_nonneg
    · exact tsum_nonneg fun n ↦ Real.negMulLog_nonneg (s.numberWeight_nonneg n)
        (le_hasSum s.numberWeight_sum n (fun j _ ↦ s.numberWeight_nonneg j))
    · apply tsum_nonneg
      intro n
      split
      · exact mul_nonneg (s.numberWeight_nonneg n) (SectorSpectralTrial.entropy_nonneg (s.sector n ‹_›))
      · exact le_rfl
  unfold FockSpectralTrial.idealEntropyDefect
  rw [hExp, ← massiveIdealLogPartition_eq_dispersion, modeExpectation_kinetic_eq]
  dsimp only [K, c]
  linarith only [hS]

variable {ι : Type*} {l : Filter ι} (L : ι → SideLength) (v : ι → Interaction)
  (s : ∀ i, FockSpectralTrial (L i) (v i))

private abbrev kineticDensity (i : ι) :=
  (s i).modeExpectation (fun k ↦ rescaledKineticCoefficient * momentumNorm (L i) k ^ 2) / (L i).val ^ 3

private theorem kineticDensity_nonneg (i : ι) : 0 ≤ kineticDensity L v s i := by
  apply div_nonneg _ (pow_nonneg (L i).property.le _)
  exact tsum_nonneg fun k ↦ mul_nonneg ((s i).modeProbability_nonneg k)
    (occupationGapEnergy_nonneg (fun _ ↦ mul_nonneg rescaledKineticCoefficient_pos.le (sq_nonneg _)) _)

/-- A vanishing cold kinetic density permits a slowly diverging comparison
temperature and a slowly shrinking low-momentum cutoff. The normalized raw
reference entropy then vanishes, including its zero-mode pressure correction. -/
theorem exists_coldReferenceEntropy_scales
    (hL : Tendsto (fun i ↦ (L i).val) l atTop)
    (hK : Tendsto (kineticDensity L v s) l (𝓝 0))
    (hE : ∀ᶠ i in l, Summable (s i).weightedSectorEnergy)
    {D : ℝ} (hD : 0 ≤ D) (hN : ∀ᶠ i in l, (s i).meanParticles / (L i).val ^ 3 ≤ D) :
    ∃ β m r : ι → ℝ, (∀ i, 0 < β i) ∧ Tendsto β l atTop ∧
      (∀ i, 0 < m i) ∧ Tendsto m l (𝓝 0) ∧ (∀ i, 0 < r i) ∧ Tendsto r l (𝓝 0) ∧
      Tendsto (fun i ↦ (ENNReal.ofReal ((s i).idealEntropyDefect
        (idealModeGap (L i) (β i) (m i)))).toReal / ((L i).val ^ 3 * r i ^ 2)) l (𝓝 0) ∧
      Tendsto (fun i ↦ kineticDensity L v s i / r i ^ 2) l (𝓝 0) := by
  let x (i : ι) := kineticDensity L v s i + (L i).val⁻¹
  let β (i : ι) := (x i) ^ (-(1 / 4 : ℝ))
  let m (i : ι) := (x i) ^ (5 / 4 : ℝ)
  let r (i : ι) := (x i) ^ (1 / 8 : ℝ)
  have hx (i : ι) : 0 < x i := add_pos_of_nonneg_of_pos (kineticDensity_nonneg L v s i) (inv_pos.mpr (L i).property)
  have hXL : Tendsto x l (𝓝 0) := by
    simpa only [add_zero, x, Function.comp_apply] using hK.add (tendsto_inv_atTop_zero.comp hL)
  have hPow {a : ℝ} (ha : 0 < a) : Tendsto (fun i ↦ (x i) ^ a) l (𝓝 0) := by
    rw [← Real.zero_rpow ha.ne']
    exact (Real.continuousAt_rpow_const 0 a (Or.inr ha.le)).tendsto.comp hXL
  have hβ₀ (i : ι) : 0 < β i := Real.rpow_pos_of_pos (hx i) _
  have hm₀ (i : ι) : 0 < m i := Real.rpow_pos_of_pos (hx i) _
  have hr₀ (i : ι) : 0 < r i := Real.rpow_pos_of_pos (hx i) _
  have hβ : Tendsto β l atTop := by
    have hInv := tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hPow (by norm_num : 0 < (1 / 4 : ℝ)), Eventually.of_forall fun i ↦ Real.rpow_pos_of_pos (hx i) _⟩)
    exact hInv.congr' (Eventually.of_forall fun i ↦ (Real.rpow_neg (hx i).le _).symm)
  have hR2 (i : ι) : r i ^ 2 = (x i) ^ (1 / 4 : ℝ) := by
    unfold r
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hx i).le]
    norm_num
  have hKineticCutoff : Tendsto (fun i ↦ kineticDensity L v s i / r i ^ 2) l (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun i ↦ div_nonneg (kineticDensity_nonneg L v s i) (sq_nonneg _))
      (Eventually.of_forall fun i ↦ ?_) (hPow (by norm_num : 0 < (3 / 4 : ℝ)))
    have hxi : kineticDensity L v s i ≤ x i := le_add_of_nonneg_right (inv_nonneg.mpr (L i).property.le)
    refine (div_le_div_of_nonneg_right hxi (sq_nonneg _)).trans_eq ?_
    rw [hR2, show x i / (x i) ^ (1 / 4 : ℝ) =
      (x i) ^ (1 : ℝ) / (x i) ^ (1 / 4 : ℝ) by rw [Real.rpow_one], ← Real.rpow_sub (hx i)]
    norm_num
  refine ⟨β, m, r, hβ₀, hβ, hm₀, hPow (by norm_num), hr₀, hPow (by norm_num), ?_, hKineticCutoff⟩
  have hmβ (i : ι) : β i * m i = x i := by
    rw [show β i * m i = (x i) ^ (-(1 / 4 : ℝ)) * (x i) ^ (5 / 4 : ℝ) from rfl,
      ← Real.rpow_add (hx i)]
    norm_num
  have hInvL (i : ι) : (L i).val⁻¹ ≤ x i := le_add_of_nonneg_left (kineticDensity_nonneg L v s i)
  have hPress (i : ι) : massiveIdealLogPartition (L i) (β i) (m i) / (L i).val ^ 3 ≤
      zetaFiveHalves * (x i) ^ (3 / 8 : ℝ) + 52 * (x i) ^ 2 := by
    have h := (massiveIdealLogPartition_div_volume_bounds (L i) (hβ₀ i) (hm₀ i)).2
    refine h.trans (add_le_add ?_ ?_)
    · refine (massiveIdealContinuumLogPressure_le (hβ₀ i) (hm₀ i).le).trans_eq ?_
      unfold idealContinuumLogPressure β
      rw [← Real.rpow_mul (hx i).le]
      norm_num
      ring
    · rw [hmβ]
      have hLog := (idealLogWeight_le_log_one_add_inv_gap (hx i)).trans
        (by linarith [Real.log_le_sub_one_of_pos (add_pos_of_pos_of_nonneg one_pos (inv_nonneg.mpr (hx i).le))] :
          Real.log (1 + (x i)⁻¹) ≤ (x i)⁻¹)
      have hP := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (inv_nonneg.mpr (L i).property.le) (hInvL i) 3)
        (inv_nonneg.mpr (hx i).le)
      rw [inv_pow, show (x i) ^ 3 * (x i)⁻¹ = (x i) ^ 2 by field_simp [(hx i).ne']] at hP
      calc
        _ ≤ (52 / (L i).val ^ 3) * (x i)⁻¹ := mul_le_mul_of_nonneg_left hLog
          (div_nonneg (by norm_num) (pow_nonneg (L i).property.le _))
        _ = 52 * (((L i).val ^ 3)⁻¹ * (x i)⁻¹) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hP (by norm_num)
  have hError := (((hPow (by norm_num : 0 < (1 / 2 : ℝ))).add
      ((hPow (by norm_num : 0 < (3 / 4 : ℝ))).const_mul D)).add
      ((hPow (by norm_num : 0 < (1 / 8 : ℝ))).const_mul zetaFiveHalves)).add
      ((hPow (by norm_num : 0 < (7 / 4 : ℝ))).const_mul 52)
  simp only [mul_zero, add_zero] at hError
  refine squeeze_zero' (Eventually.of_forall fun i ↦ div_nonneg ENNReal.toReal_nonneg
    (mul_nonneg (pow_nonneg (L i).property.le _) (sq_nonneg _))) ?_ hError
  filter_upwards [hE, hN] with i hiE hiN
  have hiV : 0 < (L i).val ^ 3 := pow_pos (L i).property _
  have hKx : kineticDensity L v s i ≤ x i := le_add_of_nonneg_right (inv_nonneg.mpr (L i).property.le)
  have hRaw := idealEntropyDefect_kinetic_upper (s i) (β := β i) (m := m i) hiE
  have hUp : (s i).idealEntropyDefect (idealModeGap (L i) (β i) (m i)) / (L i).val ^ 3 ≤
      β i * x i + x i * D + (zetaFiveHalves * (x i) ^ (3 / 8 : ℝ) + 52 * (x i) ^ 2) := by
    have h := div_le_div_of_nonneg_right hRaw hiV.le
    rw [add_div, add_div, mul_div_assoc, mul_div_assoc, hmβ] at h
    exact h.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hKx (hβ₀ i).le)
      (mul_le_mul_of_nonneg_left hiN (hx i).le)) (hPress i))
  have hβx : β i * x i = (x i) ^ (3 / 4 : ℝ) := by
    rw [show β i * x i = (x i) ^ (-(1 / 4 : ℝ)) * (x i) ^ (1 : ℝ) by simp only [β, Real.rpow_one],
      ← Real.rpow_add (hx i)]
    norm_num
  rw [ENNReal.toReal_ofReal', ← div_div]
  have hZ : 0 ≤ zetaFiveHalves := tsum_nonneg (fun n ↦ Real.rpow_nonneg (by positivity : 0 ≤ (n : ℝ) + 1) _)
  have hDiv : max ((s i).idealEntropyDefect (idealModeGap (L i) (β i) (m i)) / (L i).val ^ 3) 0 ≤
      (x i) ^ (3 / 4 : ℝ) + x i * D + (zetaFiveHalves * (x i) ^ (3 / 8 : ℝ) + 52 * (x i) ^ 2) :=
    max_le (hUp.trans_eq (by rw [hβx])) (add_nonneg
      (add_nonneg (Real.rpow_nonneg (hx i).le _) (mul_nonneg (hx i).le hD))
      (add_nonneg (mul_nonneg hZ (Real.rpow_nonneg (hx i).le _)) (mul_nonneg (by norm_num) (sq_nonneg _))))
  rw [← max_div_div_right hiV.le, zero_div]
  refine (div_le_div_of_nonneg_right hDiv (pow_nonneg (hr₀ i).le _)).trans_eq ?_
  rw [hR2, add_div, add_div, add_div, mul_div_assoc, mul_div_assoc, mul_div_assoc]
  rw [← Real.rpow_sub (hx i), ← Real.rpow_natCast (x i) 2, ← Real.rpow_sub (hx i)]
  rw [show x i * (D / x i ^ (1 / 4 : ℝ)) = D * ((x i) ^ (1 : ℝ) / (x i) ^ (1 / 4 : ℝ)) by
    rw [Real.rpow_one, ← mul_div_assoc, mul_comm (x i) D, mul_div_assoc],
    ← Real.rpow_sub (hx i), ← Real.rpow_sub (hx i)]
  norm_num
  ring

end
end BoseEinstein
