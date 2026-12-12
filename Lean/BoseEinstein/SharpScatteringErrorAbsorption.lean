import BoseEinstein.FockModeControl

/-!
# Dilute error estimates for the sharp scattering lower bound

The massive ideal entropy defect controls all four low-mode derivative
moments at the logarithmic cutoff. The radius factors from the two
replacement errors then leave the losses of order u³/l³ and ul.
-/

namespace BoseEinstein

open Filter Set
open scoped Topology

noncomputable section

/-- The sixth power of the logarithmic cutoff costs arbitrarily little
when multiplied by the dilute parameter. -/
theorem exists_sharpScattering_logCutoff_bound {η : ℝ} (hη : 0 < η) :
    ∃ u₀ > (0 : ℝ), ∀ {u : ℝ}, 0 < u → u ≤ u₀ →
      1 ≤ -Real.log u ∧ u * (1 + (-Real.log u) ^ 6) ≤ η := by
  let B : ℝ := 7 ^ 7
  let A := 1 + 2 * B / η
  refine ⟨Real.exp (-A), Real.exp_pos _, fun {u} hu hU ↦ ?_⟩
  let P := -Real.log u
  have hB : 0 < B := by norm_num [B]
  have hA : 1 ≤ A := by
    dsimp only [A]
    linarith only [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hB.le) hη.le]
  have hAP : A ≤ P := by
    have h := Real.log_le_log hu hU
    rw [Real.log_exp] at h
    dsimp only [P]
    linarith only [h]
  have hP : 1 ≤ P := hA.trans hAP
  have hP₀ : 0 ≤ P := zero_le_one.trans hP
  have hExp : (P / 7) ^ 7 ≤ Real.exp P := by
    calc
      _ ≤ Real.exp (P / 7) ^ 7 := pow_le_pow_left₀ (by positivity)
        (by linarith only [Real.add_one_le_exp (P / 7)]) _
      _ = Real.exp P := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hPower : P ^ 7 ≤ B * Real.exp P := by
    calc
      _ = B * (P / 7) ^ 7 := by dsimp only [B]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hExp hB.le
  have hInv : Real.exp P = u⁻¹ := by
    dsimp only [P]
    rw [Real.exp_neg, Real.exp_log hu]
  have hProd : u * P ^ 7 ≤ B := by
    rw [hInv] at hPower
    calc
      _ ≤ u * (B * u⁻¹) := mul_le_mul_of_nonneg_left hPower hu.le
      _ = _ := by field_simp
  have hSmall : 2 * B ≤ η * P := by
    have h := (div_le_iff₀ hη).1 (show 2 * B / η ≤ P by dsimp only [A] at hAP; linarith)
    simpa only [mul_comm] using h
  have hSix : 1 ≤ P ^ 6 := one_le_pow₀ hP
  refine ⟨hP, (le_of_mul_le_mul_right ?_ (zero_lt_one.trans_le hP))⟩
  calc
    (u * (1 + P ^ 6)) * P ≤ (u * (2 * P ^ 6)) * P :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [hSix]) hu.le) hP₀
    _ = 2 * (u * P ^ 7) := by ring
    _ ≤ 2 * B := mul_le_mul_of_nonneg_left hProd (by norm_num)
    _ ≤ η * P := hSmall

set_option maxHeartbeats 850000 in
/-- Uniform volume bounds through the fourth low-momentum moment on all
Fock trials whose massive ideal entropy defect has order u per volume.
The index j starts at zero, corresponding to moment degree two. -/
theorem exists_sharpScattering_lowMoments_le_volume {β₀ D : ℝ}
    (hβ₀ : 0 < β₀) (hD : 0 ≤ D) :
    ∃ C > (0 : ℝ), ∃ u₀ > (0 : ℝ), ∀ (L : SideLength) (v : Interaction)
      (s : FockSpectralTrial L v) {u β m : ℝ}, 1 ≤ L.val → 0 < u → u ≤ u₀ →
      β₀ ≤ β → 0 < m → Summable s.weightedSectorEnergy →
      s.massiveReferenceDefect β m ≤ D * u * L.val ^ 3 →
      ∀ j : ℕ, j ≤ 3 →
        s.modeExpectation (lowMomentumMoment L (-Real.log u) j) ≤ C * L.val ^ 3 := by
  choose C hC hBound using fun j : ℕ ↦ exists_fock_lowMomentumMoment_le_defect hβ₀ j
  obtain ⟨u₀, hu₀, hLog⟩ := exists_sharpScattering_logCutoff_bound (η := 1) zero_lt_one
  let Cmax := C 0 + C 1 + C 2 + C 3
  let B := 2 / rescaledKineticCoefficient
  have hB : 0 < B := div_pos (by norm_num) rescaledKineticCoefficient_pos
  refine ⟨Cmax + B * D, add_pos_of_pos_of_nonneg (by dsimp [Cmax]; linarith [hC 0, hC 1, hC 2, hC 3])
    (mul_nonneg hB.le hD), u₀, hu₀, ?_⟩
  intro L v s u β m hL hu hU hβ hm hE hR j hj
  let P := -Real.log u
  obtain ⟨(hP : 1 ≤ P), (hSmall : u * (1 + P ^ 6) ≤ 1)⟩ := hLog hu hU
  have hPower : P ^ (2 * j) ≤ P ^ 6 := pow_le_pow_right₀ hP (by omega)
  have hCoeff : (lowMomentumTiltCoefficient P j)⁻¹ = B * (1 + P ^ (2 * j)) := by
    change (rescaledKineticCoefficient / (2 * (1 + P ^ (2 * j))))⁻¹ = _
    rw [inv_div]
    dsimp only [B]
    ring
  have hTerm : (lowMomentumTiltCoefficient P j)⁻¹ * s.massiveReferenceDefect β m ≤ B * D * L.val ^ 3 := by
    rw [hCoeff]
    calc
      _ ≤ B * (1 + P ^ (2 * j)) * (D * u * L.val ^ 3) :=
        mul_le_mul_of_nonneg_left hR (mul_nonneg hB.le (by positivity))
      _ = B * D * L.val ^ 3 * (u * (1 + P ^ (2 * j))) := by ring
      _ ≤ B * D * L.val ^ 3 * 1 := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left (add_le_add le_rfl hPower) hu.le).trans hSmall)
        (mul_nonneg (mul_nonneg hB.le hD) (pow_nonneg L.property.le _))
      _ = _ := mul_one _
  have hMax : C j ≤ Cmax := by
    dsimp only [Cmax]
    interval_cases j <;> linarith only [hC 0, hC 1, hC 2, hC 3]
  change s.modeExpectation (lowMomentumMoment L P j) ≤ _
  calc
    _ ≤ C j * L.val ^ 3 + (lowMomentumTiltCoefficient P j)⁻¹ * s.massiveReferenceDefect β m :=
      hBound j L v s hL hβ hm (zero_le_one.trans hP) hE
    _ ≤ Cmax * L.val ^ 3 + B * D * L.val ^ 3 :=
      add_le_add (mul_le_mul_of_nonneg_right hMax (pow_nonneg L.property.le 3)) hTerm
    _ = _ := by ring

/-- The derivative-moment combination from the scaled second-order Sobolev
estimate. Indices zero and one give the gradient and Hessian combinations. -/
def sharpScatteringWeightedMoment {L : SideLength} {v : Interaction}
    (s : FockSpectralTrial L v) (u l : ℝ) (j : ℕ) : ℝ :=
  s.modeExpectation (lowMomentumMoment L (-Real.log u) j) +
    l ^ 2 * s.modeExpectation (lowMomentumMoment L (-Real.log u) (j + 1)) +
    l ^ 4 * s.modeExpectation (lowMomentumMoment L (-Real.log u) (j + 2))

/-- Bounds for both derivative combinations in the scattering replacement
errors. The constant and dilute threshold are independent of the local radius. -/
theorem exists_sharpScattering_weightedMoments_le_volume {β₀ D : ℝ}
    (hβ₀ : 0 < β₀) (hD : 0 ≤ D) :
    ∃ M > (0 : ℝ), ∃ u₀ > (0 : ℝ), ∀ (L : SideLength) (v : Interaction)
      (s : FockSpectralTrial L v) {u β m l : ℝ}, 1 ≤ L.val → 0 < u → u ≤ u₀ →
      β₀ ≤ β → 0 < m → 0 < l → l ≤ 1 → Summable s.weightedSectorEnergy →
      s.massiveReferenceDefect β m ≤ D * u * L.val ^ 3 →
      ∀ j : ℕ, j ≤ 1 → sharpScatteringWeightedMoment s u l j ≤ M * L.val ^ 3 := by
  obtain ⟨C, hC, u₀, hu₀, hBound⟩ := exists_sharpScattering_lowMoments_le_volume hβ₀ hD
  refine ⟨3 * C, by positivity, u₀, hu₀, ?_⟩
  intro L v s u β m l hL hu hU hβ hm hl hl₁ hE hR j hj
  have h (k : ℕ) (hk : k ≤ 3) := hBound L v s hL hu hU hβ hm hE hR k hk
  have hNonneg : 0 ≤ C * L.val ^ 3 := mul_nonneg hC.le (pow_nonneg L.property.le _)
  have hMul (k : ℕ) (hk : k ≤ 3) (r : ℕ) :
      l ^ r * s.modeExpectation (lowMomentumMoment L (-Real.log u) k) ≤ C * L.val ^ 3 :=
    (mul_le_mul_of_nonneg_left (h k hk) (pow_nonneg hl.le r)).trans
      (mul_le_of_le_one_left hNonneg (pow_le_one₀ hl.le hl₁))
  unfold sharpScatteringWeightedMoment
  calc
    _ ≤ C * L.val ^ 3 + C * L.val ^ 3 + C * L.val ^ 3 :=
      add_le_add (add_le_add (h j (by omega)) (hMul (j + 1) (by omega) 2)) (hMul (j + 2) (by omega) 4)
    _ = _ := by ring

/-- For a fixed local radius the normalized third-order range error vanishes
when the dilute parameter tends to zero. -/
theorem tendsto_sharpScattering_normalizedRangeError {α : Type*} {f : Filter α}
    {u : α → ℝ} (hu : Tendsto u f (𝓝 0)) (l : ℝ) :
    Tendsto (fun i ↦ (u i) ^ 2 / l ^ 3) f (𝓝 0) := by
  simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div] using (hu.pow 2).div_const (l ^ 3)

end
end BoseEinstein
