import BoseEinstein.IdealDispersionPressure

/-!
# Uniform ideal momentum moments
-/

namespace BoseEinstein

noncomputable section

theorem oneParticleHeatTrace_le_volume_mul_thermalFactor (L : SideLength) (T : Temperature)
    (hL : 1 ≤ L.val) :
    oneParticleHeatTrace L T ≤ (1 + Real.sqrt T.val / (2 * Real.sqrt Real.pi)) ^ 3 * L.val ^ 3 := by
  let c := Real.sqrt T.val / (2 * Real.sqrt Real.pi)
  have hc : 0 ≤ c := div_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  have h := oneParticleHeatTrace_le L T
  have h' : 1 + L.val * c ≤ (1 + c) * L.val := by
    rw [add_mul, one_mul, mul_comm c]
    exact add_le_add hL le_rfl
  calc
    _ ≤ (1 + L.val * c) ^ 3 := by simpa only [c, mul_div_assoc] using h
    _ ≤ ((1 + c) * L.val) ^ 3 := pow_le_pow_left₀ (add_nonneg zero_le_one (mul_nonneg L.property.le hc)) h' 3
    _ = _ := by rw [mul_pow]

private theorem power_mul_exp_neg_square_le {b x : ℝ} (hb : 0 < b) (j : ℕ) :
    x ^ (2 * j) * Real.exp (-(b * x ^ 2)) ≤ (j.factorial : ℝ) / b ^ j := by
  have hn : 0 < (j.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos j)
  have hRaw := (div_le_iff₀ hn).1
    (Real.pow_div_factorial_le_exp (b * x ^ 2) (mul_nonneg hb.le (sq_nonneg x)) j)
  apply (le_div_iff₀ (pow_pos hb _)).2
  calc
    _ = (b * x ^ 2) ^ j * Real.exp (-(b * x ^ 2)) := by rw [pow_mul, mul_pow]; ring
    _ ≤ Real.exp (b * x ^ 2) * (j.factorial : ℝ) * Real.exp (-(b * x ^ 2)) :=
      mul_le_mul_of_nonneg_right hRaw (Real.exp_nonneg _)
    _ = _ := by
      rw [mul_comm (Real.exp (b * x ^ 2)) (j.factorial : ℝ), mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- The dispersion with half the kinetic coefficient has bounded ideal
moments per unit volume, including arbitrary positive mass. -/
theorem exists_idealHalfKineticBoseMoment_bound {β₀ : ℝ} (hβ₀ : 0 < β₀) (j : ℕ) :
    ∃ C > (0 : ℝ), ∀ (L : SideLength) {β m : ℝ}, 1 ≤ L.val → β₀ ≤ β → 0 < m →
      let weight (k : Mode) := momentumNorm L k ^ (2 + 2 * j) *
        boseOccupation (β * (rescaledKineticCoefficient / 2 * momentumNorm L k ^ 2 + m))
      Summable weight ∧ (∑' k, weight k) ≤ C * L.val ^ 3 := by
  let b := β₀ * rescaledKineticCoefficient / 8
  have hb : 0 < b := div_pos (mul_pos hβ₀ rescaledKineticCoefficient_pos) (by norm_num)
  let T : Temperature := ⟨b⁻¹, inv_pos.2 hb⟩
  let A := (2 / (4 * b)) * ((j.factorial : ℝ) / b ^ j)
  have hA : 0 < A := mul_pos (div_pos (by norm_num) (mul_pos (by norm_num) hb))
    (div_pos (Nat.cast_pos.2 (Nat.factorial_pos j)) (pow_pos hb _))
  let C := A * (1 + Real.sqrt T.val / (2 * Real.sqrt Real.pi)) ^ 3
  have hC : 0 < C := mul_pos hA (pow_pos (add_pos_of_pos_of_nonneg zero_lt_one
    (div_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)))) _)
  refine ⟨C, hC, fun L {β m} hL hβ hm ↦ ?_⟩
  let u (k : Mode) := momentumNorm L k
  let x (k : Mode) := β * (rescaledKineticCoefficient / 2 * u k ^ 2 + m)
  let f (k : Mode) := u k ^ (2 + 2 * j) * boseOccupation (x k)
  have hβ' : 0 < β := hβ₀.trans_le hβ
  have hx (k : Mode) : 0 < x k := mul_pos hβ'
    (add_pos_of_nonneg_of_pos (mul_nonneg (div_nonneg rescaledKineticCoefficient_pos.le (by norm_num)) (sq_nonneg _)) hm)
  have hNorm (k : Mode) : 0 ≤ u k := by dsimp only [u, momentumNorm]; positivity
  have hLower (k : Mode) : (4 * b) * u k ^ 2 ≤ x k := by
    calc
      _ = β₀ * (rescaledKineticCoefficient / 2 * u k ^ 2) := by dsimp only [b]; ring
      _ ≤ β * (rescaledKineticCoefficient / 2 * u k ^ 2) := mul_le_mul_of_nonneg_right hβ
        (mul_nonneg (div_nonneg rescaledKineticCoefficient_pos.le (by norm_num)) (sq_nonneg _))
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hm.le) hβ'.le
  have hRatio (k : Mode) : u k ^ (2 + 2 * j) / x k ≤ u k ^ (2 * j) / (4 * b) := by
    apply (div_le_div_iff₀ (hx k) (mul_pos (by norm_num) hb)).2
    rw [pow_add]
    exact (by nlinarith only [mul_le_mul_of_nonneg_left (hLower k) (pow_nonneg (hNorm k) (2 * j))])
  have hExp (k : Mode) : Real.exp (-(x k / 2)) ≤ Real.exp (-(2 * b * u k ^ 2)) :=
    Real.exp_le_exp.2 (by linarith only [hLower k])
  have hPoint (k : Mode) : f k ≤ A * oneParticleBoltzmannWeight L T k := by
    have hW : oneParticleBoltzmannWeight L T k = Real.exp (-(b * u k ^ 2)) := by
      unfold oneParticleBoltzmannWeight
      change Real.exp (-u k ^ 2 / b⁻¹) = _
      rw [div_inv_eq_mul]
      apply congrArg Real.exp
      ring
    rw [hW]
    calc
      _ ≤ u k ^ (2 + 2 * j) * (2 * Real.exp (-(x k / 2)) / x k) :=
        mul_le_mul_of_nonneg_left (boseOccupation_le_two_exp_neg_half_div (hx k)) (pow_nonneg (hNorm k) _)
      _ = (2 * (u k ^ (2 + 2 * j) / x k)) * Real.exp (-(x k / 2)) := by ring
      _ ≤ (2 * (u k ^ (2 * j) / (4 * b))) * Real.exp (-(2 * b * u k ^ 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hRatio k) (by norm_num)) (hExp k)
          (Real.exp_nonneg _) (by positivity [hNorm k])
      _ = (2 / (4 * b)) * (u k ^ (2 * j) * Real.exp (-(b * u k ^ 2))) * Real.exp (-(b * u k ^ 2)) := by
        rw [show Real.exp (-(2 * b * u k ^ 2)) = Real.exp (-(b * u k ^ 2)) * Real.exp (-(b * u k ^ 2)) by
          rw [← Real.exp_add]; apply congrArg Real.exp; ring]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (power_mul_exp_neg_square_le hb j)
        (div_nonneg (by norm_num) (mul_nonneg (by norm_num) hb.le))) (Real.exp_nonneg _)
  have hS := (summable_oneParticleBoltzmannWeight L T).mul_left A
  have hG : Summable f := hS.of_nonneg_of_le (fun k ↦ mul_nonneg
    (pow_nonneg (hNorm k) _) (inv_nonneg.2 (sub_nonneg.2 (Real.one_le_exp (hx k).le)))) hPoint
  refine ⟨hG, ?_⟩
  have hSum := hasSum_le hPoint hG.hasSum ((summable_oneParticleBoltzmannWeight L T).hasSum.mul_left A)
  exact hSum.trans
    ((mul_le_mul_of_nonneg_left (oneParticleHeatTrace_le_volume_mul_thermalFactor L T hL) hA.le).trans_eq
      (by dsimp only [C]; ring))

end
end BoseEinstein
