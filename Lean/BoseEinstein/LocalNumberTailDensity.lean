import BoseEinstein.LocalNumberTail
import BoseEinstein.IdealLowMomentumPressure

/-!
# The multiple-occupation density bound at a fixed mesh
-/

namespace BoseEinstein

/-- The sector or Fock multiple-occupation estimate yields a density of order `l²`
when the interaction and high kinetic energy are of order `u V`, and the first three
low momentum moments are of order `V`. -/
theorem localMultipleCount_le_density_of_scaled_energies {l u V S U K M₀ M₁ M₂ : ℝ}
    (hl : 0 < l) (hl₁ : l ≤ 1) (hu : 0 < u) (hV : 0 ≤ V)
    {A B C a b c₀ c₁ c₂ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hU : U ≤ a * (u * V)) (hK : K ≤ b * (u * V))
    (hM₀ : M₀ ≤ c₀ * V) (hM₁ : M₁ ≤ c₁ * V) (hM₂ : M₂ ≤ c₂ * V)
    (hGrid : (u / l ^ 3) * S ≤ A * U + B * K + (C * u / l) * (M₀ + l ^ 2 * M₁ + l ^ 4 * M₂)) :
    S ≤ ((A * a + B * b + C * (c₀ + c₁ + c₂)) * l ^ 2) * V := by
  have hl₂ : l ^ 2 ≤ 1 := (pow_le_pow_left₀ hl.le hl₁ 2).trans_eq (one_pow _)
  have hl₄ : l ^ 4 ≤ 1 := (pow_le_pow_left₀ hl.le hl₁ 4).trans_eq (one_pow _)
  have hMom : M₀ + l ^ 2 * M₁ + l ^ 4 * M₂ ≤ (c₀ + c₁ + c₂) * V := calc
    _ ≤ c₀ * V + l ^ 2 * (c₁ * V) + l ^ 4 * (c₂ * V) :=
      add_le_add (add_le_add hM₀ (mul_le_mul_of_nonneg_left hM₁ (sq_nonneg _)))
        (mul_le_mul_of_nonneg_left hM₂ (pow_nonneg hl.le _))
    _ ≤ c₀ * V + 1 * (c₁ * V) + 1 * (c₂ * V) :=
      add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hl₂ (mul_nonneg hc₁ hV)))
        (mul_le_mul_of_nonneg_right hl₄ (mul_nonneg hc₂ hV))
    _ = _ := by ring
  have hEnergy : (A * a + B * b) * (u * V) ≤ ((A * a + B * b) * (u * V)) / l := by
    apply (le_div_iff₀ hl).2
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hl₁
      (mul_nonneg (add_nonneg (mul_nonneg hA ha) (mul_nonneg hB hb)) (mul_nonneg hu.le hV))
  apply (mul_le_mul_iff_right₀ (div_pos hu (pow_pos hl _))).1
  calc
    (u / l ^ 3) * S ≤ A * U + B * K + (C * u / l) * (M₀ + l ^ 2 * M₁ + l ^ 4 * M₂) := hGrid
    _ ≤ A * (a * (u * V)) + B * (b * (u * V)) + (C * u / l) * ((c₀ + c₁ + c₂) * V) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hU hA) (mul_le_mul_of_nonneg_left hK hB))
        (mul_le_mul_of_nonneg_left hMom (div_nonneg (mul_nonneg hC hu.le) hl.le))
    _ = (A * a + B * b) * (u * V) + (C * u / l) * ((c₀ + c₁ + c₂) * V) := by ring
    _ ≤ ((A * a + B * b) * (u * V)) / l + (C * u / l) * ((c₀ + c₁ + c₂) * V) :=
      add_le_add hEnergy le_rfl
    _ = _ := by field_simp [hl.ne']

/-- A uniform constant for the product of the dilute parameter and the inverse moment tilt. -/
noncomputable def lowMomentumTiltDiluteBound (j : ℕ) : ℝ :=
  (2 / rescaledKineticCoefficient) * (1 + ((2 * j).factorial : ℝ))

theorem lowMomentumTiltDiluteBound_nonneg (j : ℕ) : 0 ≤ lowMomentumTiltDiluteBound j :=
  mul_nonneg (div_nonneg (by norm_num) rescaledKineticCoefficient_pos.le)
    (add_nonneg zero_le_one (Nat.cast_nonneg _))

/-- The logarithmic cutoff keeps the inverse tilt times the dilute parameter bounded.
The exponential inequality holds for every nonnegative cutoff. -/
theorem lowMomentumTiltCoefficient_inv_mul_le_diluteBound {u : ℝ} (hu : 0 < u) (hu₁ : u ≤ 1) (j : ℕ) :
    (lowMomentumTiltCoefficient (-Real.log u) j)⁻¹ * u ≤ lowMomentumTiltDiluteBound j := by
  let P := -Real.log u
  have hP : 0 ≤ P := neg_nonneg.mpr (Real.log_nonpos hu.le hu₁)
  have hExp : u * Real.exp P = 1 := by
    rw [show Real.exp P = u⁻¹ by simp [P, Real.exp_neg, Real.exp_log hu], mul_inv_cancel₀ hu.ne']
  have hFact : 0 < (((2 * j).factorial : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hPow : u * P ^ (2 * j) ≤ ((2 * j).factorial : ℝ) := calc
    _ ≤ u * (Real.exp P * ((2 * j).factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left ((div_le_iff₀ hFact).1 (Real.pow_div_factorial_le_exp P hP _)) hu.le
    _ = _ := by rw [← mul_assoc, hExp, one_mul]
  change (lowMomentumTiltCoefficient P j)⁻¹ * u ≤ _
  calc
    _ = (2 / rescaledKineticCoefficient) * (u + u * P ^ (2 * j)) := by
      rw [lowMomentumTiltCoefficient, inv_div]
      ring
    _ ≤ lowMomentumTiltDiluteBound j :=
      mul_le_mul_of_nonneg_left (add_le_add hu₁ hPow) (div_nonneg (by norm_num) rescaledKineticCoefficient_pos.le)

/-- An extensive moment bound follows from the corresponding reference-defect estimate. -/
theorem lowMomentum_defectMoment_le_volume {u V R a D : ℝ} (hu : 0 < u) (hu₁ : u ≤ 1)
    (hV : 0 ≤ V) (ha : 0 ≤ a) (hR : R ≤ a * (u * V)) (j : ℕ) :
    D * V + (lowMomentumTiltCoefficient (-Real.log u) j)⁻¹ * R ≤
      (D + a * lowMomentumTiltDiluteBound j) * V := by
  let q := (lowMomentumTiltCoefficient (-Real.log u) j)⁻¹
  have hq : 0 ≤ q := inv_nonneg.mpr (lowMomentumTiltCoefficient_pos
    (neg_nonneg.mpr (Real.log_nonpos hu.le hu₁)) j).le
  calc
    D * V + q * R ≤ D * V + q * (a * (u * V)) := add_le_add le_rfl (mul_le_mul_of_nonneg_left hR hq)
    _ = D * V + a * (q * u) * V := by ring
    _ ≤ D * V + a * lowMomentumTiltDiluteBound j * V :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (lowMomentumTiltCoefficient_inv_mul_le_diluteBound hu hu₁ j) ha) hV)
    _ = _ := by ring

end BoseEinstein
