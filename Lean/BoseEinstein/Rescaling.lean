import BoseEinstein.Measurement

/-!
# The density-dependent units

The normalization in Section 1 sends the thermodynamic density to one.
The ideal density parameter and the momentum cutoff transform by the same
length unit as the finite-volume Hamiltonian.
-/

namespace BoseEinstein

open Filter
open scoped Topology

noncomputable section

/-- The length unit \(\rho^{-1/3}\). -/
def densityLength (ρ : ℝ) : ℝ := ρ ^ (-(1 / 3 : ℝ))

theorem densityLength_pos {ρ : ℝ} (hρ : 0 < ρ) : 0 < densityLength ρ :=
  Real.rpow_pos_of_pos hρ _

theorem densityLength_cube {ρ : ℝ} (hρ : 0 < ρ) : densityLength ρ ^ 3 = ρ⁻¹ := by
  rw [densityLength, ← Real.rpow_natCast, ← Real.rpow_mul hρ.le]
  norm_num [Real.rpow_neg_one]

def scaledBox {ρ : ℝ} (hρ : 0 < ρ) (b : Box) : Box :=
  ⟨b.particles, ⟨b.side.val / densityLength ρ, div_pos b.side.property (densityLength_pos hρ)⟩⟩

theorem scaledBox_volume {ρ : ℝ} (hρ : 0 < ρ) (b : Box) :
    (scaledBox hρ b).volume = b.volume * ρ := by
  change (b.side.val / densityLength ρ) ^ 3 = _
  rw [div_pow, densityLength_cube hρ, div_inv_eq_mul, Box.volume]

theorem scaledBox_density {ρ : ℝ} (hρ : 0 < ρ) (b : Box) :
    (scaledBox hρ b).density = b.density / ρ := by
  rw [Box.density, scaledBox_volume hρ, Box.density, div_div]
  rfl

theorem tendsto_scaledBox {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (scaledBox hρ) (thermodynamic ρ) (thermodynamic 1) := by
  refine tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_comap_iff.2 ?_⟩
  · exact (tendsto_div_const_atTop_of_pos (densityLength_pos hρ)).2
      (tendsto_side_thermodynamic ρ)
  · simpa only [Function.comp_def, scaledBox_density hρ, div_self hρ.ne'] using
      (tendsto_density_thermodynamic ρ).div_const ρ

/-- The inverse temperature in the rescaled energy units. -/
def scaledInverseTemperature (ρ : ℝ) (T : Temperature) : ℝ :=
  (4 * Real.pi) / (densityLength ρ ^ 2 * T.val)

theorem scaledInverseTemperature_pos {ρ : ℝ} (hρ : 0 < ρ) (T : Temperature) :
    0 < scaledInverseTemperature ρ T :=
  div_pos (by positivity) (mul_pos (pow_pos (densityLength_pos hρ) _) T.property)

theorem scaledIdealDensity_eq {ρ : ℝ} (hρ : 0 < ρ) (T : Temperature) :
    zetaThreeHalves * scaledInverseTemperature ρ T ^ (-(3 / 2 : ℝ)) =
      (T.val / idealTemperature ρ) ^ (3 / 2 : ℝ) := by
  have hℓ := densityLength_pos hρ
  have hπ : 0 < 4 * Real.pi := by positivity
  have hρζ := div_nonneg hρ.le zetaThreeHalves_pos.le
  have hlength : (densityLength ρ ^ 2) ^ (3 / 2 : ℝ) = ρ⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hℓ.le]
    norm_num [densityLength_cube hρ, Real.rpow_natCast]
  have hβ : scaledInverseTemperature ρ T ^ (3 / 2 : ℝ) =
      (4 * Real.pi) ^ (3 / 2 : ℝ) / (ρ⁻¹ * T.val ^ (3 / 2 : ℝ)) := by
    rw [scaledInverseTemperature, Real.div_rpow hπ.le (mul_nonneg (sq_nonneg _) T.property.le),
      Real.mul_rpow (sq_nonneg _) T.property.le, hlength]
  have hcrit : idealTemperature ρ ^ (3 / 2 : ℝ) =
      (4 * Real.pi) ^ (3 / 2 : ℝ) * (ρ / zetaThreeHalves) := by
    rw [idealTemperature, Real.mul_rpow hπ.le (Real.rpow_nonneg hρζ _), ← Real.rpow_mul hρζ]
    norm_num
  rw [Real.rpow_neg (scaledInverseTemperature_pos hρ T).le, hβ,
    Real.div_rpow T.property.le (idealTemperature_pos hρ).le, hcrit]
  field_simp

theorem momentumNorm_scaledBox {ρ : ℝ} (hρ : 0 < ρ) (b : Box) (k : Mode) :
    momentumNorm (scaledBox hρ b).side k = densityLength ρ * momentumNorm b.side k := by
  unfold momentumNorm
  have h (j : Fin 3) :
      (2 * Real.pi / (scaledBox hρ b).side.val * (k j : ℝ)) ^ 2 =
        densityLength ρ ^ 2 * (2 * Real.pi / b.side.val * (k j : ℝ)) ^ 2 := by
    change (2 * Real.pi / (b.side.val / densityLength ρ) * (k j : ℝ)) ^ 2 = _
    rw [div_div_eq_mul_div]
    ring
  simp_rw [h]
  rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (densityLength_pos hρ).le]

theorem Occupation.fraction_scaledBox {ρ : ℝ} (hρ : 0 < ρ) (b : Box)
    (n : Occupation b.particles) (s : ℝ) :
    n.fraction (scaledBox hρ b).side (densityLength ρ * s) = n.fraction b.side s := by
  classical
  simp only [Occupation.fraction, Occupation.ballCount, momentumNorm_scaledBox hρ,
    mul_le_mul_iff_of_pos_left (densityLength_pos hρ)]

end
end BoseEinstein
