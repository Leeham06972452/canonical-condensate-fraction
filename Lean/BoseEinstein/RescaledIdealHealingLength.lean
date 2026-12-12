import BoseEinstein.RescaledIdealMassError

/-!
# Uniform ideal pressure and density on healing-length boxes
-/

namespace BoseEinstein

noncomputable section

private theorem inv_healingBox_volume_le (L : SideLength) {u : ℝ} (hu : 0 < u)
    (hL : u ^ (-(1 / 2 : ℝ)) ≤ L.val) : (L.val ^ 3)⁻¹ ≤ u ^ (3 / 2 : ℝ) := by
  refine (inv_anti₀ (pow_pos (Real.rpow_pos_of_pos hu _) 3)
    (pow_le_pow_left₀ (Real.rpow_nonneg hu.le _) hL 3)).trans_eq ?_
  rw [← Real.rpow_mul_natCast hu.le, ← Real.rpow_neg hu.le]
  norm_num

private theorem log_le_four_mul_quarterPower {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := by
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx (1 / 4 : ℝ))
  rw [Real.log_rpow hx] at h
  linarith only [h]

set_option maxHeartbeats 1950000 in
/-- At inverse temperature bounded away from zero, the numerical error
bounds are uniform for boxes of at least the healing length. The mass
range covers `u` and `u^(5/4)`. -/
theorem exists_massiveIdeal_healingLength_bounds {β₀ : ℝ} (hβ₀ : 0 < β₀) :
    ∃ C > (0 : ℝ), ∀ (L : SideLength) {u β m : ℝ}, 0 < u → u ≤ 1 → β₀ ≤ β →
      u ^ (-(1 / 2 : ℝ)) ≤ L.val → u ^ (5 / 4 : ℝ) ≤ m →
      |(massiveIdealLogPartition L β m / L.val ^ 3) / β - idealContinuumLogPressure β / β| ≤
        C * (m + u ^ (19 / 16 : ℝ)) ∧
      |massiveIdealBoxDensity L β m - zetaThreeHalves * β ^ (-(3 / 2 : ℝ))| ≤
        C * (m ^ (1 / 4 : ℝ) + u ^ (1 / 4 : ℝ)) := by
  obtain ⟨B, hB, hBulk⟩ := exists_massiveIdealContinuumDensity_mass_bound
  let A := 4 * (1 + β₀⁻¹) ^ (1 / 4 : ℝ)
  let P₁ := zetaThreeHalves * β₀ ^ (-(3 / 2 : ℝ))
  let P₂ := 52 * A * β₀⁻¹
  let D₁ := B * β₀ ^ (-(5 / 4 : ℝ))
  let D₂ := 52 * β₀⁻¹
  have hA₀ : 0 ≤ A := mul_nonneg (by norm_num)
    (Real.rpow_nonneg (add_nonneg zero_le_one (inv_nonneg.2 hβ₀.le)) _)
  have hP₁ : 0 ≤ P₁ := mul_nonneg zetaThreeHalves_pos.le (Real.rpow_nonneg hβ₀.le _)
  have hP₂ : 0 ≤ P₂ := mul_nonneg (mul_nonneg (by norm_num) hA₀) (inv_nonneg.2 hβ₀.le)
  have hD₁ : 0 ≤ D₁ := mul_nonneg hB.le (Real.rpow_nonneg hβ₀.le _)
  have hD₂ : 0 ≤ D₂ := mul_nonneg (by norm_num) (inv_nonneg.2 hβ₀.le)
  let C := P₁ + P₂ + D₁ + D₂ + 1
  have hC : 0 < C := by dsimp only [C]; linarith
  refine ⟨C, hC, fun L {u β m} hu hu₁ hβ hL hm ↦ ?_⟩
  have hβ' : 0 < β := hβ₀.trans_le hβ
  have hm' : 0 < m := (Real.rpow_pos_of_pos hu _).trans_le hm
  have hV := inv_healingBox_volume_le L hu hL
  have hβInv := inv_anti₀ hβ₀ hβ
  have hInvMass : (β * m)⁻¹ ≤ β₀⁻¹ * u ^ (-(5 / 4 : ℝ)) := by
    calc
      _ ≤ (β₀ * u ^ (5 / 4 : ℝ))⁻¹ := inv_anti₀ (mul_pos hβ₀ (Real.rpow_pos_of_pos hu _))
        (mul_le_mul hβ hm (Real.rpow_nonneg hu.le _) hβ'.le)
      _ = _ := by
        rw [Real.rpow_neg hu.le]
        field_simp [hβ₀.ne', (Real.rpow_pos_of_pos hu (5 / 4 : ℝ)).ne']
  have hPowU : 1 ≤ u ^ (-(5 / 4 : ℝ)) := by
    simpa only [Real.rpow_zero] using
      (Real.rpow_le_rpow_of_exponent_ge hu hu₁ (by norm_num : (-(5 / 4) : ℝ) ≤ 0))
  have hX : 1 + (β * m)⁻¹ ≤ (1 + β₀⁻¹) * u ^ (-(5 / 4 : ℝ)) := by
    rw [add_mul, one_mul]
    exact add_le_add hPowU hInvMass
  have hLg : Real.log (1 + (β * m)⁻¹) ≤ A * u ^ (-(5 / 16 : ℝ)) := by
    have hE : 0 ≤ 1 + (β * m)⁻¹ := add_nonneg zero_le_one (inv_nonneg.2 (mul_nonneg hβ'.le hm'.le))
    calc
      _ ≤ 4 * (1 + (β * m)⁻¹) ^ (1 / 4 : ℝ) := log_le_four_mul_quarterPower
        (add_pos_of_pos_of_nonneg zero_lt_one (inv_nonneg.2 (mul_nonneg hβ'.le hm'.le)))
      _ ≤ 4 * ((1 + β₀⁻¹) * u ^ (-(5 / 4 : ℝ))) ^ (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hE hX (by norm_num)) (by norm_num)
      _ = _ := by
        rw [Real.mul_rpow (add_nonneg zero_le_one (inv_nonneg.2 hβ₀.le)) (Real.rpow_nonneg hu.le _),
          ← Real.rpow_mul hu.le]
        norm_num [A, mul_assoc]
  have hPF : (52 / L.val ^ 3) * Real.log (1 + (β * m)⁻¹) / β ≤ P₂ * u ^ (19 / 16 : ℝ) := by
    have hLog₀ : 0 ≤ Real.log (1 + (β * m)⁻¹) :=
      Real.log_nonneg (le_add_of_nonneg_right (inv_nonneg.2 (mul_nonneg hβ'.le hm'.le)))
    calc
      _ = (52 * (L.val ^ 3)⁻¹) * Real.log (1 + (β * m)⁻¹) * β⁻¹ := by ring
      _ ≤ (52 * u ^ (3 / 2 : ℝ)) * (A * u ^ (-(5 / 16 : ℝ))) * β₀⁻¹ := by
        have hh := mul_le_mul (mul_le_mul_of_nonneg_left hV (by norm_num : (0 : ℝ) ≤ 52)) hLg hLog₀
          (mul_nonneg (by norm_num) (Real.rpow_nonneg hu.le _))
        exact (mul_le_mul_of_nonneg_right hh (inv_nonneg.2 hβ'.le)).trans
          (mul_le_mul_of_nonneg_left hβInv (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hu.le _))
            (mul_nonneg hA₀ (Real.rpow_nonneg hu.le _))))
      _ = P₂ * (u ^ (3 / 2 : ℝ) * u ^ (-(5 / 16 : ℝ))) := by dsimp only [P₂]; ring
      _ = _ := by rw [← Real.rpow_add hu]; norm_num
  have hPr := massiveIdealBoxPressure_abs_le L hβ' hm'
  have hPb : m * (zetaThreeHalves * β ^ (-(3 / 2 : ℝ))) ≤ P₁ * m := by
    rw [mul_comm P₁]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hβ₀ hβ (by norm_num)) zetaThreeHalves_pos.le) hm'.le
  have hDF : (52 / L.val ^ 3) * boseOccupation (β * m) ≤ D₂ * u ^ (1 / 4 : ℝ) := by
    have hM := (boseOccupation_le_inv_gap (mul_pos hβ' hm')).trans hInvMass
    have hWeight : 0 ≤ boseOccupation (β * m) :=
      inv_nonneg.2 (sub_nonneg.2 (Real.one_le_exp (mul_nonneg hβ'.le hm'.le)))
    calc
      _ = (52 * (L.val ^ 3)⁻¹) * boseOccupation (β * m) := by rw [div_eq_mul_inv]
      _ ≤ (52 * u ^ (3 / 2 : ℝ)) * (β₀⁻¹ * u ^ (-(5 / 4 : ℝ))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hV (by norm_num)) hM hWeight
          (mul_nonneg (by norm_num) (Real.rpow_nonneg hu.le _))
      _ = D₂ * (u ^ (3 / 2 : ℝ) * u ^ (-(5 / 4 : ℝ))) := by dsimp only [D₂]; ring
      _ = _ := by rw [← Real.rpow_add hu]; norm_num
  obtain ⟨hDn, hDl⟩ := hBulk hβ' hm'
  have hDb : zetaThreeHalves * β ^ (-(3 / 2 : ℝ)) - massiveIdealContinuumDensity β m ≤
      D₁ * m ^ (1 / 4 : ℝ) := hDl.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hβ₀ hβ (by norm_num)) hB.le)
        (Real.rpow_nonneg hm'.le _))
  have ⟨hDB₁, hDB₂⟩ := massiveIdealBoxDensity_bounds L hβ' hm'
  have hDAbs : |massiveIdealBoxDensity L β m - zetaThreeHalves * β ^ (-(3 / 2 : ℝ))| ≤
      D₁ * m ^ (1 / 4 : ℝ) + D₂ * u ^ (1 / 4 : ℝ) := abs_le.2
    ⟨by linarith only [hDb, hDB₁, mul_nonneg hD₂ (Real.rpow_nonneg hu.le (1 / 4 : ℝ))],
      by linarith only [hDn, hDB₂, hDF, mul_nonneg hD₁ (Real.rpow_nonneg hm'.le (1 / 4 : ℝ))]⟩
  have hCP₁ : P₁ ≤ C := by dsimp only [C]; linarith
  have hCP₂ : P₂ ≤ C := by dsimp only [C]; linarith
  have hCD₁ : D₁ ≤ C := by dsimp only [C]; linarith
  have hCD₂ : D₂ ≤ C := by dsimp only [C]; linarith
  refine ⟨hPr.trans ((add_le_add hPb hPF).trans ?_), hDAbs.trans ?_⟩
  · rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right hCP₁ hm'.le)
      (mul_le_mul_of_nonneg_right hCP₂ (Real.rpow_nonneg hu.le _))
  · rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right hCD₁ (Real.rpow_nonneg hm'.le _))
      (mul_le_mul_of_nonneg_right hCD₂ (Real.rpow_nonneg hu.le _))

/-- With the manuscript's mass, the uniform pressure error is smaller
than order \(u\), and the uniform density error vanishes. -/
theorem exists_massiveIdeal_healingLength_standardMass_bounds {β₀ : ℝ} (hβ₀ : 0 < β₀) :
    ∃ C > (0 : ℝ), ∀ (L : SideLength) {u β : ℝ}, 0 < u → u ≤ 1 → β₀ ≤ β →
      u ^ (-(1 / 2 : ℝ)) ≤ L.val →
      let m := u ^ (5 / 4 : ℝ)
      |(massiveIdealLogPartition L β m / L.val ^ 3) / β - idealContinuumLogPressure β / β| ≤
        C * u ^ (19 / 16 : ℝ) ∧
      |massiveIdealBoxDensity L β m - zetaThreeHalves * β ^ (-(3 / 2 : ℝ))| ≤ C * u ^ (1 / 4 : ℝ) := by
  obtain ⟨C, hC, h⟩ := exists_massiveIdeal_healingLength_bounds hβ₀
  refine ⟨2 * C, by positivity, fun L {u β} hu hu₁ hβ hL ↦ ?_⟩
  obtain ⟨hp, hd⟩ := h L hu hu₁ hβ hL (m := u ^ (5 / 4 : ℝ)) le_rfl
  have hP := Real.rpow_le_rpow_of_exponent_ge hu hu₁ (by norm_num : (19 / 16 : ℝ) ≤ 5 / 4)
  have hD : (u ^ (5 / 4 : ℝ)) ^ (1 / 4 : ℝ) ≤ u ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_mul hu.le]
    exact Real.rpow_le_rpow_of_exponent_ge hu hu₁ (by norm_num)
  exact ⟨hp.trans ((mul_le_mul_of_nonneg_left (add_le_add hP le_rfl) hC.le).trans_eq (by ring)),
    hd.trans ((mul_le_mul_of_nonneg_left (add_le_add hD le_rfl) hC.le).trans_eq (by ring))⟩

end
end BoseEinstein
