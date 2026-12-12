import BoseEinstein.IdealAnnulusPressureSeries
import BoseEinstein.IdealGas
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

/-!
# Heat-trace error in the rescaled units

Poisson summation gives the image representation. For times below the
square of the side, the nonzero images are exponentially suppressed.
For later times, the Fourier representation bounds the diagonal by
a constant times the inverse volume.
-/

namespace BoseEinstein

open MeasureTheory
open scoped ENNReal

noncomputable section

private def heatTheta (a : ℝ) : ℝ := ∑' j : ℤ, Real.exp (-Real.pi * a * (j : ℝ) ^ 2)

private theorem summable_heatTheta {a : ℝ} (ha : 0 < a) :
    Summable (fun j : ℤ ↦ Real.exp (-Real.pi * a * (j : ℝ) ^ 2)) := by
  have h : Summable (fun n : ℕ ↦ Real.exp ((-Real.pi * a) * (n : ℝ) ^ 2)) :=
    Real.summable_exp_nat_mul_of_ge (by nlinarith [mul_pos Real.pi_pos ha]) (fun n ↦ by
      exact_mod_cast (show n ≤ n ^ 2 from by simpa only [pow_two] using Nat.le_mul_self n))
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨by simpa only [Int.cast_natCast] using h, by simpa only [Int.cast_neg, Int.cast_natCast, neg_sq] using h⟩

private theorem one_le_heatTheta {a : ℝ} (ha : 0 < a) : 1 ≤ heatTheta a := by
  have h := (summable_heatTheta ha).le_tsum 0 (fun _ _ ↦ Real.exp_nonneg _)
  simpa only [Int.cast_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, Real.exp_zero, heatTheta] using h

private theorem heatTheta_dual {a : ℝ} (ha : 0 < a) :
    heatTheta a = (1 / Real.sqrt a) * heatTheta a⁻¹ := by
  simpa only [heatTheta, Real.sqrt_eq_rpow, div_eq_mul_inv] using Real.tsum_exp_neg_mul_int_sq ha

private theorem heatTheta_tail_bound {a : ℝ} (ha : 1 ≤ a) :
    heatTheta a ≤ 1 + 4 * Real.exp (-Real.pi * a) := by
  have ha₀ : 0 < a := zero_lt_one.trans_le ha
  let q := Real.exp (-Real.pi * a)
  have hq : 0 < q := Real.exp_pos _
  have hq₂ : q ≤ 1 / 2 := by
    change Real.exp (-Real.pi * a) ≤ (1 : ℝ) / 2
    rw [neg_mul, Real.exp_neg, one_div]
    apply (inv_le_inv₀ (Real.exp_pos _) (by norm_num : 0 < (2 : ℝ))).2
    have haπ := mul_le_mul_of_nonneg_left ha Real.pi_pos.le
    linarith [Real.add_one_le_exp (Real.pi * a), Real.pi_gt_three]
  have hq₁ : q < 1 := hq₂.trans_lt (by norm_num)
  let g (j : ℤ) := Real.exp (-Real.pi * a * (j : ℝ) ^ 2)
  have hEven : Function.Even g := by intro j; simp only [g, Int.cast_neg, neg_sq]
  let w (n : ℕ) := g ((n : ℤ) + 1)
  have hW (n : ℕ) : w n ≤ q * q ^ n := by
    rw [← pow_succ']
    dsimp only [w, g, q]
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    push_cast
    have hN : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) n, sq_nonneg (n : ℝ)]
    exact (mul_le_mul_of_nonpos_left hN (by nlinarith [mul_pos Real.pi_pos ha₀])).trans_eq (by ring)
  have hGeo : HasSum (fun n : ℕ ↦ q * q ^ n) (q / (1 - q)) := by
    simpa only [div_eq_mul_inv] using (hasSum_geometric_of_lt_one hq.le hq₁).mul_left q
  have hs : Summable w := hGeo.summable.of_nonneg_of_le (fun _ ↦ Real.exp_nonneg _) hW
  have hTail : (∑' n, w n) ≤ 2 * q := by
    refine (hasSum_le hW hs.hasSum hGeo).trans ?_
    exact (div_le_iff₀ (sub_pos.2 hq₁)).2 (by nlinarith [mul_le_mul_of_nonneg_left hq₂ hq.le])
  unfold heatTheta
  change (∑' j, g j) ≤ 1 + 4 * q
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat hEven (summable_heatTheta ha₀),
    tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ g (n : ℤ)), two_nsmul]
  have hZ : g 0 = 1 := by simp [g]
  have ht : (∑' n : ℕ, g ((n + 1 : ℕ) : ℤ)) ≤ 2 * q := by
    simpa only [w, Int.natCast_add, Int.natCast_one] using hTail
  linarith only [hZ, ht]

private theorem heatTheta_cube_bounds {a : ℝ} (ha : 1 ≤ a) :
    heatTheta a ^ 3 ≤ 27 ∧ (heatTheta a ^ 3 - 1 ≤ 52 * Real.exp (-Real.pi * a)) := by
  let q := Real.exp (-Real.pi * a)
  have ha₀ : 0 < a := zero_lt_one.trans_le ha
  have h₁ := one_le_heatTheta ha₀
  have ht := heatTheta_tail_bound ha
  have hq₂ : q ≤ 1 / 2 := by
    change Real.exp (-Real.pi * a) ≤ (1 : ℝ) / 2
    rw [neg_mul, Real.exp_neg, one_div]
    apply (inv_le_inv₀ (Real.exp_pos _) (by norm_num : 0 < (2 : ℝ))).2
    have haπ := mul_le_mul_of_nonneg_left ha Real.pi_pos.le
    linarith [Real.add_one_le_exp (Real.pi * a), Real.pi_gt_three]
  change heatTheta a ≤ 1 + 4 * q at ht
  have h₃ : heatTheta a ≤ 3 := by linarith only [ht, hq₂]
  have h₀ : 0 ≤ heatTheta a := zero_le_one.trans h₁
  refine ⟨(pow_le_pow_left₀ h₀ h₃ 3).trans_eq (by norm_num), ?_⟩
  have hs := pow_le_pow_left₀ h₀ h₃ 2
  change heatTheta a ^ 3 - 1 ≤ 52 * q
  calc
    _ = (heatTheta a - 1) * (heatTheta a ^ 2 + heatTheta a + 1) := by ring
    _ ≤ (4 * q) * 13 := mul_le_mul (by linarith only [ht]) (by linarith only [hs, h₃])
      (by positivity) (by positivity [Real.exp_pos (-Real.pi * a)])
    _ = _ := by ring

/-- One-particle heat trace per volume with the rescaled dispersion. -/
def rescaledHeatTraceDensity (L : SideLength) (t : ℝ) : ℝ :=
  heatTheta (t / L.val ^ 2) ^ 3 / L.val ^ 3

set_option maxHeartbeats 900000 in
/-- The rescaled lattice expression is the physical one-body Gibbs trace at
the corresponding temperature. -/
theorem rescaledHeatTraceDensity_eq_heatTrace (L : SideLength) {t : ℝ} (ht : 0 < t) :
    rescaledHeatTraceDensity L t =
      oneParticleHeatTrace L ⟨(rescaledKineticCoefficient * t)⁻¹,
        inv_pos.2 (mul_pos rescaledKineticCoefficient_pos ht)⟩ / L.val ^ 3 := by
  let T : Temperature := ⟨(rescaledKineticCoefficient * t)⁻¹, inv_pos.2 (mul_pos rescaledKineticCoefficient_pos ht)⟩
  let a := t / L.val ^ 2
  let g (j : ℤ) := Real.exp (-Real.pi * a * (j : ℝ) ^ 2)
  have ha : 0 < a := div_pos ht (pow_pos L.property 2)
  have hg (j : ℤ) : 0 ≤ g j := Real.exp_nonneg _
  have hRows (k : Mode) : oneParticleBoltzmannWeight L T k = ∏ i : Fin 3, g (k i) := by
    simp only [g, oneParticleBoltzmannWeight, ← Real.exp_sum, momentumNorm_sq_eq_sum,
      ← Finset.sum_neg_distrib, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    dsimp only [T, a, rescaledKineticCoefficient]
    field_simp [L.property.ne', ht.ne', Real.pi_ne_zero]
    ring
  have hSum : ENNReal.ofReal (oneParticleHeatTrace L T) = ENNReal.ofReal (heatTheta a ^ 3) := by
    rw [oneParticleHeatTrace, ENNReal.ofReal_tsum_of_nonneg (f := oneParticleBoltzmannWeight L T)
      (fun _ ↦ Real.exp_nonneg _)
      (summable_oneParticleBoltzmannWeight L T)]
    simp_rw [hRows, ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ hg _)]
    rw [tsum_fintype_prod_ennreal (f := fun (_ : Fin 3) j ↦ ENNReal.ofReal (g j))
      (fun _ ↦ measurable_of_countable _), ← ENNReal.ofReal_tsum_of_nonneg hg (summable_heatTheta ha)]
    have hNon : 0 ≤ heatTheta a := zero_le_one.trans (one_le_heatTheta ha)
    rw [ENNReal.ofReal_pow hNon]
    simp only [heatTheta, g, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hReal := (ENNReal.ofReal_eq_ofReal_iff (oneParticleHeatTrace_pos L T).le
    (pow_nonneg (zero_le_one.trans (one_le_heatTheta ha)) 3)).1 hSum
  change heatTheta a ^ 3 / L.val ^ 3 = oneParticleHeatTrace L T / L.val ^ 3
  rw [hReal]

/-- Exact image formula for the heat trace per volume. -/
theorem rescaledHeatTraceDensity_images (L : SideLength) {t : ℝ} (ht : 0 < t) :
    rescaledHeatTraceDensity L t = t ^ (-(3 / 2 : ℝ)) * heatTheta (L.val ^ 2 / t) ^ 3 := by
  let a := t / L.val ^ 2
  have ha : 0 < a := div_pos ht (pow_pos L.property 2)
  have hS : Real.sqrt a = Real.sqrt t / L.val := by
    dsimp only [a]
    rw [Real.sqrt_div ht.le, Real.sqrt_sq L.property.le]
  change heatTheta a ^ 3 / L.val ^ 3 = _
  rw [heatTheta_dual ha, hS, show a⁻¹ = L.val ^ 2 / t from inv_div _ _]
  have htS := Real.sqrt_pos.2 ht
  calc
    _ = (Real.sqrt t)⁻¹ ^ 3 * heatTheta (L.val ^ 2 / t) ^ 3 := by
      field_simp [htS.ne', L.property.ne']
    _ = _ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ht.le, ← Real.rpow_mul_natCast ht.le]
      norm_num

theorem idealHeatDensity_le_rescaledHeatTraceDensity (L : SideLength) {t : ℝ} (ht : 0 < t) :
    t ^ (-(3 / 2 : ℝ)) ≤ rescaledHeatTraceDensity L t := by
  rw [rescaledHeatTraceDensity_images L ht]
  have h := one_le_heatTheta (div_pos (pow_pos L.property 2) ht)
  have h₃ : 1 ≤ heatTheta (L.val ^ 2 / t) ^ 3 := by
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one h 3
  exact le_mul_of_one_le_right (Real.rpow_nonneg ht.le _) h₃

theorem rescaledHeatTraceDensity_sub_le_exp (L : SideLength) {t : ℝ}
    (ht : 0 < t) (hSmall : t ≤ L.val ^ 2) :
    rescaledHeatTraceDensity L t - t ^ (-(3 / 2 : ℝ)) ≤
      52 * t ^ (-(3 / 2 : ℝ)) * Real.exp (-Real.pi * (L.val ^ 2 / t)) := by
  have ha : 1 ≤ L.val ^ 2 / t := (le_div_iff₀ ht).2 (by simpa only [one_mul] using hSmall)
  rw [rescaledHeatTraceDensity_images L ht, ← mul_sub_one]
  exact (mul_le_mul_of_nonneg_left (heatTheta_cube_bounds ha).2 (Real.rpow_nonneg ht.le _)).trans_eq (by ring)

theorem rescaledHeatTraceDensity_le_inv_volume (L : SideLength) {t : ℝ} (hLarge : L.val ^ 2 ≤ t) :
    rescaledHeatTraceDensity L t ≤ 27 / L.val ^ 3 := by
  have ha : 1 ≤ t / L.val ^ 2 := (le_div_iff₀ (pow_pos L.property 2)).2 (by simpa only [one_mul] using hLarge)
  exact div_le_div_of_nonneg_right (heatTheta_cube_bounds ha).1 (pow_nonneg L.property.le 3)

/-- The diagonal heat-trace image error is uniformly bounded by a constant
times the inverse volume, including times above the diffusive scale. -/
theorem rescaledHeatTraceDensity_sub_le_inv_volume (L : SideLength) {t : ℝ} (ht : 0 < t) :
    rescaledHeatTraceDensity L t - t ^ (-(3 / 2 : ℝ)) ≤ 52 / L.val ^ 3 := by
  rcases le_total t (L.val ^ 2) with hSmall | hLarge
  · let x := L.val ^ 2 / t
    have hx : 1 ≤ x := (le_div_iff₀ ht).2 (by simpa only [one_mul] using hSmall)
    have hx₀ : 0 ≤ x := zero_le_one.trans hx
    have hExp : x ^ (3 / 2 : ℝ) * Real.exp (-Real.pi * x) ≤ 1 := by
      rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      have hPow := Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (3 / 2 : ℝ) ≤ (2 : ℕ))
      rw [Real.rpow_natCast] at hPow
      have hSq := pow_le_pow_left₀ (show 0 ≤ 2 * x by positivity)
        (mul_le_mul_of_nonneg_right (by linarith [Real.pi_gt_three] : (2 : ℝ) ≤ Real.pi) hx₀) 2
      exact hPow.trans (by nlinarith only [hSq, hx₀,
        Real.quadratic_le_exp_of_nonneg (mul_nonneg Real.pi_pos.le hx₀), mul_nonneg Real.pi_pos.le hx₀])
    have hLpow : (L.val ^ 2) ^ (3 / 2 : ℝ) = L.val ^ 3 := by
      rw [← Real.rpow_natCast L.val 2, ← Real.rpow_mul L.property.le]
      norm_num
    have hScale : t ^ (-(3 / 2 : ℝ)) = x ^ (3 / 2 : ℝ) / L.val ^ 3 := by
      dsimp only [x]
      rw [Real.rpow_neg ht.le, Real.div_rpow (pow_nonneg L.property.le _) ht.le, hLpow]
      field_simp [L.property.ne', (Real.rpow_pos_of_pos ht (3 / 2 : ℝ)).ne']
    refine (rescaledHeatTraceDensity_sub_le_exp L ht hSmall).trans ?_
    change 52 * t ^ (-(3 / 2 : ℝ)) * Real.exp (-Real.pi * x) ≤ _
    calc
      _ = (52 * (x ^ (3 / 2 : ℝ) * Real.exp (-Real.pi * x))) / L.val ^ 3 := by rw [hScale]; ring
      _ ≤ _ := div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left hExp (by norm_num : (0 : ℝ) ≤ 52)).trans_eq
        (mul_one _)) (pow_nonneg L.property.le _)
  · exact ((sub_le_self _ (Real.rpow_nonneg ht.le _)).trans
      (rescaledHeatTraceDensity_le_inv_volume L hLarge)).trans
      (div_le_div_of_nonneg_right (by norm_num) (pow_nonneg L.property.le _))

end
end BoseEinstein
