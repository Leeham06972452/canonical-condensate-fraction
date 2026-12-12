import BoseEinstein.CanonicalExchangeFreeEnergyBalance

/-!
# Normalized costs of the coarse filling exchange

These bounds use the healing length relation and the size of the collar.
They are uniform in the number of test cubes and in the inverse temperature
above its fixed positive lower bound.
-/

namespace BoseEinstein

open Filter
open scoped BigOperators Topology

noncomputable section

/-- The dilute energy scale for the test cubes is at least the total
healing-length scale. -/
theorem exchangeFilling_healingLength_le_energyVolume {u h H K : ℝ}
    (hu : 0 < u) (hh : 0 ≤ h) (hK : 0 < K) (hKH : K ≤ H)
    (hScale : u * K ^ 2 = 1) :
    h * K ≤ u * (h * H ^ 3) := by
  calc
    h * K = u * (h * K ^ 3) := by linear_combination -(h * K) * hScale
    _ ≤ u * (h * H ^ 3) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hK.le hKH 3) hh) hu.le

/-- The collar density is bounded by the reciprocal enlargement factor and
the physical excess divided by the total healing-length scale. -/
theorem exchangeFilling_shell_normalized_le {u h H K A B D E shell : ℝ}
    (hu : 0 < u) (hh : 0 < h) (hK : 0 < K) (hA : 1 ≤ A) (hH : A * K ≤ H)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hE : 0 ≤ E) (hScale : u * K ^ 2 = 1)
    (hShell : shell ≤ B * (h * H ^ 2 * K) + D * (E / u)) :
    shell / (h * H ^ 3) ≤ B / A + D * (E / (h * K)) := by
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  have hKH : K ≤ H := (le_mul_of_one_le_left hK.le hA).trans hH
  have hH₀ : 0 < H := hK.trans_le hKH
  have hV : 0 < h * H ^ 3 := mul_pos hh (pow_pos hH₀ _)
  have hRatio : K / H ≤ 1 / A := (div_le_div_iff₀ hH₀ hA₀).2 (by
    simpa only [one_mul, mul_comm K A] using hH)
  have hExcess : E / (u * (h * H ^ 3)) ≤ E / (h * K) :=
    div_le_div_of_nonneg_left hE (mul_pos hh hK)
      (exchangeFilling_healingLength_le_energyVolume hu hh.le hK hKH hScale)
  calc
    shell / (h * H ^ 3)
      ≤ (B * (h * H ^ 2 * K) + D * (E / u)) / (h * H ^ 3) :=
        div_le_div_of_nonneg_right hShell hV.le
    _ = B * (K / H) + D * (E / (u * (h * H ^ 3))) := by
      field_simp [hu.ne', hh.ne', hH₀.ne']
    _ ≤ B * (1 / A) + D * (E / (h * K)) := add_le_add
      (mul_le_mul_of_nonneg_left hRatio hB) (mul_le_mul_of_nonneg_left hExcess hD)
    _ = B / A + D * (E / (h * K)) := by ring

/-- The normalized logarithmic number-entropy cost vanishes as the healing
length grows, even if the number of test cubes grows without bound. -/
theorem exchangeFilling_numberEntropy_normalized_le
    {βstar β u h H K M B R : ℝ}
    (hβstar : 0 < βstar) (hβ : βstar ≤ β)
    (hu : 0 < u) (hh : 1 ≤ h) (hK : 1 ≤ K) (hKH : K ≤ H) (hH : H ≤ R * K)
    (hR : 1 ≤ R) (hB : 0 ≤ B) (hM : 0 ≤ M) (hCount : M ≤ B * (h * H ^ 3))
    (hScale : u * K ^ 2 = 1) :
    (Real.log (1 + M) + (1 + 2 * Real.log 2)) / (β * (u * (h * H ^ 3))) ≤
      (Real.log (1 + B) + 3 * Real.log R + 8 + 2 * Real.log 2) /
        (βstar * Real.sqrt K) := by
  have hβ₀ : 0 < β := hβstar.trans_le hβ
  have hh₀ : 0 < h := zero_lt_one.trans_le hh
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hH₁ : 1 ≤ H := hK.trans hKH
  have hH₀ : 0 < H := zero_lt_one.trans_le hH₁
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hV₁ : 1 ≤ h * H ^ 3 :=
    one_le_mul_of_one_le_of_one_le hh (one_le_pow₀ hH₁)
  have hV₀ : 0 < h * H ^ 3 := zero_lt_one.trans_le hV₁
  have hLogCount :
      Real.log (1 + M) ≤ Real.log (1 + B) + Real.log h + 3 * Real.log H := by
    calc
      _ ≤ Real.log ((1 + B) * (h * H ^ 3)) := Real.log_le_log (by positivity) (by
        linarith only [hCount, hV₁, show (1 + B) * (h * H ^ 3) =
          h * H ^ 3 + B * (h * H ^ 3) by ring])
      _ = _ := by
        rw [Real.log_mul (by positivity : (1 + B) ≠ 0) hV₀.ne',
          Real.log_mul hh₀.ne' (pow_pos hH₀ _).ne', Real.log_pow]
        norm_num
        ring
  have hLogH : Real.log H ≤ Real.log R + Real.log K := by
    rw [← Real.log_mul hR₀.ne' hK₀.ne']
    exact Real.log_le_log hH₀ hH
  have hLogh : Real.log h ≤ h := (Real.log_le_sub_one_of_pos hh₀).trans (by linarith)
  have hSqrt : 1 ≤ Real.sqrt K := Real.one_le_sqrt.mpr hK
  have hSqrt₀ : 0 < Real.sqrt K := zero_lt_one.trans_le hSqrt
  have hLogK : Real.log K ≤ 2 * Real.sqrt K := by
    calc
      Real.log K = Real.log ((Real.sqrt K) ^ 2) :=
        congrArg Real.log (Real.sq_sqrt hK₀.le).symm
      _ = 2 * Real.log (Real.sqrt K) := by rw [Real.log_pow]; norm_num
      _ ≤ 2 * Real.sqrt K := by linarith only [Real.log_le_sub_one_of_pos hSqrt₀]
  let C := Real.log (1 + B) + 3 * Real.log R + 1 + 2 * Real.log 2
  have hC : 0 ≤ C := by
    dsimp [C]
    have h₁ := Real.log_nonneg (show 1 ≤ 1 + B by linarith)
    have h₂ := Real.log_nonneg hR
    have h₃ := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
    linarith
  have hNumer :
      Real.log (1 + M) + (1 + 2 * Real.log 2) ≤ (C + 7) * (h * Real.sqrt K) := by
    have hP : 1 ≤ h * Real.sqrt K := one_le_mul_of_one_le_of_one_le hh hSqrt
    have hCP := mul_le_mul_of_nonneg_left hP hC
    have hhP := le_mul_of_one_le_right hh₀.le hSqrt
    have hSP := le_mul_of_one_le_left hSqrt₀.le hh
    simp only [mul_one] at hCP
    dsimp only [C] at *
    linarith only [hLogCount, hLogH, hLogh, hLogK, hCP, hhP, hSP,
      show (Real.log (1 + B) + 3 * Real.log R + 1 + 2 * Real.log 2 + 7) *
        (h * Real.sqrt K) =
        (Real.log (1 + B) + 3 * Real.log R + 1 + 2 * Real.log 2) *
          (h * Real.sqrt K) + 7 * (h * Real.sqrt K) by ring]
  have hScale' : βstar * (h * K) ≤ β * (u * (h * H ^ 3)) :=
    mul_le_mul hβ (exchangeFilling_healingLength_le_energyVolume hu hh₀.le hK₀ hKH hScale)
      (mul_nonneg hh₀.le hK₀.le) hβ₀.le
  have hDen : 0 < βstar * (h * K) := by positivity
  calc
    _ ≤ ((C + 7) * (h * Real.sqrt K)) / (β * (u * (h * H ^ 3))) :=
      div_le_div_of_nonneg_right hNumer (by positivity)
    _ ≤ ((C + 7) * (h * Real.sqrt K)) / (βstar * (h * K)) :=
      div_le_div_of_nonneg_left (by positivity) hDen hScale'
    _ = _ := by
      apply (div_eq_div_iff hDen.ne' (mul_pos hβstar hSqrt₀).ne').2
      calc
        _ = (C + 7) * h * βstar * Real.sqrt K ^ 2 := by ring
        _ = _ := by rw [Real.sq_sqrt hK₀.le]; dsimp [C]; ring

private theorem exchangeFilling_discard_exp_le {βstar β u : ℝ}
    (hβstar : 0 < βstar) (hβ : βstar ≤ β) (hu : 0 < u) :
    Real.exp (-(β * u⁻¹)) ≤ 4 * u ^ 2 / βstar ^ 2 := by
  let x := βstar * u⁻¹
  have hx : 0 < x := mul_pos hβstar (inv_pos.mpr hu)
  have hHalf : x / 2 ≤ Real.exp (x / 2) := by
    linarith only [Real.add_one_le_exp (x / 2)]
  have hSq := pow_le_pow_left₀ (div_nonneg hx.le (by norm_num)) hHalf 2
  rw [pow_two (Real.exp (x / 2)), ← Real.exp_add, add_halves] at hSq
  have hInv : Real.exp (-x) ≤ 4 / x ^ 2 := by
    rw [Real.exp_neg]
    apply (inv_le_iff_one_le_mul₀ (Real.exp_pos x)).2
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (sq_pos_of_pos hx)).2
    nlinarith only [hSq]
  calc
    _ ≤ Real.exp (-x) := Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right hβ (inv_nonneg.mpr hu.le)))
    _ ≤ 4 / x ^ 2 := hInv
    _ = _ := by dsimp [x]; field_simp [hβstar.ne', hu.ne']

/-- Uniform normalized pressure bound for the discarded species on tori
of common side. The inverse-volume contribution is included. -/
theorem exchangeFilling_discardPressure_normalized_le {I : Type*} (tori : Finset I)
    (H : SideLength) {βstar β u : ℝ}
    (htori : 0 < tori.card) (hH : 1 ≤ H.val)
    (hβstar : 0 < βstar) (hβ : βstar ≤ β) (hu : 0 < u) :
    exchangeDiscardPressureBound tori (fun _ ↦ H) β u /
      (u * ((tori.card : ℝ) * H.val ^ 3)) ≤
      (8 / βstar ^ 3 * (βstar ^ (-(3 / 2 : ℝ)) + 52)) * u := by
  have hβ₀ : 0 < β := hβstar.trans_le hβ
  have hCard : 0 < (tori.card : ℝ) := by exact_mod_cast htori
  have hH₀ := H.property
  have hH₃ : 1 ≤ H.val ^ 3 := one_le_pow₀ hH
  have hThermal : β ^ (-(3 / 2 : ℝ)) ≤ βstar ^ (-(3 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hβstar hβ (by norm_num)
  have hFinite : 52 / H.val ^ 3 ≤ 52 := div_le_self (by norm_num) hH₃
  have hPref : 2 / β ≤ 2 / βstar := div_le_div_of_nonneg_left (by norm_num) hβstar hβ
  have hExp : Real.exp (-(β * u⁻¹)) / u ≤ (4 / βstar ^ 2) * u := by
    refine (div_le_div_of_nonneg_right (exchangeFilling_discard_exp_le hβstar hβ hu) hu.le).trans_eq ?_
    field_simp [hβstar.ne', hu.ne']
  calc
    _ = (2 / β) * (β ^ (-(3 / 2 : ℝ)) + 52 / H.val ^ 3) *
        (Real.exp (-(β * u⁻¹)) / u) := by
      unfold exchangeDiscardPressureBound
      simp only [Finset.sum_const, nsmul_eq_mul]
      field_simp [hβ₀.ne', hu.ne', hCard.ne', hH₀.ne']
    _ ≤ (2 / βstar) * (βstar ^ (-(3 / 2 : ℝ)) + 52) * ((4 / βstar ^ 2) * u) := by
      apply mul_le_mul _ hExp (by positivity) (by positivity)
      exact mul_le_mul hPref (add_le_add hThermal hFinite) (by positivity) (by positivity)
    _ = _ := by field_simp [hβstar.ne']; norm_num

end
end BoseEinstein
