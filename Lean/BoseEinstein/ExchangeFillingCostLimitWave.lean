import BoseEinstein.ExchangeFillingJointLimitWave
import BoseEinstein.ExchangeFillingScaleWave

/-!
# From exchange cutoff bounds to the coarse filling limit

The collar geometry supplies a volume proportional to (hH^2K).
The only contribution of order (A^{-1}) in the energy bound is the
kinetic cost on that collar. Number entropy and the pressure of the
discarded gas vanish on the dilute energy scale.
-/

namespace BoseEinstein

open Filter
open Set
open scoped Topology

noncomputable section

private def fillingEntropyConstant (βstar R countCap : ℝ) : ℝ :=
  (Real.log (1 + countCap) + 3 * Real.log R + 8 + 2 * Real.log 2) / βstar

private def fillingPressureConstant (βstar : ℝ) : ℝ :=
  8 / βstar ^ 3 * (βstar ^ (-(3 / 2 : ℝ)) + 52)

/-- Explicit controlling terms for the normalized centered exchange cost.
The enlargement enters the leading kinetic cost only through its reciprocal.
The constants in the vanishing error may depend on the fixed enlargement. -/
theorem exchangeFillingJointCost_le_of_collar {I : Type*} (tori : Finset I) (H : SideLength)
    {u K A R βstar β excess localCount shell screenCost rotateCost discardCount slope
      B D countCap kineticCap screenCap slopeCap : ℝ}
    (htori : 0 < tori.card) (hβstar : 0 < βstar) (hβ : βstar ≤ β)
    (hu : 0 < u) (hu₁ : u ≤ 1) (hK : 1 ≤ K) (hA : 1 ≤ A) (hR : 1 ≤ R)
    (hHlo : A * K ≤ H.val) (hHhi : H.val ≤ R * K) (hScale : u * K ^ 2 = 1)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hCountCap : 0 ≤ countCap) (hKineticCap : 0 ≤ kineticCap)
    (hScreenCap : 0 ≤ screenCap) (hSlopeCap : 0 ≤ slopeCap)
    (hExcess : 0 ≤ excess) (hLocal : 0 ≤ localCount) (hDiscard : 0 ≤ discardCount)
    (hShell : shell ≤ B * ((tori.card : ℝ) * H.val ^ 2 * K) + D * (excess / u))
    (hCount : localCount ≤ countCap * ((tori.card : ℝ) * H.val ^ 3))
    (hKinetic : screenCost + rotateCost ≤ kineticCap * u * shell)
    (hScreen : discardCount ≤ screenCap * u ^ 3 * shell)
    (hSlope : slope ≤ slopeCap * u) :
    let e := excess / ((tori.card : ℝ) * K)
    exchangeFillingJointCost β u ((tori.card : ℝ) * H.val ^ 3) slope excess localCount
      screenCost rotateCost discardCount (exchangeDiscardPressureBound tori (fun _ ↦ H) β u) ≤
      kineticCap * (B / A) + (1 + kineticCap * D) * e +
        u * (countCap + (1 + slopeCap) * screenCap * (B / A + D * e) +
          fillingPressureConstant βstar) + fillingEntropyConstant βstar R countCap / Real.sqrt K := by
  let h : ℝ := tori.card
  let V := h * H.val ^ 3
  let e := excess / (h * K)
  change exchangeFillingJointCost β u V slope excess localCount screenCost rotateCost discardCount
      (exchangeDiscardPressureBound tori (fun _ ↦ H) β u) ≤
    kineticCap * (B / A) + (1 + kineticCap * D) * e +
      u * (countCap + (1 + slopeCap) * screenCap * (B / A + D * e) +
        fillingPressureConstant βstar) + fillingEntropyConstant βstar R countCap / Real.sqrt K
  have hh : 0 < h := Nat.cast_pos.mpr htori
  have hh₁ : 1 ≤ h := by
    change (1 : ℝ) ≤ (tori.card : ℝ)
    exact_mod_cast (Nat.succ_le_of_lt htori : 1 ≤ tori.card)
  have hK₀ := zero_lt_one.trans_le hK
  have hKH : K ≤ H.val := (le_mul_of_one_le_left hK₀.le hA).trans hHlo
  have hH₁ := hK.trans hKH
  have hV : 0 < V := mul_pos hh (pow_pos H.property 3)
  have hUV : 0 < u * V := mul_pos hu hV
  have hnExcess : excess / (u * V) ≤ e := div_le_div_of_nonneg_left hExcess (mul_pos hh hK₀)
    (exchangeFilling_healingLength_le_energyVolume hu hh.le hK₀ hKH hScale)
  have hnLocal : u ^ 2 * localCount / (u * V) ≤ u * countCap := by
    apply (div_le_iff₀ hUV).2
    simpa only [V, h] using (mul_le_mul_of_nonneg_left hCount (sq_nonneg u)).trans_eq (by ring)
  have hnShell : shell / V ≤ B / A + D * e :=
    exchangeFilling_shell_normalized_le hu hh hK₀ hA hHlo hB hD hExcess hScale hShell
  have hnKinetic : (screenCost + rotateCost) / (u * V) ≤ kineticCap * (B / A + D * e) := by
    calc
      _ ≤ (kineticCap * u * shell) / (u * V) :=
        div_le_div_of_nonneg_right hKinetic hUV.le
      _ = kineticCap * (shell / V) := by field_simp [hu.ne', hV.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hnShell hKineticCap
  have hnDiscard : (u⁻¹ + slope) * discardCount / (u * V) ≤
      u * ((1 + slopeCap) * screenCap * (B / A + D * e)) := by
    have hInv : u ≤ u⁻¹ := hu₁.trans ((one_le_inv₀ hu).2 hu₁)
    have hSlope' : u⁻¹ + slope ≤ (1 + slopeCap) * u⁻¹ := by
      have h := hSlope.trans (mul_le_mul_of_nonneg_left hInv hSlopeCap)
      linarith only [h, show (1 + slopeCap) * u⁻¹ = u⁻¹ + slopeCap * u⁻¹ by ring]
    have hPrice : 0 ≤ (1 + slopeCap) * u⁻¹ := by positivity
    calc
      _ ≤ ((1 + slopeCap) * u⁻¹ * (screenCap * u ^ 3 * shell)) / (u * V) :=
        div_le_div_of_nonneg_right
          (mul_le_mul hSlope' hScreen hDiscard hPrice) hUV.le
      _ = u * ((1 + slopeCap) * screenCap * (shell / V)) := by
        field_simp [hu.ne', hV.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hnShell (by positivity)) hu.le
  have hnEntropy := exchangeFilling_numberEntropy_normalized_le hβstar hβ hu hh₁ hK hKH hHhi
    hR hCountCap hLocal hCount hScale
  have hnEntropy' :
      ((Real.log (1 + localCount) + (1 + 2 * Real.log 2)) / β) / (u * V) ≤
        fillingEntropyConstant βstar R countCap / Real.sqrt K := by
    simpa only [div_div, V, h, fillingEntropyConstant] using hnEntropy
  have hnPressure :
      exchangeDiscardPressureBound tori (fun _ ↦ H) β u / (u * V) ≤ fillingPressureConstant βstar * u :=
    exchangeFilling_discardPressure_normalized_le tori H htori hH₁ hβstar hβ hu
  unfold exchangeFillingJointCost
  rw [add_div, add_div, add_div, add_div, add_div]
  calc
    _ ≤ e + u * countCap + fillingEntropyConstant βstar R countCap / Real.sqrt K +
        kineticCap * (B / A + D * e) + u * ((1 + slopeCap) * screenCap * (B / A + D * e)) +
        fillingPressureConstant βstar * u :=
      add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
        hnExcess hnLocal) hnEntropy') hnKinetic) hnDiscard) hnPressure
    _ = _ := by ring

/-- Raw bounds on the cutoff collar yield the energy and number error
allowances for the coarse filling comparison. The number of tested tori and
their common side may vary along the limit. -/
theorem eventually_exchangeFilling_cost_and_collar {ι I : Type*} {l : Filter ι}
    (tori : ι → Finset I) (H : ι → SideLength)
    {u K β excess localCount shell screenCost rotateCost discardCount slope : ι → ℝ}
    {A R βstar B D countCap kineticCap screenCap slopeCap : ℝ}
    (hβstar : 0 < βstar) (hA : 1 ≤ A) (hR : 1 ≤ R)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hCountCap : 0 ≤ countCap)
    (hKineticCap : 0 ≤ kineticCap) (hScreenCap : 0 ≤ screenCap) (hSlopeCap : 0 ≤ slopeCap)
    (hu : Tendsto u l (𝓝 0)) (hK : Tendsto K l atTop)
    (hExcess : Tendsto (fun i ↦ excess i / (((tori i).card : ℝ) * K i)) l (𝓝 0))
    (hScale : ∀ᶠ i in l, 0 < (tori i).card ∧ βstar ≤ β i ∧ 0 < u i ∧
      A * K i ≤ (H i).val ∧ (H i).val ≤ R * K i ∧ u i * K i ^ 2 = 1)
    (hBounds : ∀ᶠ i in l, 0 ≤ excess i ∧ 0 ≤ localCount i ∧ 0 ≤ discardCount i ∧
      shell i ≤ B * (((tori i).card : ℝ) * (H i).val ^ 2 * K i) + D * (excess i / u i) ∧
      localCount i ≤ countCap * (((tori i).card : ℝ) * (H i).val ^ 3) ∧
      screenCost i + rotateCost i ≤ kineticCap * u i * shell i ∧
      discardCount i ≤ screenCap * u i ^ 3 * shell i ∧ slope i ≤ slopeCap * u i) :
    ∃ err shellErr : ι → ℝ, Tendsto err l (𝓝 0) ∧ Tendsto shellErr l (𝓝 0) ∧
      (∀ᶠ i in l, exchangeFillingJointCost (β i) (u i) (((tori i).card : ℝ) * (H i).val ^ 3)
        (slope i) (excess i) (localCount i) (screenCost i) (rotateCost i) (discardCount i)
        (exchangeDiscardPressureBound (tori i) (fun _ ↦ H i) (β i) (u i)) ≤
          kineticCap * (B / A) + err i) ∧
      ∀ᶠ i in l, shell i / (((tori i).card : ℝ) * (H i).val ^ 3) ≤ B / A + shellErr i := by
  let e (i : ι) := excess i / (((tori i).card : ℝ) * K i)
  let err (i : ι) := (1 + kineticCap * D) * e i +
    u i * (countCap + (1 + slopeCap) * screenCap * (B / A + D * e i) +
      fillingPressureConstant βstar) + fillingEntropyConstant βstar R countCap / Real.sqrt (K i)
  have hSqrtInv : Tendsto (fun i ↦ (Real.sqrt (K i))⁻¹) l (𝓝 0) := by
    have hCont : ContinuousAt Real.sqrt (0 : ℝ) := Real.continuous_sqrt.continuousAt
    have hs : Tendsto (fun i ↦ Real.sqrt ((K i)⁻¹)) l (𝓝 (Real.sqrt 0)) :=
      hCont.tendsto.comp (tendsto_inv_atTop_zero.comp hK)
    simpa only [Real.sqrt_zero, Real.sqrt_inv] using hs
  have hConst :
      Tendsto (fun i ↦ countCap + (1 + slopeCap) * screenCap * (B / A + D * e i) +
        fillingPressureConstant βstar) l
        (𝓝 (countCap + (1 + slopeCap) * screenCap * (B / A + D * 0) +
          fillingPressureConstant βstar)) :=
    (tendsto_const_nhds.add ((tendsto_const_nhds.add (hExcess.const_mul D)).const_mul
      ((1 + slopeCap) * screenCap))).add_const _
  have hErr : Tendsto err l (𝓝 0) := by
    simpa only [err, e, div_eq_mul_inv, mul_zero, zero_mul, zero_add] using
      (((hExcess.const_mul (1 + kineticCap * D)).add (hu.mul hConst)).add
        (hSqrtInv.const_mul (fillingEntropyConstant βstar R countCap)))
  refine ⟨err, fun i ↦ D * e i, hErr, ?_, ?_, ?_⟩
  · simpa only [mul_zero] using hExcess.const_mul D
  · filter_upwards [(tendsto_order.1 hu).2 1 zero_lt_one, (tendsto_atTop.1 hK) 1, hScale, hBounds]
        with i hui hKi hs hb
    obtain ⟨hc, hβi, hu₀, hlo, hhi, hscale⟩ := hs
    obtain ⟨he, hl, hd, hsh, hn, hk, hsc, hsl⟩ := hb
    have h := exchangeFillingJointCost_le_of_collar (tori i) (H i) hc hβstar hβi hu₀ hui.le hKi
      hA hR hlo hhi hscale hB hD hCountCap hKineticCap hScreenCap hSlopeCap he hl hd hsh hn hk hsc hsl
    simpa only [err, e, add_assoc] using h
  · filter_upwards [(tendsto_atTop.1 hK) 1, hScale, hBounds] with i hKi hs hb
    obtain ⟨hc, _, hu₀, hlo, _, hscale⟩ := hs
    have hCard : 0 < ((tori i).card : ℝ) := Nat.cast_pos.mpr hc
    exact exchangeFilling_shell_normalized_le hu₀ hCard (zero_lt_one.trans_le hKi)
      hA hlo hB hD hb.1 hscale hb.2.2.2.1

/-- The normalized exchange comparison and its collar count imply coarse
filling once the geometric costs fit inside the thermal density gap. -/
theorem eventually_exchangeFilling_of_geometricCosts
    {d input f trialFree trialDensity s b trialErr jointCost shellDensity : ℕ → ℝ}
    {b₀ D cost shellCost δ : ℝ}
    (hδ : 0 < δ) (hGap : ∀ᶠ n in atTop, b n + δ ≤ 1)
    (hD : ∀ᶠ n in atTop, d n ∈ Icc 0 D)
    (hb : Tendsto b atTop (𝓝 b₀)) (hs : Tendsto s atTop (𝓝 (2 * (1 + b₀))))
    (hTrialDensity : Tendsto trialDensity atTop (𝓝 1))
    (hTrialErr : Tendsto trialErr atTop (𝓝 0))
    (hShell : ∀ᶠ n in atTop, |d n - input n| ≤ shellDensity n)
    (hTrial : ∀ᶠ n in atTop, trialFree n ≤ localScatteringPolynomial (b n) 1 + trialErr n)
    (hBalance : ∀ᶠ n in atTop, f n - s n * d n ≤
      trialFree n - s n * trialDensity n + jointCost n)
    (hLower : ∀ (φ : ℕ → ℕ) (d₀ : ℝ), StrictMono φ →
      Tendsto (d ∘ φ) atTop (𝓝 d₀) →
      ∀ ε > 0, ∀ᶠ n in atTop, localScatteringPolynomial b₀ d₀ - ε ≤ f (φ n))
    (hCost : cost < (δ / 4) ^ 2) (hShellCost : shellCost < δ / 4)
    (hErrors : ∃ err shellErr : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
      Tendsto shellErr atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, jointCost n ≤ cost + err n) ∧
      ∀ᶠ n in atTop, shellDensity n ≤ shellCost + shellErr n) :
    ∀ᶠ n in atTop, b n + δ / 2 ≤ input n := by
  obtain ⟨err, shellErr, hErr, hShellErr, hJointCost, hShellDensity⟩ := hErrors
  apply eventually_exchangeFilling_of_centeredAuxiliaryDefect hδ hGap hD hb hs hTrialDensity
    hErr hTrialErr hShellErr _ hTrial _ hLower hCost hShellCost
  · filter_upwards [hShell, hShellDensity] with n h₁ h₂
    exact h₁.trans h₂
  · filter_upwards [hBalance, hJointCost] with n h₁ h₂
    linarith only [h₁, h₂]

end
end BoseEinstein
