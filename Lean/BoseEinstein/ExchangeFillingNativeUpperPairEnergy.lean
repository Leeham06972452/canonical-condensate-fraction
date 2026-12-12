import BoseEinstein.ExchangeFillingNativePairOccupation
import BoseEinstein.PositionWeightedMass

/-! The summed real-valued upper bounded-interaction saving. -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal
noncomputable section

open private measurable_exchangeFillingNativeArmPairWeight exchangeFillingNativeArmWeight_bounds
  from BoseEinstein.ExchangeFillingNativePairOccupation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {L M : SideLength} (o : Torus L) (p : Torus M)

local notation "Point" => ExchangeFillingChartPoint L M M
local notation "InputPoint" => Torus L ⊕ Torus M
local notation "inputVolume" => Measure.pi fun _ : ι ↦ localExchangeSumVolume L M
local notation "outputVolume" => Measure.pi fun _ : ι ↦ exchangeFillingWithSpectatorMeasure
  (localExchangeSumVolume L M) (volume : Measure (Torus M))

private theorem integral_exchangeFilling_weighted_norm_sq_ofReal {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (g : X → ℝ) (hg : Measurable g) (hg₀ : ∀ x, 0 ≤ g x) {D : ℝ} (hgD : ∀ x, g x ≤ D) (u : Lp ℂ 2 μ) :
    ENNReal.ofReal (∫ x, g x * ‖u x‖ ^ 2 ∂μ) = ∫⁻ x, ENNReal.ofReal (‖u x‖ ^ 2) * ENNReal.ofReal (g x) ∂μ := by
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_weighted_norm_sq g hg hg₀ hgD u)
    (ae_of_all _ fun x ↦ mul_nonneg (hg₀ x) (sq_nonneg _))]
  exact lintegral_congr fun x ↦ by rw [ENNReal.ofReal_mul (hg₀ x), mul_comm]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The physical output pair energy plus the input plateau pair energy
is bounded by the original physical input pair energy, summed over labels. -/
theorem integral_exchangeFillingCanonicalUpperIdealJoint_orderedPair_add_plateau_le {K d r : ℝ}
    (hK : 0 < K) (hL : 5 * K ≤ L.val) (hM : 5 * K ≤ M.val) (hr : 0 < r)
    (hrL : 6 * r < L.val) (hrM : 6 * r < M.val) (hRange : 3 * r ≤ K / 4) (hdr : d ≤ 2 * r)
    (w : Torus L → Torus L → ℝ) (hw : Measurable (Function.uncurry w))
    {D : ℝ} (hD : 0 ≤ D) (hw₀ : ∀ x y, 0 ≤ w x y) (hwD : ∀ x y, w x y ≤ D)
    (hNear : ∀ x y, w x y ≠ 0 → torusDistance L x y ≤ d)
    (P : Set (Torus L)) (hP : MeasurableSet P)
    (hPlateau : ∀ x ∈ P, localExchangeLift L o x ∈ localExchangeInset (5 * K) (3 * K / 2))
    (order : List ι) (hOrder : order.Nodup) (hAll : ∀ a, a ∈ order)
    (u : Lp ℂ 2 inputVolume) (U : (ι → InputPoint) → ℂ) (hU : Measurable U) (hu : u =ᵐ[inputVolume] U) :
    let V := exchangeFillingCanonicalUpperIdealJoint o p hK hL hM hr hrL hrM order u
    let wP (x y : Torus L) := (P ×ˢ P).indicator (Function.uncurry w) (x, y)
    (∫ z, exchangeFillingNativeArmOrderedPairs (L := L) (M := M) (some false) w z * ‖V z‖ ^ 2 ∂outputVolume) +
      (∫ x, exchangeFillingNativeArmOrderedPairs (L := L) (M := M) (some false) wP (Sum.inl ∘ x) *
        ‖u x‖ ^ 2 ∂inputVolume) ≤
      ∫ x, exchangeFillingNativeArmOrderedPairs (L := L) (M := M) (some false) w (Sum.inl ∘ x) * ‖u x‖ ^ 2 ∂inputVolume := by
  classical
  intro V wP
  let A (q : Torus L → Torus L → ℝ) := exchangeFillingNativeArmPairWeight (L := L) (M := M) (some false) q
  let wE (x y : Torus L) := ENNReal.ofReal (w x y)
  have hwE : Measurable (Function.uncurry wE) := ENNReal.measurable_ofReal.comp hw
  have hwP : Measurable (Function.uncurry wP) := hw.indicator (hP.prod hP)
  have hwP₀ (x y : Torus L) : 0 ≤ wP x y := by simp only [wP, indicator_apply]; split <;> simp [hw₀]
  have hwPD (x y : Torus L) : wP x y ≤ D := by simp only [wP, indicator_apply]; split <;> first | exact hwD x y | exact hD
  have hAu (a b : ι) (q : Torus L → Torus L → ℝ) (hq : Measurable (Function.uncurry q)) :
      Measurable (fun x : ι → InputPoint ↦ A q (.inl (x a)) (.inl (x b))) := by
    have ha : Measurable (fun x : ι → InputPoint ↦ (Sum.inl (x a) : Point)) := measurable_inl.comp (measurable_pi_apply a)
    have hb : Measurable (fun x : ι → InputPoint ↦ (Sum.inl (x b) : Point)) := measurable_inl.comp (measurable_pi_apply b)
    exact (measurable_exchangeFillingNativeArmPairWeight (L := L) (M := M) (some false) q hq).comp (ha.prodMk hb)
  have hAV (a b : ι) : Measurable (fun z : ι → Point ↦ A w (z a) (z b)) := by
    have hEval : Measurable (fun z : ι → Point ↦ (z a, z b)) := (measurable_pi_apply a).prodMk (measurable_pi_apply b)
    exact (measurable_exchangeFillingNativeArmPairWeight (L := L) (M := M) (some false) w hw).comp hEval
  have hIu (a b : ι) (q : Torus L → Torus L → ℝ) (hq : Measurable (Function.uncurry q))
      (hq₀ : ∀ x y, 0 ≤ q x y) (hqD : ∀ x y, q x y ≤ D) :
      Integrable (fun x : ι → InputPoint ↦ A q (.inl (x a)) (.inl (x b)) * ‖u x‖ ^ 2) inputVolume :=
    integrable_weighted_norm_sq _ (hAu a b q hq)
      (fun x ↦ (exchangeFillingNativeArmWeight_bounds (L := L) (M := M) (some false) q hD hq₀ hqD (.inl (x a)) (.inl (x b))).1)
      (fun x ↦ (exchangeFillingNativeArmWeight_bounds (L := L) (M := M) (some false) q hD hq₀ hqD (.inl (x a)) (.inl (x b))).2) u
  have hIV (a b : ι) : Integrable (fun z : ι → Point ↦ A w (z a) (z b) * ‖V z‖ ^ 2) outputVolume :=
    integrable_weighted_norm_sq _ (hAV a b)
      (fun z ↦ (exchangeFillingNativeArmWeight_bounds (L := L) (M := M) (some false) w hD hw₀ hwD (z a) (z b)).1)
      (fun z ↦ (exchangeFillingNativeArmWeight_bounds (L := L) (M := M) (some false) w hD hw₀ hwD (z a) (z b)).2) V
  have hE (x y : Point) : ENNReal.ofReal (A w x y) = exchangeFillingRetainedPairWeight wE (fun _ _ ↦ 0) x y := by
    rcases x with (x | x) | x <;> rcases y with (y | y) | y <;>
      simp [A, wE, exchangeFillingNativeArmPairWeight, exchangeFillingRetainedPairWeight]
  have hEP (x y : Point) : ENNReal.ofReal (A wP x y) = exchangeFillingRetainedPairWeight
      (exchangeFillingUpperPlateauPairWeight P wE) (fun _ _ ↦ 0) x y := by
    rcases x with (x | x) | x <;> rcases y with (y | y) | y <;>
      simp [A, wP, wE, exchangeFillingNativeArmPairWeight, exchangeFillingRetainedPairWeight,
        exchangeFillingUpperPlateauPairWeight, indicator_apply, mem_prod]
    split <;> simp
  have hPair (a b : ι) (hab : a ≠ b) :
      (∫ z, A w (z a) (z b) * ‖V z‖ ^ 2 ∂outputVolume) +
        (∫ x, A wP (.inl (x a)) (.inl (x b)) * ‖u x‖ ^ 2 ∂inputVolume) ≤
        ∫ x, A w (.inl (x a)) (.inl (x b)) * ‖u x‖ ^ 2 ∂inputVolume := by
    have h₁ := integral_exchangeFilling_weighted_norm_sq_ofReal _ (hAV a b)
      (fun z ↦ (exchangeFillingNativeArmWeight_bounds (L := L) (M := M) (some false) w hD hw₀ hwD (z a) (z b)).1)
      (fun z ↦ (exchangeFillingNativeArmWeight_bounds (L := L) (M := M) (some false) w hD hw₀ hwD (z a) (z b)).2) V
    have h₂ := integral_exchangeFilling_weighted_norm_sq_ofReal _ (hAu a b wP hwP)
      (fun x ↦ (exchangeFillingNativeArmWeight_bounds (L := L) (M := M) (some false) wP hD hwP₀ hwPD (.inl (x a)) (.inl (x b))).1)
      (fun x ↦ (exchangeFillingNativeArmWeight_bounds (L := L) (M := M) (some false) wP hD hwP₀ hwPD (.inl (x a)) (.inl (x b))).2) u
    have h₃ := integral_exchangeFilling_weighted_norm_sq_ofReal _ (hAu a b w hw)
      (fun x ↦ (exchangeFillingNativeArmWeight_bounds (L := L) (M := M) (some false) w hD hw₀ hwD (.inl (x a)) (.inl (x b))).1)
      (fun x ↦ (exchangeFillingNativeArmWeight_bounds (L := L) (M := M) (some false) w hD hw₀ hwD (.inl (x a)) (.inl (x b))).2) u
    have hOut₀ : 0 ≤ ∫ z, A w (z a) (z b) * ‖V z‖ ^ 2 ∂outputVolume :=
      integral_nonneg fun z ↦ mul_nonneg (exchangeFillingNativeArmWeight_bounds (L := L) (M := M) (some false) w hD hw₀ hwD (z a) (z b)).1
        (sq_nonneg ‖V z‖)
    have hP₀ : 0 ≤ ∫ x, A wP (.inl (x a)) (.inl (x b)) * ‖u x‖ ^ 2 ∂inputVolume :=
      integral_nonneg fun x ↦ mul_nonneg
      (exchangeFillingNativeArmWeight_bounds (L := L) (M := M) (some false) wP hD hwP₀ hwPD (.inl (x a)) (.inl (x b))).1 (sq_nonneg ‖u x‖)
    have hIn₀ : 0 ≤ ∫ x, A w (.inl (x a)) (.inl (x b)) * ‖u x‖ ^ 2 ∂inputVolume :=
      integral_nonneg fun x ↦ mul_nonneg
        (exchangeFillingNativeArmWeight_bounds (L := L) (M := M) (some false) w hD hw₀ hwD (.inl (x a)) (.inl (x b))).1
        (sq_nonneg ‖u x‖)
    apply (ENNReal.ofReal_le_ofReal_iff hIn₀).mp
    rw [ENNReal.ofReal_add hOut₀ hP₀, h₁, h₂, h₃]
    simp_rw [hE, hEP]
    exact lintegral_exchangeFillingCanonicalUpperIdealJoint_physicalPair_add_plateau_le o p hK hL hM hr hrL hrM
      hRange hdr wE hwE (fun x y hh ↦ hNear x y fun h0 ↦ hh (by simp [wE, h0])) P hPlateau
      order hOrder hab (hAll a) (hAll b) u U hU hu
  unfold exchangeFillingNativeArmOrderedPairs
  simp_rw [Finset.sum_mul]
  change (∫ z, ∑ a, ∑ b, (if a = b then 0 else A w (z a) (z b)) * ‖V z‖ ^ 2 ∂outputVolume) +
    (∫ x, ∑ a, ∑ b, (if a = b then 0 else A wP (.inl (x a)) (.inl (x b))) * ‖u x‖ ^ 2 ∂inputVolume) ≤
    ∫ x, ∑ a, ∑ b, (if a = b then 0 else A w (.inl (x a)) (.inl (x b))) * ‖u x‖ ^ 2 ∂inputVolume
  have hVsum (a b : ι) : Integrable (fun z : ι → Point ↦ (if a = b then 0 else A w (z a) (z b)) * ‖V z‖ ^ 2)
      outputVolume := by by_cases h : a = b <;> simp [h, hIV]
  have hUsum (a b : ι) (q : Torus L → Torus L → ℝ) (hq : Measurable (Function.uncurry q))
      (hq₀ : ∀ x y, 0 ≤ q x y) (hqD : ∀ x y, q x y ≤ D) :
      Integrable (fun x : ι → InputPoint ↦ (if a = b then 0 else A q (.inl (x a)) (.inl (x b))) * ‖u x‖ ^ 2)
        inputVolume := by by_cases h : a = b <;> simp [h, hIu a b q hq hq₀ hqD]
  rw [integral_finsetSum _ (fun a _ ↦ integrable_finsetSum _ (fun b _ ↦ hVsum a b)),
    integral_finsetSum _ (fun a _ ↦ integrable_finsetSum _ (fun b _ ↦ hUsum a b wP hwP hwP₀ hwPD)),
    integral_finsetSum _ (fun a _ ↦ integrable_finsetSum _ (fun b _ ↦ hUsum a b w hw hw₀ hwD))]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _
  rw [integral_finsetSum _ (fun b _ ↦ hVsum a b),
    integral_finsetSum _ (fun b _ ↦ hUsum a b wP hwP hwP₀ hwPD),
    integral_finsetSum _ (fun b _ ↦ hUsum a b w hw hw₀ hwD), ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro b _
  by_cases hab : a = b
  · simp [hab]
  · simpa only [hab, ite_false, Function.comp_apply] using hPair a b hab

end
end BoseEinstein
