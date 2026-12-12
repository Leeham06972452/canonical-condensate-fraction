import BoseEinstein.ExchangeFillingNativeUpperInteraction

/-! The physical upper-chart potential saving is the actual input plateau energy. -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {L M : SideLength} (o : Torus L) (p : Torus M)

local notation "Point" => ExchangeFillingChartPoint L M M
local notation "InputPoint" => Torus L ⊕ Torus M
local notation "inputVolume" => Measure.pi fun _ : ι ↦ localExchangeSumVolume L M
local notation "outputVolume" => Measure.pi fun _ : ι ↦ exchangeFillingWithSpectatorMeasure
  (localExchangeSumVolume L M) (volume : Measure (Torus M))

/-- Retain a physical pair weight only when both endpoints are in the plateau. -/
def exchangeFillingUpperPlateauPairWeight (P : Set (Torus L)) (w : Torus L → Torus L → ℝ≥0∞)
    (x y : Torus L) : ℝ≥0∞ := by
  classical
  exact if x ∈ P ∧ y ∈ P then w x y else 0

set_option maxHeartbeats 1000000 in
/-- Exact upper ideal pair control with a separate additive saving for
the original physical plateau pair, on the true native position volumes. -/
theorem lintegral_exchangeFillingCanonicalUpperIdealJoint_physicalPair_add_plateau_le {K d r : ℝ}
    (hK : 0 < K) (hL : 5 * K ≤ L.val) (hM : 5 * K ≤ M.val) (hr : 0 < r)
    (hrL : 6 * r < L.val) (hrM : 6 * r < M.val) (hRange : 3 * r ≤ K / 4) (hdr : d ≤ 2 * r)
    (w : Torus L → Torus L → ℝ≥0∞) (hw : Measurable (Function.uncurry w))
    (hNear : ∀ x y, w x y ≠ 0 → torusDistance L x y ≤ d)
    (P : Set (Torus L))
    (hPlateau : ∀ x ∈ P, localExchangeLift L o x ∈ localExchangeInset (5 * K) (3 * K / 2))
    (order : List ι) (hOrder : order.Nodup) {a b : ι} (hab : a ≠ b) (ha : a ∈ order) (hb : b ∈ order)
    (u : Lp ℂ 2 inputVolume) (U : (ι → InputPoint) → ℂ) (hU : Measurable U) (hu : u =ᵐ[inputVolume] U) :
    let V := exchangeFillingCanonicalUpperIdealJoint o p hK hL hM hr hrL hrM order u
    (∫⁻ z, ENNReal.ofReal (‖V z‖ ^ 2) * exchangeFillingRetainedPairWeight w (fun _ _ ↦ 0) (z a) (z b)
      ∂outputVolume) + (∫⁻ x, ENNReal.ofReal (‖u x‖ ^ 2) *
        exchangeFillingRetainedPairWeight (exchangeFillingUpperPlateauPairWeight P w) (fun _ _ ↦ 0)
          (.inl (x a)) (.inl (x b)) ∂inputVolume) ≤
      ∫⁻ x, ENNReal.ofReal (‖u x‖ ^ 2) *
        exchangeFillingRetainedPairWeight w (fun _ _ ↦ 0) (.inl (x a)) (.inl (x b)) ∂inputVolume := by
  classical
  let φ := canonicalExchangeRotationAngle (5 * K) (K / 2) (3 * K / 2)
  let c (x : Torus L) := Real.cos (localExchangeAngle L o φ x)
  let q (x y : Torus L) := ENNReal.ofReal ((c x * c y) ^ 2) * w x y
  let s := exchangeFillingUpperPlateauPairWeight P w
  let A (x : ι → InputPoint) := exchangeFillingRetainedPairWeight q (fun _ _ ↦ 0) (.inl (x a)) (.inl (x b))
  let B (x : ι → InputPoint) := exchangeFillingRetainedPairWeight s (fun _ _ ↦ 0) (.inl (x a)) (.inl (x b))
  let C (x : ι → InputPoint) := exchangeFillingRetainedPairWeight w (fun _ _ ↦ 0) (.inl (x a)) (.inl (x b))
  let F (x : ι → InputPoint) := ENNReal.ofReal (‖U x‖ ^ 2)
  have hF : Measurable F := ENNReal.measurable_ofReal.comp (hU.norm.pow_const 2)
  have hc : Measurable c := Real.continuous_cos.measurable.comp
    (((contDiff_canonicalExchangeRotationAngle _ _ _).continuous.measurable).comp
      (measurePreserving_localExchangeLift L o).measurable)
  have hq : Measurable (Function.uncurry q) :=
    (ENNReal.measurable_ofReal.comp (((hc.comp measurable_fst).mul (hc.comp measurable_snd)).pow_const 2)).mul hw
  have hPair : Measurable (fun x : ι → InputPoint ↦ ((Sum.inl (x a) : Point), (Sum.inl (x b) : Point))) :=
    (measurable_inl.comp (measurable_pi_apply a)).prodMk (measurable_inl.comp (measurable_pi_apply b))
  have hA : Measurable A := (measurable_exchangeFillingRetainedPairWeight q _ hq measurable_const).comp hPair
  dsimp only
  rw [lintegral_exchangeFillingCanonicalUpperIdealJoint_physicalPair_eq o p hK hL hM hr hrL hrM hRange hdr
    w hw hNear order hOrder hab ha hb u U hU hu]
  change (∫⁻ x, ENNReal.ofReal (‖u x‖ ^ 2) * A x ∂inputVolume) +
    (∫⁻ x, ENNReal.ofReal (‖u x‖ ^ 2) * B x ∂inputVolume) ≤
      ∫⁻ x, ENNReal.ofReal (‖u x‖ ^ 2) * C x ∂inputVolume
  have hEq (D : (ι → InputPoint) → ℝ≥0∞) :
      (∫⁻ x, ENNReal.ofReal (‖u x‖ ^ 2) * D x ∂inputVolume) = ∫⁻ x, F x * D x ∂inputVolume :=
    lintegral_congr_ae (hu.mono fun x hx ↦ by dsimp only [F]; rw [hx])
  rw [hEq A, hEq B, hEq C]
  have hFA : Measurable (fun x ↦ F x * A x) := hF.mul hA
  rw [← lintegral_add_left hFA]
  apply lintegral_mono
  intro x
  change F x * A x + F x * B x ≤ F x * C x
  rw [← mul_add]
  gcongr
  rcases ha' : x a with (y | y) <;> rcases hb' : x b with (z | z)
  · unfold A B C
    rw [ha', hb']
    change q y z + s y z ≤ w y z
    by_cases hBoth : y ∈ P ∧ z ∈ P
    · have hCos : c y = 0 := by
        unfold c localExchangeAngle φ
        simp only [Function.comp_apply]
        rw [canonicalExchangeRotationAngle_eq_pi_div_two_of_mem (by linarith : K / 2 < 3 * K / 2)
          (hPlateau y hBoth.1), Real.cos_pi_div_two]
      simp [q, s, exchangeFillingUpperPlateauPairWeight, hCos, hBoth]
    · simp only [s, exchangeFillingUpperPlateauPairWeight, hBoth, ite_false, add_zero]
      have hProd : (c y * c z) ^ 2 ≤ 1 := by
        have hY : c y ^ 2 ≤ 1 := by
          dsimp [c]
          nlinarith [Real.sin_sq_add_cos_sq (localExchangeAngle L o φ y), sq_nonneg (Real.sin (localExchangeAngle L o φ y))]
        have hZ : c z ^ 2 ≤ 1 := by
          dsimp [c]
          nlinarith [Real.sin_sq_add_cos_sq (localExchangeAngle L o φ z), sq_nonneg (Real.sin (localExchangeAngle L o φ z))]
        rw [mul_pow]
        exact (mul_le_of_le_one_right (sq_nonneg _) hZ).trans hY
      have hOne : ENNReal.ofReal ((c y * c z) ^ 2) ≤ 1 := by exact_mod_cast ENNReal.ofReal_le_ofReal hProd
      simpa [q] using (show ENNReal.ofReal ((c y * c z) ^ 2) * w y z ≤ 1 * w y z by gcongr)
  all_goals simp [A, B, C, ha', hb', exchangeFillingRetainedPairWeight]

end
end BoseEinstein
