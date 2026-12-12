import BoseEinstein.ExchangeFillingNativeUpperPairScreen

/-! Exact physical pair savings of the actual upper native exchange. -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal BigOperators
noncomputable section

open private exchangeFillingChartCos from BoseEinstein.ExchangeFillingLabelledSmoothWave
open private measurable_exchangeFillingNativeRoutingValue from BoseEinstein.ExchangeFillingNativeRoutingWave
open private measurable_screeningAmplitude from BoseEinstein.ExchangeFillingScreeningIsometryWave

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {L M : SideLength} (o : Torus L) (p : Torus M)

local notation "Point" => ExchangeFillingChartPoint L M M
local notation "InputPoint" => Torus L ⊕ Torus M
local notation "inputVolume" => Measure.pi fun _ : ι ↦ localExchangeSumVolume L M
local notation "outputVolume" => Measure.pi fun _ : ι ↦ exchangeFillingWithSpectatorMeasure
  (localExchangeSumVolume L M) (volume : Measure (Torus M))
local notation:max "upperAngle" K:arg => (canonicalExchangeRotationAngle (5 * K) (K / 2) (3 * K / 2))
local notation:max "upperScreen" K:arg => (canonicalExchangeInsetCutoff (5 * K) (K / 8) (K / 4))

private theorem measurable_canonicalUpperIdealScreenAngles {K r : ℝ} (hK : 0 < K)
    (hM : 5 * K ≤ M.val) (hr : 0 < r) (hrL : 6 * r < L.val) (hrM : 6 * r < M.val) :
    ∀ a, Measurable (exchangeFillingNativeScreenAngle (ι := ι) o p (upperScreen K) r true a) :=
  (exchangeFillingNativeScreenAngle_smooth o p (by positivity : 0 < K / 8) hM hr hrL hrM
    (contDiff_canonicalExchangeInsetCutoff _ _ _)
    (support_canonicalExchangeInsetCutoff_subset (by linarith : K / 8 < K / 4)) true).measurable o p

private theorem measurable_canonicalUpperRotationAngle (K : ℝ) : Measurable (upperAngle K) :=
  (contDiff_canonicalExchangeRotationAngle _ _ _).continuous.measurable

private theorem support_canonicalUpperRotationAngle {K : ℝ} (hK : 0 < K) :
    Function.support (upperAngle K) ⊆ localHalfOpenCube 0 (5 * K) :=
  fun _ hx ↦ localExchangeInset_subset (by positivity : 0 < K / 2)
    (support_canonicalExchangeRotationAngle_subset (by linarith : K / 2 < 3 * K / 2) hx)

/-- The native labelled Hilbert-space map used in the upper ideal exchange. -/
def exchangeFillingCanonicalUpperIdealJoint {K r : ℝ} (hK : 0 < K) (hL : 5 * K ≤ L.val) (hM : 5 * K ≤ M.val)
    (hr : 0 < r) (hrL : 6 * r < L.val) (hrM : 6 * r < M.val) (order : List ι) :
    Lp ℂ 2 inputVolume →ₗᵢ[ℂ] Lp ℂ 2 outputVolume :=
  exchangeFillingNativeJointRotation o p hL hM
    (exchangeFillingNativeScreenAngle o p (upperScreen K) r true)
    (measurable_canonicalUpperIdealScreenAngles o p hK hM hr hrL hrM)
    (exchangeFillingNativeScreenAngle_eq_zero_of_physical o p (upperScreen K) r true)
    (upperAngle K) (measurable_canonicalUpperRotationAngle K) (support_canonicalUpperRotationAngle hK) order

set_option maxHeartbeats 1000000 in
/-- Screening preserves the expectation of any observable that ignores
the route tags and keeps the underlying positions. -/
theorem lintegral_exchangeFillingNativeRouting_forgetObservable
    (θ : ι → (ι → InputPoint) → ℝ) (hθ : ∀ a, Measurable (θ a))
    (hPhysical : ∀ x a u, x a = Sum.inl u → θ a x = 0)
    (U : (ι → InputPoint) → ℂ) (hU : Measurable U) (A : (ι → InputPoint) → ℝ≥0∞) (hA : Measurable A) :
    (∫⁻ z, ENNReal.ofReal (‖exchangeFillingNativeRoutingValue θ U z‖ ^ 2) *
      A (fun i ↦ exchangeFillingForgetRoute (z i)) ∂outputVolume) =
      ∫⁻ x, ENNReal.ofReal (‖U x‖ ^ 2) * A x ∂inputVolume := by
  rw [lintegral_exchangeFillingNativeRouting_observable θ hθ hPhysical U hU (fun x _ ↦ A x) (hA.comp measurable_fst)]
  have hTerm (d : ι → Bool) : Measurable (fun x ↦
      ENNReal.ofReal (exchangeScreenAssignmentAmplitude (fun b ↦ θ b x) d ^ 2) *
        ENNReal.ofReal (‖U x‖ ^ 2) * A x) :=
    ((ENNReal.measurable_ofReal.comp ((measurable_screeningAmplitude θ hθ d).pow_const 2)).mul
      (ENNReal.measurable_ofReal.comp (hU.norm.pow_const 2))).mul hA
  rw [← lintegral_finsetSum _ (fun d _ ↦ hTerm d)]
  apply lintegral_congr
  intro x
  simp only [mul_assoc, ← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _),
    sum_exchangeScreenAssignmentAmplitude_sq, ENNReal.ofReal_one, one_mul]

set_option maxHeartbeats 1500000 in
/-- The actual upper exchange charges exactly the original physical
pair weight times its two stay probabilities. No auxiliary input is
charged for this physical-only observable. -/
theorem lintegral_exchangeFillingCanonicalUpperIdealJoint_physicalPair_eq {K d r : ℝ}
    (hK : 0 < K) (hL : 5 * K ≤ L.val) (hM : 5 * K ≤ M.val) (hr : 0 < r)
    (hrL : 6 * r < L.val) (hrM : 6 * r < M.val) (hRange : 3 * r ≤ K / 4) (hdr : d ≤ 2 * r)
    (w : Torus L → Torus L → ℝ≥0∞) (hw : Measurable (Function.uncurry w))
    (hNear : ∀ x y, w x y ≠ 0 → torusDistance L x y ≤ d)
    (order : List ι) (hOrder : order.Nodup) {a b : ι} (hab : a ≠ b) (ha : a ∈ order) (hb : b ∈ order)
    (u : Lp ℂ 2 inputVolume) (U : (ι → InputPoint) → ℂ) (hU : Measurable U) (hu : u =ᵐ[inputVolume] U) :
    let V := exchangeFillingCanonicalUpperIdealJoint o p hK hL hM hr hrL hrM order u
    let c (x : Torus L) := Real.cos (localExchangeAngle L o (upperAngle K) x)
    let stay (x y : Torus L) := ENNReal.ofReal ((c x * c y) ^ 2) * w x y
    (∫⁻ z, ENNReal.ofReal (‖V z‖ ^ 2) * exchangeFillingRetainedPairWeight w (fun _ _ ↦ 0) (z a) (z b)
      ∂outputVolume) = ∫⁻ x, ENNReal.ofReal (‖u x‖ ^ 2) *
        exchangeFillingRetainedPairWeight stay (fun _ _ ↦ 0) (.inl (x a)) (.inl (x b)) ∂inputVolume := by
  let θ := exchangeFillingNativeScreenAngle (ι := ι) o p (upperScreen K) r true
  let φ := upperAngle K
  let c (x : Torus L) := Real.cos (localExchangeAngle L o φ x)
  let stay (x y : Torus L) := ENNReal.ofReal ((c x * c y) ^ 2) * w x y
  let P (z : Point × Point) := exchangeFillingRetainedPairWeight w (fun _ _ ↦ 0) z.1 z.2
  let A (x : ι → InputPoint) := exchangeFillingRetainedPairWeight stay (fun _ _ ↦ 0)
    (.inl (x a)) (.inl (x b))
  let V := exchangeFillingNativeRoutingValue θ U
  have hθ : ∀ a, Measurable (θ a) := measurable_canonicalUpperIdealScreenAngles o p hK hM hr hrL hrM
  have hPhysical : ∀ x a y, x a = Sum.inl y → θ a x = 0 :=
    exchangeFillingNativeScreenAngle_eq_zero_of_physical o p (upperScreen K) r true
  have hφ : Measurable φ := measurable_canonicalUpperRotationAngle K
  have hSupp : Function.support φ ⊆ localHalfOpenCube 0 (5 * K) := support_canonicalUpperRotationAngle hK
  have hV : Measurable V := measurable_exchangeFillingNativeRoutingValue θ hθ hU
  have hP : Measurable P := measurable_exchangeFillingRetainedPairWeight w _ hw measurable_const
  have hc : Measurable c := Real.continuous_cos.measurable.comp
    (hφ.comp (measurePreserving_localExchangeLift L o).measurable)
  have hStay : Measurable (Function.uncurry stay) :=
    (ENNReal.measurable_ofReal.comp (((hc.comp measurable_fst).mul
      (hc.comp measurable_snd)).pow_const 2)).mul hw
  have hInjA : Measurable (fun x : ι → InputPoint ↦ (Sum.inl (x a) : Point)) :=
    measurable_inl.comp (measurable_pi_apply a)
  have hInjB : Measurable (fun x : ι → InputPoint ↦ (Sum.inl (x b) : Point)) :=
    measurable_inl.comp (measurable_pi_apply b)
  have hA : Measurable A := (measurable_exchangeFillingRetainedPairWeight stay _ hStay measurable_const).comp
    (hInjA.prodMk hInjB)
  have hJ := exchangeFillingNativeJointRotation_ae o p hL hM θ hθ hPhysical φ hφ hSupp order u U hu
  change (∫⁻ z, ENNReal.ofReal (‖exchangeFillingNativeJointRotation o p hL hM θ hθ hPhysical φ hφ hSupp order u z‖ ^ 2) *
    P (z a, z b) ∂outputVolume) = ∫⁻ x, ENNReal.ofReal (‖u x‖ ^ 2) * A x ∂inputVolume
  rw [lintegral_congr_ae (hJ.mono fun z hz ↦ by rw [hz]), lintegral_congr_ae (hu.mono fun x hx ↦ by rw [hx]),
    lintegral_exchangeFillingNativeRotation_pair_of_nodup o p hL hM φ hφ hSupp order hOrder hab ha hb V hV P hP,
    ← lintegral_exchangeFillingNativeRouting_forgetObservable θ hθ hPhysical U hU A hA]
  apply lintegral_congr
  intro z
  by_cases hLive : ∃ x y : Torus L, z a = .inl (.inl x) ∧ z b = .inl (.inl y)
  · obtain ⟨x, y, hx, hy⟩ := hLive
    have hA' : A (fun i ↦ exchangeFillingForgetRoute (z i)) = stay x y := by
      dsimp only [A]
      rw [hx, hy]
      rfl
    have hP' : P (z a, z b) = w x y := by unfold P; rw [hx, hy]; rfl
    rw [hA', hP']
    by_cases hzero : w x y = 0
    · simp [hzero, stay]
    have hRot : exchangeFillingPointwiseChartRotation o p (5 * K) φ [a, b] V z =
        ((c x * c y : ℝ) : ℂ) * V z := by
      have h := exchangeFillingNativeUpper_physicalPair_expand o p hK hr hL hM hRange hdr U hab z x y
        hx hy (hNear x y hzero)
      change _ = ((exchangeFillingChartCos (D := M) o p φ (z a) *
        exchangeFillingChartCos (D := M) o p φ (z b) : ℝ) : ℂ) * V z at h
      rw [hx, hy] at h
      exact h
    rw [hRot, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      ENNReal.ofReal_mul (sq_nonneg _)]
    unfold stay
    ac_rfl
  · rcases hA' : z a with (x | x) | x <;> rcases hB' : z b with (y | y) | y <;>
      try exact (hLive ⟨x, y, hA', hB'⟩).elim
    all_goals simp [P, A, hA', hB', exchangeFillingForgetRoute, exchangeFillingRetainedPairWeight]

end
end BoseEinstein
