import BoseEinstein.ExchangeFillingNativePairConditions

/-! Interaction bounds for the actual native lower exchange. -/

namespace BoseEinstein

open Filter Set MeasureTheory
open scoped ENNReal
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {L M : SideLength} (o : Torus L) (p : Torus M)

local notation "Point" => ExchangeFillingChartPoint L M M
local notation "InputPoint" => Torus L ⊕ Torus M
local notation "inputVolume" => Measure.pi fun _ : ι ↦ localExchangeSumVolume L M
local notation "outputVolume" => Measure.pi fun _ : ι ↦ exchangeFillingWithSpectatorMeasure
  (localExchangeSumVolume L M) (volume : Measure (Torus M))

private theorem measurable_canonicalLowerScreenAngles {H K r : ℝ} (hK : 0 < K)
    (hM : H ≤ M.val) (hr : 0 < r) (hrL : 6 * r < L.val) (hrM : 6 * r < M.val) (screenAux : Bool) :
    ∀ a, Measurable (exchangeFillingNativeScreenAngle (ι := ι) o p
      (canonicalExchangeLowerScreen H K) r screenAux a) :=
  (exchangeFillingNativeScreenAngle_smooth o p (by positivity : 0 < K / 4) hM hr hrL hrM
    (contDiff_canonicalExchangeLowerScreen H K)
    (fun _ hx ↦ (support_canonicalExchangeLowerScreen_subset hK hx).1) screenAux).measurable o p

private theorem measurable_canonicalLowerRotationAngle (H K : ℝ) :
    Measurable (canonicalExchangeRotationAngle H K (3 * K)) :=
  (contDiff_canonicalExchangeRotationAngle H K (3 * K)).continuous.measurable

private theorem support_canonicalLowerRotationAngle {H K : ℝ} (hK : 0 < K) :
    Function.support (canonicalExchangeRotationAngle H K (3 * K)) ⊆ localHalfOpenCube 0 H :=
  fun _ hx ↦ localExchangeInset_subset hK
    (support_canonicalExchangeRotationAngle_subset (by linarith : K < 3 * K) hx)

/-- The native labelled Hilbert-space map used in the canonical lower exchange. -/
def exchangeFillingCanonicalLowerJoint {H K r : ℝ} (hK : 0 < K) (hL : H ≤ L.val) (hM : H ≤ M.val)
    (hr : 0 < r) (hrL : 6 * r < L.val) (hrM : 6 * r < M.val) (screenAux : Bool) (order : List ι) :
    Lp ℂ 2 inputVolume →ₗᵢ[ℂ] Lp ℂ 2 outputVolume :=
  exchangeFillingNativeJointRotation o p hL hM
    (exchangeFillingNativeScreenAngle o p (canonicalExchangeLowerScreen H K) r screenAux)
    (measurable_canonicalLowerScreenAngles o p hK hM hr hrL hrM screenAux)
    (exchangeFillingNativeScreenAngle_eq_zero_of_physical o p (canonicalExchangeLowerScreen H K) r screenAux)
    (canonicalExchangeRotationAngle H K (3 * K)) (measurable_canonicalLowerRotationAngle H K)
    (support_canonicalLowerRotationAngle hK) order

/-- Pair interactions of the actual native lower output agree with the
measurable representative formula. -/
theorem exchangeFillingCanonicalLowerJoint_ae {H K r : ℝ} (hK : 0 < K) (hL : H ≤ L.val) (hM : H ≤ M.val)
    (hr : 0 < r) (hrL : 6 * r < L.val) (hrM : 6 * r < M.val) (screenAux : Bool) (order : List ι)
    (u : Lp ℂ 2 inputVolume) (U : (ι → InputPoint) → ℂ) (hU : u =ᵐ[inputVolume] U) :
    exchangeFillingCanonicalLowerJoint o p hK hL hM hr hrL hrM screenAux order u =ᵐ[outputVolume]
      exchangeFillingPointwiseChartRotation o p H (canonicalExchangeRotationAngle H K (3 * K)) order
        (exchangeFillingNativeRoutingValue (exchangeFillingNativeScreenAngle o p
          (canonicalExchangeLowerScreen H K) r screenAux) U) :=
  exchangeFillingNativeJointRotation_ae o p hL hM _
    (measurable_canonicalLowerScreenAngles o p hK hM hr hrL hrM screenAux) _
    _ (measurable_canonicalLowerRotationAngle H K) (support_canonicalLowerRotationAngle hK) order u U hU

set_option maxHeartbeats 1600000 in
/-- The actual lower-chart native Hilbert-space output decreases each
retained bounded pair interaction. -/
theorem lintegral_exchangeFillingCanonicalLowerJoint_boundedPair_le {H K r : ℝ}
    (hK : 0 < K) (hL : H ≤ L.val) (hM : H ≤ M.val) (hr : 0 < r)
    (hrL : 6 * r < L.val) (hrM : 6 * r < M.val) (v : BoundedRepulsion)
    (hd : v.range ≤ K / 2) (hdr : v.range ≤ 2 * r)
    (screenAux : Bool) (order : List ι) (hOrder : order.Nodup) {a b : ι}
    (hab : a ≠ b) (ha : a ∈ order) (hb : b ∈ order)
    (u : Lp ℂ 2 inputVolume) (U : (ι → InputPoint) → ℂ) (hU : Measurable U)
    (hu : u =ᵐ[inputVolume] U) (n : ℕ)
    (hNum : ∀ x, localExchangePhysicalCount (exchangeFillingInputPhysicalTag ∘ x) ≠ n → U x = 0) :
    let V := exchangeFillingCanonicalLowerJoint o p hK hL hM hr hrL hrM screenAux order u
    (∫⁻ z, ENNReal.ofReal (‖V z‖ ^ 2) * ENNReal.ofReal (exchangeFillingNativePairPotential v (z a) (z b))
      ∂outputVolume) ≤ ∫⁻ x, ENNReal.ofReal (‖u x‖ ^ 2) *
        ENNReal.ofReal (exchangeFillingNativePairPotential v (.inl (x a)) (.inl (x b))) ∂inputVolume := by
  let w (S : SideLength) (x y : Torus S) := ENNReal.ofReal (v.periodize S (x - y))
  have hw (S : SideLength) : Measurable (Function.uncurry (w S)) :=
    ENNReal.measurable_ofReal.comp ((v.measurable_periodize S).comp (measurable_fst.sub measurable_snd))
  have hComm (S : SideLength) (x y : Torus S) : w S x y = w S y x := by
    unfold w
    rw [← neg_sub, v.periodize_neg]
  have hNear (S : SideLength) (x y : Torus S) (h : w S x y ≠ 0) : torusDistance S x y ≤ v.range := by
    by_contra! hFar
    exact h (by simp [w, boundedRepulsion_periodize_eq_zero_of_range_lt S v x y hFar])
  have hRange : v.range < K := by linarith
  have hPair (x y : Point) : ENNReal.ofReal (exchangeFillingNativePairPotential v x y) =
      exchangeFillingRetainedPairWeight (w L) (w M) x y := by
    rcases x with (x | x) | x <;> rcases y with (y | y) | y <;>
      simp [w, exchangeFillingNativePairPotential, exchangeFillingRetainedPairWeight]
  dsimp only
  simp_rw [hPair]
  rw [lintegral_congr_ae ((exchangeFillingCanonicalLowerJoint_ae o p hK hL hM hr hrL hrM screenAux
    order u U hu).mono fun z hz ↦ by rw [hz]), lintegral_congr_ae (hu.mono fun x hx ↦ by rw [hx])]
  refine lintegral_exchangeFillingNativeLower_pair_le o p hK hr hL hM hd hdr (w L) (w M) (hw L) (hw M)
    (hComm L) (hComm M) (hNear L) (hNear M) ?_ ?_ screenAux U hU n hNum
    (measurable_canonicalLowerScreenAngles o p hK hM hr hrL hrM screenAux) order hOrder hab ha hb
  · intro x y hx hy
    exact congrArg ENNReal.ofReal (localExchangeTransport_periodize_eq L M o p v hL hM hRange hx
      (localExchangeInset_subset hK hy))
  · intro x y hx hy
    exact congrArg ENNReal.ofReal (localExchangeTransport_periodize_eq M L p o v hM hL hRange hx
      (localExchangeInset_subset hK hy))

/-- The same-species hard-core violation indicator on the two live arms. -/
def exchangeFillingNativeHardCorePair (d : ℝ) : Point → Point → ℝ≥0∞ :=
  exchangeFillingRetainedPairWeight
    (fun x y ↦ if torusDistance L x y ≤ d then 1 else 0)
    (fun x y ↦ if torusDistance M x y ≤ d then 1 else 0)

private theorem measurable_exchangeFillingNativeHardCorePair (d : ℝ) :
    Measurable (Function.uncurry (exchangeFillingNativeHardCorePair (L := L) (M := M) d)) := by
  have h (S : SideLength) : Measurable (fun z : Torus S × Torus S ↦
      if torusDistance S z.1 z.2 ≤ d then (1 : ℝ≥0∞) else 0) :=
    Measurable.ite (measurableSet_le (continuous_torusDistance S).measurable measurable_const)
      measurable_const measurable_const
  exact measurable_exchangeFillingRetainedPairWeight _ _ (h L) (h M)

set_option maxHeartbeats 1800000 in
/-- The actual lower exchange preserves hard-core support in both live
species for all labelled pairs, on the native product volume. -/
theorem exchangeFillingCanonicalLowerJoint_hardCore_ae {H K d r : ℝ}
    (hK : 0 < K) (hL : H ≤ L.val) (hM : H ≤ M.val) (hr : 0 < r)
    (hrL : 6 * r < L.val) (hrM : 6 * r < M.val)
    (hd : d ≤ K / 2) (hdr : d ≤ 2 * r)
    (screenAux : Bool) (order : List ι) (hOrder : order.Nodup) (hMembers : ∀ a, a ∈ order)
    (u : Lp ℂ 2 inputVolume) (U : (ι → InputPoint) → ℂ) (hU : Measurable U)
    (hu : u =ᵐ[inputVolume] U) (n : ℕ)
    (hNum : ∀ x, localExchangePhysicalCount (exchangeFillingInputPhysicalTag ∘ x) ≠ n → U x = 0)
    (hCore : ∀ᵐ x ∂inputVolume, ∀ a b, a ≠ b →
      exchangeFillingNativeHardCorePair d (.inl (x a)) (.inl (x b)) ≠ 0 → u x = 0) :
    ∀ᵐ z ∂outputVolume, ∀ a b, a ≠ b → exchangeFillingNativeHardCorePair d (z a) (z b) ≠ 0 →
      exchangeFillingCanonicalLowerJoint o p hK hL hM hr hrL hrM screenAux order u z = 0 := by
  let V := exchangeFillingCanonicalLowerJoint o p hK hL hM hr hrL hrM screenAux order u
  have hV := exchangeFillingCanonicalLowerJoint_ae o p hK hL hM hr hrL hrM screenAux order u U hu
  have hdK : d < K := by linarith
  let w (S : SideLength) (x y : Torus S) := if torusDistance S x y ≤ d then (1 : ℝ≥0∞) else 0
  have hw (S : SideLength) : Measurable (Function.uncurry (w S)) :=
    Measurable.ite (measurableSet_le (continuous_torusDistance S).measurable measurable_const)
      measurable_const measurable_const
  have hComm (S : SideLength) (x y : Torus S) : w S x y = w S y x := by
    unfold w
    rw [torusDistance_comm]
  have hNear (S : SideLength) (x y : Torus S) (h : w S x y ≠ 0) : torusDistance S x y ≤ d := by
    by_contra hFar
    exact h (by simp [w, hFar])
  have hTransferL (x y : Torus L) (hx : localExchangeLift L o x ∈ localExchangeInset H K)
      (hy : localExchangeLift L o y ∈ localExchangeInset H K) :
      w M (localExchangeTransport L M o p x) (localExchangeTransport L M o p y) = w L x y := by
    unfold w
    rw [if_congr (localExchangeTransport_torusDistance_le_iff L M o p hL hM hdK hx
      (localExchangeInset_subset hK hy)) rfl rfl]
  have hTransferM (x y : Torus M) (hx : localExchangeLift M p x ∈ localExchangeInset H K)
      (hy : localExchangeLift M p y ∈ localExchangeInset H K) :
      w L (localExchangeTransport M L p o x) (localExchangeTransport M L p o y) = w M x y := by
    unfold w
    rw [if_congr (localExchangeTransport_torusDistance_le_iff M L p o hM hL hdK hx
      (localExchangeInset_subset hK hy)) rfl rfl]
  refine ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun b ↦ ?_
  by_cases hab : a = b
  · exact ae_of_all _ fun _ h ↦ (h hab).elim
  have hLe : (∫⁻ z, ENNReal.ofReal (‖V z‖ ^ 2) * exchangeFillingNativeHardCorePair d (z a) (z b) ∂outputVolume) ≤
      ∫⁻ x, ENNReal.ofReal (‖u x‖ ^ 2) * exchangeFillingNativeHardCorePair d (.inl (x a)) (.inl (x b)) ∂inputVolume := by
    rw [lintegral_congr_ae (hV.mono fun z hz ↦ by change V z = _ at hz; rw [hz]),
      lintegral_congr_ae (hu.mono fun x hx ↦ by rw [hx])]
    exact lintegral_exchangeFillingNativeLower_pair_le o p hK hr hL hM hd hdr (w L) (w M) (hw L) (hw M)
      (hComm L) (hComm M) (hNear L) (hNear M) hTransferL hTransferM screenAux U hU n hNum
      (measurable_canonicalLowerScreenAngles o p hK hM hr hrL hrM screenAux) order hOrder hab (hMembers a) (hMembers b)
  have hInput : (∫⁻ x, ENNReal.ofReal (‖u x‖ ^ 2) *
      exchangeFillingNativeHardCorePair d (.inl (x a)) (.inl (x b)) ∂inputVolume) = 0 := by
    rw [← lintegral_zero]
    apply lintegral_congr_ae
    filter_upwards [hCore] with x hx
    by_cases hBad : exchangeFillingNativeHardCorePair d (.inl (x a)) (.inl (x b)) = 0
    · rw [hBad, mul_zero]
    · simp [hx a b hab hBad]
  have hOut := le_antisymm (hInput ▸ hLe) bot_le
  have hEval : Measurable (fun z : ι → Point ↦ (z a, z b)) :=
    (measurable_pi_apply a).prodMk (measurable_pi_apply b)
  have hMeas : AEMeasurable (fun z ↦ ENNReal.ofReal (‖V z‖ ^ 2) *
      exchangeFillingNativeHardCorePair d (z a) (z b)) outputVolume :=
    (ENNReal.continuous_ofReal.measurable.comp_aemeasurable ((Lp.aestronglyMeasurable V).aemeasurable.norm.pow_const 2)).mul
      (((measurable_exchangeFillingNativeHardCorePair d).comp hEval).aemeasurable)
  filter_upwards [(lintegral_eq_zero_iff' hMeas).mp hOut] with z hz _ hBad
  have hZero := (mul_eq_zero.mp hz).resolve_right hBad
  have hN : ‖V z‖ ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.mp hZero
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (V z)])

end
end BoseEinstein
