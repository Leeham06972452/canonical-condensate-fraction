import BoseEinstein.ExchangeFillingNativePairBalance
import BoseEinstein.ExchangeFillingNativeRoutingCounts

/-! Screening and fixed particle number supply the native pair hypotheses. -/

namespace BoseEinstein

open Set MeasureTheory
open scoped ENNReal
noncomputable section

open private exchangeFillingChartSwap exchangeFillingChartCos exchangeFillingChartSin
  from BoseEinstein.ExchangeFillingLabelledSmoothWave
open private swapAt from BoseEinstein.ExchangeFillingCoordinateRotationWave
open private measurable_exchangeFillingNativeRoutingValue from BoseEinstein.ExchangeFillingNativeRoutingWave
open private measurable_screeningAmplitude from BoseEinstein.ExchangeFillingScreeningIsometryWave

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {L M : SideLength} (o : Torus L) (p : Torus M)

local notation "Point" => ExchangeFillingChartPoint L M M
local notation "InputPoint" => Torus L ⊕ Torus M
local notation "inputVolume" => Measure.pi fun _ : ι ↦ localExchangeSumVolume L M
local notation "outputVolume" => Measure.pi fun _ : ι ↦ exchangeFillingWithSpectatorMeasure
  (localExchangeSumVolume L M) (volume : Measure (Torus M))

/-- A pair cost on the two retained species. -/
def exchangeFillingRetainedPairWeight (wL : Torus L → Torus L → ℝ≥0∞)
    (wM : Torus M → Torus M → ℝ≥0∞) : Point → Point → ℝ≥0∞
  | .inl (.inl x), .inl (.inl y) => wL x y
  | .inl (.inr x), .inl (.inr y) => wM x y
  | _, _ => 0

private theorem chartSin_nonzero_physical {H K : ℝ} (hK : 0 < K) {x : Torus L}
    (hx : exchangeFillingChartSin (D := M) o p (canonicalExchangeRotationAngle H K (3 * K))
      (.inl (.inl x)) ≠ 0) : localExchangeLift L o x ∈ localExchangeInset H K := by
  apply support_canonicalExchangeRotationAngle_subset (by linarith : K < 3 * K)
  intro he
  apply hx
  change Real.sin (canonicalExchangeRotationAngle H K (3 * K) (localExchangeLift L o x)) = 0
  rw [he, Real.sin_zero]

private theorem chartSin_nonzero_auxiliary {H K : ℝ} (hK : 0 < K) {x : Torus M}
    (hx : exchangeFillingChartSin (D := M) o p (canonicalExchangeRotationAngle H K (3 * K))
      (.inl (.inr x)) ≠ 0) : localExchangeLift M p x ∈ localExchangeInset H K := by
  apply support_canonicalExchangeRotationAngle_subset (by linarith : K < 3 * K)
  intro he
  apply hx
  change -Real.sin (canonicalExchangeRotationAngle H K (3 * K) (localExchangeLift M p x)) = 0
  rw [he, Real.sin_zero, neg_zero]

theorem exchangeFillingRetainedPairWeight_comm
    (wL : Torus L → Torus L → ℝ≥0∞) (wM : Torus M → Torus M → ℝ≥0∞)
    (hcL : ∀ x y, wL x y = wL y x) (hcM : ∀ x y, wM x y = wM y x) (x y : Point) :
    exchangeFillingRetainedPairWeight wL wM x y = exchangeFillingRetainedPairWeight wL wM y x := by
  rcases x with (x | x) | x <;> rcases y with (y | y) | y <;>
    simp [exchangeFillingRetainedPairWeight, hcL, hcM]

theorem measurable_exchangeFillingRetainedPairWeight
    (wL : Torus L → Torus L → ℝ≥0∞) (wM : Torus M → Torus M → ℝ≥0∞)
    (hwL : Measurable (Function.uncurry wL)) (hwM : Measurable (Function.uncurry wM)) :
    Measurable (Function.uncurry (exchangeFillingRetainedPairWeight wL wM)) := by
  let isL : Point → Bool := Sum.elim (Sum.elim (fun _ ↦ true) (fun _ ↦ false)) (fun _ ↦ false)
  let isM : Point → Bool := Sum.elim (Sum.elim (fun _ ↦ false) (fun _ ↦ true)) (fun _ ↦ false)
  let zL : Point → Torus L := Sum.elim (Sum.elim id (fun _ ↦ 0)) (fun _ ↦ 0)
  let zM : Point → Torus M := Sum.elim (Sum.elim (fun _ ↦ 0) id) (fun _ ↦ 0)
  have hL : Measurable isL := (measurable_const.sumElim measurable_const).sumElim measurable_const
  have hM : Measurable isM := (measurable_const.sumElim measurable_const).sumElim measurable_const
  have hzL : Measurable zL := (measurable_id.sumElim measurable_const).sumElim measurable_const
  have hzM : Measurable zM := (measurable_const.sumElim measurable_id).sumElim measurable_const
  have hPred {b : Point → Bool} (hb : Measurable b) :
      MeasurableSet {z : Point × Point | b z.1 = true ∧ b z.2 = true} :=
    (measurable_fst (hb (measurableSet_singleton true))).inter
      (measurable_snd (hb (measurableSet_singleton true)))
  let f (z : Point × Point) :=
    if isL z.1 = true ∧ isL z.2 = true then wL (zL z.1) (zL z.2)
    else if isM z.1 = true ∧ isM z.2 = true then wM (zM z.1) (zM z.2) else 0
  have hf : Measurable f := Measurable.ite (hPred hL)
    (hwL.comp ((hzL.comp measurable_fst).prodMk (hzL.comp measurable_snd)))
    (Measurable.ite (hPred hM)
      (hwM.comp ((hzM.comp measurable_fst).prodMk (hzM.comp measurable_snd))) measurable_const)
  suffices hEq : f = Function.uncurry (exchangeFillingRetainedPairWeight wL wM) from hEq ▸ hf
  ext ⟨x, y⟩ : 1
  rcases x with (x | x) | x <;> rcases y with (y | y) | y <;>
    simp [f, isL, isM, zL, zM, Function.uncurry, exchangeFillingRetainedPairWeight]

private theorem chartSwap_physical {H K : ℝ} (hK : 0 < K) {x : Torus L}
    (hx : localExchangeLift L o x ∈ localExchangeInset H K) :
    exchangeFillingChartSwap (D := M) o p H (.inl (.inl x)) =
      .inl (.inr (localExchangeTransport L M o p x)) := by
  change Sum.inl (localExchangeSwap L M o p H (.inl x)) = _
  rw [localExchangeSwap_inl_of_mem L M o p (localExchangeInset_subset hK hx)]

private theorem chartSwap_auxiliary {H K : ℝ} (hK : 0 < K) {x : Torus M}
    (hx : localExchangeLift M p x ∈ localExchangeInset H K) :
    exchangeFillingChartSwap (D := M) o p H (.inl (.inr x)) =
      .inl (.inl (localExchangeTransport M L p o x)) := by
  change Sum.inl (localExchangeSwap L M o p H (.inr x)) = _
  rw [localExchangeSwap_inr_of_mem L M o p (localExchangeInset_subset hK hx)]

private theorem physicalCount_lt_of_two_to_physical {a b : ι}
    (s t : ι → Bool) (hsa : s a = true) (hsb : s b = true)
    (hta : t a = false) (htb : t b = false) (hEq : ∀ i, i ≠ a → i ≠ b → s i = t i) :
    localExchangePhysicalCount s < localExchangePhysicalCount t := by
  unfold localExchangePhysicalCount
  apply Finset.sum_lt_sum
  · intro i _
    by_cases ha : i = a
    · subst i
      simp [hsa, hta]
    by_cases hb : i = b
    · subst i
      simp [hsb, htb]
    rw [hEq i ha hb]
  · exact ⟨a, Finset.mem_univ a, by simp [hsa, hta]⟩

set_option maxHeartbeats 600000 in
private theorem exchangeFillingNativeLower_bothMove_pure {H K : ℝ} (hK : 0 < K)
    (wL : Torus L → Torus L → ℝ≥0∞) (wM : Torus M → Torus M → ℝ≥0∞)
    (V : (ι → Point) → ℂ) (n : ℕ)
    (hNum : ∀ z, localExchangePhysicalCount (exchangeFillingPhysicalTag ∘ z) ≠ n → V z = 0)
    {a b : ι} (hab : a ≠ b) (z : ι → Point)
    (hw : exchangeFillingRetainedPairWeight wL wM (z a) (z b) ≠ 0)
    (hS : exchangeFillingChartSin o p (canonicalExchangeRotationAngle H K (3 * K)) (z a) *
      exchangeFillingChartSin o p (canonicalExchangeRotationAngle H K (3 * K)) (z b) ≠ 0) :
    V z = 0 ∨ V (swapAt (exchangeFillingChartSwap o p H) b (swapAt (exchangeFillingChartSwap o p H) a z)) = 0 := by
  let S := exchangeFillingChartSwap (D := M) o p H
  let t := swapAt S b (swapAt S a z)
  have ha : t a = S (z a) := by simp [t, swapAt, hab]
  have hb : t b = S (z b) := by simp [t, swapAt, hab.symm]
  let s₀ := exchangeFillingPhysicalTag ∘ z
  let s₁ := exchangeFillingPhysicalTag ∘ t
  have hEq i (hia : i ≠ a) (hib : i ≠ b) : s₀ i = s₁ i := by
    simp [s₀, s₁, t, swapAt, hia, hib]
  have hNe : localExchangePhysicalCount s₀ ≠ localExchangePhysicalCount s₁ := by
    rcases hA : z a with (x | x) | x <;> rcases hB : z b with (y | y) | y <;>
      try exact (hw (by rw [hA, hB]; rfl)).elim
    · rw [hA, hB] at hS
      have hx := chartSin_nonzero_physical o p hK (left_ne_zero_of_mul hS)
      have hy := chartSin_nonzero_physical o p hK (right_ne_zero_of_mul hS)
      apply ne_of_gt (physicalCount_lt_of_two_to_physical (a := a) (b := b) s₁ s₀ ?_ ?_ ?_ ?_
        (fun i hi hj ↦ (hEq i hi hj).symm))
      · change exchangeFillingPhysicalTag (t a) = true
        rw [ha, hA]
        unfold S
        rw [chartSwap_physical o p hK hx]
        rfl
      · change exchangeFillingPhysicalTag (t b) = true
        rw [hb, hB]
        unfold S
        rw [chartSwap_physical o p hK hy]
        rfl
      · change exchangeFillingPhysicalTag (z a) = false
        rw [hA]
        rfl
      · change exchangeFillingPhysicalTag (z b) = false
        rw [hB]
        rfl
    · rw [hA, hB] at hS
      have hx := chartSin_nonzero_auxiliary o p hK (left_ne_zero_of_mul hS)
      have hy := chartSin_nonzero_auxiliary o p hK (right_ne_zero_of_mul hS)
      apply ne_of_lt (physicalCount_lt_of_two_to_physical (a := a) (b := b) s₀ s₁ ?_ ?_ ?_ ?_ hEq)
      · change exchangeFillingPhysicalTag (z a) = true
        rw [hA]
        rfl
      · change exchangeFillingPhysicalTag (z b) = true
        rw [hB]
        rfl
      · change exchangeFillingPhysicalTag (t a) = false
        rw [ha, hA]
        unfold S
        rw [chartSwap_auxiliary o p hK hx]
        rfl
      · change exchangeFillingPhysicalTag (t b) = false
        rw [hb, hB]
        unfold S
        rw [chartSwap_auxiliary o p hK hy]
        rfl
  by_cases hz : localExchangePhysicalCount s₀ = n
  · exact Or.inr (hNum t (fun ht ↦ hNe (hz.trans ht.symm)))
  · exact Or.inl (hNum z hz)

private theorem exchangeFillingNativeLower_bothMove_weight {H K : ℝ} (hK : 0 < K)
    (wL : Torus L → Torus L → ℝ≥0∞) (wM : Torus M → Torus M → ℝ≥0∞)
    (hTransferL : ∀ x y : Torus L, localExchangeLift L o x ∈ localExchangeInset H K →
      localExchangeLift L o y ∈ localExchangeInset H K →
      wM (localExchangeTransport L M o p x) (localExchangeTransport L M o p y) = wL x y)
    (hTransferM : ∀ x y : Torus M, localExchangeLift M p x ∈ localExchangeInset H K →
      localExchangeLift M p y ∈ localExchangeInset H K →
      wL (localExchangeTransport M L p o x) (localExchangeTransport M L p o y) = wM x y)
    (x y : Point)
    (hS : exchangeFillingChartSin o p (canonicalExchangeRotationAngle H K (3 * K)) x *
      exchangeFillingChartSin o p (canonicalExchangeRotationAngle H K (3 * K)) y ≠ 0) :
    exchangeFillingRetainedPairWeight wL wM (exchangeFillingChartSwap o p H x) (exchangeFillingChartSwap o p H y) =
      exchangeFillingRetainedPairWeight wL wM x y := by
  have hx := left_ne_zero_of_mul hS
  have hy := right_ne_zero_of_mul hS
  rcases x with (x | x) | x <;> rcases y with (y | y) | y
  · have h₁ := chartSin_nonzero_physical o p hK hx
    have h₂ := chartSin_nonzero_physical o p hK hy
    rw [chartSwap_physical o p hK h₁, chartSwap_physical o p hK h₂]
    exact hTransferL x y h₁ h₂
  · rw [chartSwap_physical o p hK (chartSin_nonzero_physical o p hK hx),
      chartSwap_auxiliary o p hK (chartSin_nonzero_auxiliary o p hK hy)]
    rfl
  · exact (hy rfl).elim
  · rw [chartSwap_auxiliary o p hK (chartSin_nonzero_auxiliary o p hK hx),
      chartSwap_physical o p hK (chartSin_nonzero_physical o p hK hy)]
    rfl
  · have h₁ := chartSin_nonzero_auxiliary o p hK hx
    have h₂ := chartSin_nonzero_auxiliary o p hK hy
    rw [chartSwap_auxiliary o p hK h₁, chartSwap_auxiliary o p hK h₂]
    exact hTransferM x y h₁ h₂
  · exact (hy rfl).elim
  all_goals exact (hx rfl).elim

set_option maxHeartbeats 1400000 in
private theorem exchangeFillingNativeLower_crossed_pair_zero {H K d r : ℝ}
    (hK : 0 < K) (hr : 0 < r) (hL : H ≤ L.val) (hM : H ≤ M.val)
    (hd : d ≤ K / 2) (hdr : d ≤ 2 * r)
    (wL : Torus L → Torus L → ℝ≥0∞) (wM : Torus M → Torus M → ℝ≥0∞)
    (hCloseL : ∀ x y, wL x y ≠ 0 → torusDistance L x y ≤ d)
    (hCloseM : ∀ x y, wM x y ≠ 0 → torusDistance M x y ≤ d)
    (screenAux : Bool) (U : (ι → InputPoint) → ℂ) {a b : ι} (hab : a ≠ b)
    (z : ι → Point) (hw : exchangeFillingRetainedPairWeight wL wM (z a) (z b) ≠ 0)
    (hCoeff : exchangeFillingChartSin o p (canonicalExchangeRotationAngle H K (3 * K)) (z a) *
      exchangeFillingChartCos o p (canonicalExchangeRotationAngle H K (3 * K)) (z b) ≠ 0) :
    exchangeFillingNativeRoutingValue (exchangeFillingNativeScreenAngle o p
      (canonicalExchangeLowerScreen H K) r screenAux) U
      (swapAt (exchangeFillingChartSwap o p H) a z) = 0 := by
  let φ := canonicalExchangeRotationAngle H K (3 * K)
  let S := exchangeFillingChartSwap (D := M) o p H
  let t := swapAt S a z
  have ha : t a = S (z a) := by simp [t, swapAt]
  have hb : t b = z b := by simp [t, swapAt, hab.symm]
  rcases hA : z a with (x | x) | x <;> rcases hB : z b with (y | y) | y <;>
    try exact (hw (by rw [hA, hB]; rfl)).elim
  · rw [hA, hB] at hCoeff
    have hx := chartSin_nonzero_physical o p hK (left_ne_zero_of_mul hCoeff)
    have hxCell : x ∈ localExchangeCell L o H := localExchangeInset_subset hK hx
    let x' := localExchangeTransport L M o p x
    have hxa : t a = .inl (.inr x') := by
      rw [ha, hA]
      change Sum.inl (localExchangeSwap L M o p H (.inl x)) = _
      rw [localExchangeSwap_inl_of_mem L M o p hxCell]
    have hx' : x' ∈ localExchangeCell M p H := localExchangeTransport_mem L M o p hM hxCell
    have hInverse : localExchangeTransport M L p o x' = x :=
      localExchangeTransport_inverse L M o p hM hxCell
    have hNear : torusDistance L y x ≤ d := by
      rw [torusDistance_comm]
      exact hCloseL x y (by simpa only [hA, hB, exchangeFillingRetainedPairWeight] using hw)
    have hC : localExchangeCoefficient (localExchangeAngle L o φ y) false false *
        localExchangeCoefficient (localExchangeAngle L o φ x) false true ≠ 0 := by
      change Real.cos (localExchangeAngle L o φ y) * Real.sin (localExchangeAngle L o φ x) ≠ 0
      rw [mul_comm]
      exact hCoeff
    have hComplete := exchangeFillingNativeCrossTorus_lower_physical_eq_one L M o p hK hr hL hM
      hd hdr (x := y) hx' (by rwa [hInverse]) (by rwa [hInverse])
    apply exchangeFillingNativeRoutedScreen_zero_of_complete o p _ r screenAux U t a b hxa hab.symm
    rw [hb, hB]
    exact hComplete
  · rw [hA, hB] at hCoeff
    have hx := chartSin_nonzero_auxiliary o p hK (left_ne_zero_of_mul hCoeff)
    have hxCell : x ∈ localExchangeCell M p H := localExchangeInset_subset hK hx
    let x' := localExchangeTransport M L p o x
    have hxa : t a = .inl (.inl x') := by
      rw [ha, hA]
      change Sum.inl (localExchangeSwap L M o p H (.inr x)) = _
      rw [localExchangeSwap_inr_of_mem L M o p hxCell]
    have hx' : x' ∈ localExchangeCell L o H := localExchangeTransport_mem M L p o hL hxCell
    have hInverse : localExchangeTransport L M o p x' = x :=
      localExchangeTransport_inverse M L p o hL hxCell
    have hNear : torusDistance M x y ≤ d :=
      hCloseM x y (by simpa only [hA, hB, exchangeFillingRetainedPairWeight] using hw)
    have hC : localExchangeCoefficient (localExchangeAngle M p φ x) true false *
        localExchangeCoefficient (localExchangeAngle M p φ y) true true ≠ 0 := by
      exact hCoeff
    have hComplete := exchangeFillingNativeCrossTorus_lower_auxiliary_eq_one L M o p hK hr hL hM
      hd hdr hx' (y := y) (by rwa [hInverse]) (by rwa [hInverse])
    apply exchangeFillingNativeRoutedScreen_zero_of_complete o p _ r screenAux U t b a (hb.trans hB) hab
    rw [hxa]
    exact hComplete

set_option maxHeartbeats 1000000 in
/-- Erasing discarded endpoints in the actual screening operation only
decreases the native input pair expectation. -/
theorem lintegral_exchangeFillingNativeScreen_pair_le
    (θ : ι → (ι → InputPoint) → ℝ) (hθ : ∀ a, Measurable (θ a))
    (hPhysical : ∀ x a u, x a = Sum.inl u → θ a x = 0)
    (U : (ι → InputPoint) → ℂ) (hU : Measurable U) (a b : ι)
    (wL : Torus L → Torus L → ℝ≥0∞) (wM : Torus M → Torus M → ℝ≥0∞)
    (hwL : Measurable (Function.uncurry wL)) (hwM : Measurable (Function.uncurry wM)) :
    (∫⁻ z, ENNReal.ofReal (‖exchangeFillingNativeRoutingValue θ U z‖ ^ 2) *
      exchangeFillingRetainedPairWeight wL wM (z a) (z b) ∂outputVolume) ≤
    ∫⁻ x, ENNReal.ofReal (‖U x‖ ^ 2) *
      exchangeFillingRetainedPairWeight wL wM (.inl (x a)) (.inl (x b)) ∂inputVolume := by
  let v (x : ι → InputPoint) := exchangeFillingRetainedPairWeight wL wM (.inl (x a)) (.inl (x b))
  let W (x : ι → InputPoint) (d : ι → Bool) := if d a || d b then 0 else v x
  have hA : Measurable (fun x : ι → InputPoint ↦ (Sum.inl (x a) : Point)) :=
    measurable_inl.comp (measurable_pi_apply a)
  have hB : Measurable (fun x : ι → InputPoint ↦ (Sum.inl (x b) : Point)) :=
    measurable_inl.comp (measurable_pi_apply b)
  have hv : Measurable v := (measurable_exchangeFillingRetainedPairWeight wL wM hwL hwM).comp (hA.prodMk hB)
  have hDa : Measurable (fun xd : (ι → InputPoint) × (ι → Bool) ↦ xd.2 a) :=
    (measurable_pi_apply a).comp measurable_snd
  have hDb : Measurable (fun xd : (ι → InputPoint) × (ι → Bool) ↦ xd.2 b) :=
    (measurable_pi_apply b).comp measurable_snd
  have hD : MeasurableSet {xd : (ι → InputPoint) × (ι → Bool) | xd.2 a || xd.2 b} := by
    simp only [Bool.or_eq_true]
    exact (hDa (measurableSet_singleton true)).union (hDb (measurableSet_singleton true))
  have hW : Measurable (Function.uncurry W) := Measurable.ite hD measurable_const (hv.comp measurable_fst)
  have hRead (z : ι → Point) : exchangeFillingRetainedPairWeight wL wM (z a) (z b) =
      W (fun i ↦ exchangeFillingForgetRoute (z i)) (fun i ↦ exchangeFillingReadRoute (z i)) := by
    rcases hA : z a with (x | x) | x <;> rcases hB : z b with (y | y) | y <;>
      simp [hA, hB, W, v, exchangeFillingForgetRoute, exchangeFillingReadRoute, exchangeFillingRetainedPairWeight]
  simp_rw [hRead]
  rw [lintegral_exchangeFillingNativeRouting_observable θ hθ hPhysical U hU W hW]
  have hTerm (d : ι → Bool) : Measurable (fun x ↦
      ENNReal.ofReal (exchangeScreenAssignmentAmplitude (fun b ↦ θ b x) d ^ 2) *
        ENNReal.ofReal (‖U x‖ ^ 2) * W x d) := by
    apply (ENNReal.measurable_ofReal.comp ((measurable_screeningAmplitude θ hθ d).pow_const 2)).mul
      (ENNReal.measurable_ofReal.comp (hU.norm.pow_const 2)) |>.mul
    exact hW.comp (measurable_id.prodMk (measurable_const : Measurable (fun _ : ι → InputPoint ↦ d)))
  rw [← lintegral_finsetSum _ (fun d _ ↦ hTerm d)]
  apply lintegral_mono
  intro x
  change (∑ d : ι → Bool, ENNReal.ofReal (exchangeScreenAssignmentAmplitude (fun b ↦ θ b x) d ^ 2) *
    ENNReal.ofReal (‖U x‖ ^ 2) * W x d) ≤ ENNReal.ofReal (‖U x‖ ^ 2) * v x
  calc
    _ ≤ ∑ d : ι → Bool, ENNReal.ofReal (exchangeScreenAssignmentAmplitude (fun b ↦ θ b x) d ^ 2) *
        (ENNReal.ofReal (‖U x‖ ^ 2) * v x) := Finset.sum_le_sum fun d _ ↦ by
      rw [← mul_assoc]
      gcongr
      unfold W
      split <;> simp
    _ = _ := by rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _),
      sum_exchangeScreenAssignmentAmplitude_sq, ENNReal.ofReal_one, one_mul]

set_option maxHeartbeats 1500000 in
/-- The two-stage canonical lower exchange decreases every measurable
short-range same-species pair cost preserved under transport of both endpoints. -/
theorem lintegral_exchangeFillingNativeLower_pair_le {H K d r : ℝ}
    (hK : 0 < K) (hr : 0 < r) (hL : H ≤ L.val) (hM : H ≤ M.val)
    (hd : d ≤ K / 2) (hdr : d ≤ 2 * r)
    (wL : Torus L → Torus L → ℝ≥0∞) (wM : Torus M → Torus M → ℝ≥0∞)
    (hwL : Measurable (Function.uncurry wL)) (hwM : Measurable (Function.uncurry wM))
    (hcL : ∀ x y, wL x y = wL y x) (hcM : ∀ x y, wM x y = wM y x)
    (hCloseL : ∀ x y, wL x y ≠ 0 → torusDistance L x y ≤ d)
    (hCloseM : ∀ x y, wM x y ≠ 0 → torusDistance M x y ≤ d)
    (hTransferL : ∀ x y : Torus L, localExchangeLift L o x ∈ localExchangeInset H K →
      localExchangeLift L o y ∈ localExchangeInset H K →
      wM (localExchangeTransport L M o p x) (localExchangeTransport L M o p y) = wL x y)
    (hTransferM : ∀ x y : Torus M, localExchangeLift M p x ∈ localExchangeInset H K →
      localExchangeLift M p y ∈ localExchangeInset H K →
      wL (localExchangeTransport M L p o x) (localExchangeTransport M L p o y) = wM x y)
    (screenAux : Bool) (U : (ι → InputPoint) → ℂ) (hU : Measurable U) (n : ℕ)
    (hNum : ∀ x, localExchangePhysicalCount (exchangeFillingInputPhysicalTag ∘ x) ≠ n → U x = 0)
    (hθ : ∀ a, Measurable (exchangeFillingNativeScreenAngle (ι := ι) o p
      (canonicalExchangeLowerScreen H K) r screenAux a))
    (order : List ι) (hOrder : order.Nodup) {a b : ι} (hab : a ≠ b) (ha : a ∈ order) (hb : b ∈ order) :
    let θ := exchangeFillingNativeScreenAngle (ι := ι) o p (canonicalExchangeLowerScreen H K) r screenAux
    let φ := canonicalExchangeRotationAngle H K (3 * K)
    (∫⁻ z, ENNReal.ofReal (‖exchangeFillingPointwiseChartRotation o p H φ order
      (exchangeFillingNativeRoutingValue θ U) z‖ ^ 2) *
        exchangeFillingRetainedPairWeight wL wM (z a) (z b) ∂outputVolume) ≤
      ∫⁻ x, ENNReal.ofReal (‖U x‖ ^ 2) *
        exchangeFillingRetainedPairWeight wL wM (.inl (x a)) (.inl (x b)) ∂inputVolume := by
  dsimp only
  let θ := exchangeFillingNativeScreenAngle (ι := ι) o p (canonicalExchangeLowerScreen H K) r screenAux
  let φ := canonicalExchangeRotationAngle H K (3 * K)
  let V := exchangeFillingNativeRoutingValue θ U
  let w (z : Point × Point) := exchangeFillingRetainedPairWeight wL wM z.1 z.2
  have hw : Measurable w := measurable_exchangeFillingRetainedPairWeight wL wM hwL hwM
  have hV : Measurable V := measurable_exchangeFillingNativeRoutingValue θ hθ hU
  have hφ : Measurable φ := (contDiff_canonicalExchangeRotationAngle H K (3 * K)).continuous.measurable
  have hSupp : Function.support φ ⊆ localHalfOpenCube 0 H := fun _ hx ↦
    localExchangeInset_subset hK (support_canonicalExchangeRotationAngle_subset (by linarith : K < 3 * K) hx)
  have hPhys := exchangeFillingNativeScreenAngle_eq_zero_of_physical (ι := ι) o p
    (canonicalExchangeLowerScreen H K) r screenAux
  change (∫⁻ z, ENNReal.ofReal (‖exchangeFillingPointwiseChartRotation o p H φ order V z‖ ^ 2) *
    w (z a, z b) ∂outputVolume) ≤ _
  rw [lintegral_exchangeFillingNativeRotation_pair_of_nodup o p hL hM φ hφ hSupp order hOrder hab ha hb V hV w hw]
  refine (lintegral_exchangeFillingNativePairRotation_le o p hL hM φ hφ hSupp hab V hV w hw ?_ ?_ ?_ ?_).trans
    (lintegral_exchangeFillingNativeScreen_pair_le θ hθ hPhys U hU a b wL wM hwL hwM)
  · exact exchangeFillingNativeLower_crossed_pair_zero o p hK hr hL hM hd hdr wL wM hCloseL hCloseM
      screenAux U hab
  · intro z hW hSin
    exact exchangeFillingNativeLower_crossed_pair_zero o p hK hr hL hM hd hdr wL wM hCloseL hCloseM
      screenAux U hab.symm z
      (by rwa [exchangeFillingRetainedPairWeight_comm wL wM hcL hcM (z b) (z a)]) (by rwa [mul_comm])
  · exact exchangeFillingNativeLower_bothMove_pure o p hK wL wM V n
      (exchangeFillingNativeRoutingValue_fixedPhysicalNumber n θ U hNum) hab
  · exact exchangeFillingNativeLower_bothMove_weight o p hK wL wM hTransferL hTransferM

end
end BoseEinstein
