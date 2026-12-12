import BoseEinstein.ExchangeFillingNativeJetClosure
import BoseEinstein.ExchangeFillingNativeRotationCost
import BoseEinstein.PositionWeightedMass

/-! The exact native angular charges are continuous on the input wave. -/

namespace BoseEinstein

open Filter Set MeasureTheory
open scoped ENNReal BigOperators Topology
noncomputable section

open private exchangeFillingInput_cover_measurable_bound
  from BoseEinstein.ExchangeFillingNativeInputSobolev
open private exchangeFilling_lintegral_norm_sq_toLp from BoseEinstein.ExchangeFillingNativeKineticBound
open private measurable_exchangeFillingInputAngularWeight from BoseEinstein.ExchangeFillingNativeRotationCost

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {L M : SideLength} (o : Torus L) (p : Torus M)

local notation "InPoint" => Torus L ⊕ Torus M
local notation "pointVolume" => exchangeFillingWithSpectatorMeasure (localExchangeSumVolume L M)
  (volume : Measure (Torus M))

/-- The actual native screening and rotation charges at an input
configuration. In the rotational charge the affected particle must
survive routing. -/
def exchangeFillingNativeJointAngularWeight {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (a : ι) (j : Fin 3)
    (θ : ι → (ι → InPoint) → ℝ) (x : ι → InPoint) : ℝ :=
  (∑ b, exchangeFillingInputDirectionalDerivative a j (θ b) x ^ 2) +
    (exchangeFillingInputAngularWeight o p H φ j (x a)).toReal * Real.cos (θ a x) ^ 2

private theorem exchangeFillingInputAngularWeight_le {H : ℝ} (φ : (Fin 3 → ℝ) → ℝ)
    (j : Fin 3) {C : ℝ} (hC : ∀ z ∈ localHalfOpenCube 0 H, fderiv ℝ φ z (Pi.single j 1) ^ 2 ≤ C)
    (x : InPoint) : exchangeFillingInputAngularWeight o p H φ j x ≤ ENNReal.ofReal C := by
  cases x with
  | inl x =>
    simp only [exchangeFillingInputAngularWeight, Sum.elim_inl]
    by_cases hx : x ∈ localExchangeCell L o H
    · rw [indicator_of_mem hx]
      exact ENNReal.ofReal_le_ofReal (hC _ hx)
    · rw [indicator_of_notMem hx]
      exact zero_le
  | inr y =>
    simp only [exchangeFillingInputAngularWeight, Sum.elim_inr]
    by_cases hy : y ∈ localExchangeCell M p H
    · rw [indicator_of_mem hy]
      exact ENNReal.ofReal_le_ofReal (hC _ hy)
    · rw [indicator_of_notMem hy]
      exact zero_le

private theorem measurable_exchangeFillingNativeJointAngularWeight {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : ℝ) {φ : (Fin 3 → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ) (a : ι) (j : Fin 3)
    {θ : ι → (ι → InPoint) → ℝ} (hθ : ExchangeFillingScreenAnglesSmooth o p θ) :
    Measurable (exchangeFillingNativeJointAngularWeight o p H φ a j θ) := by
  apply Measurable.add
  · exact Finset.measurable_sum _ fun b _ ↦
      (measurable_bound_exchangeFillingScreenAngleDerivative o p hθ a j b).1.pow_const 2
  · exact (ENNReal.measurable_toReal.comp ((measurable_exchangeFillingInputAngularWeight o p H hφ j).comp
      (measurable_pi_apply a))).mul ((Real.continuous_cos.measurable.comp (hθ.measurable o p a)).pow_const 2)

private theorem exchangeFillingNativeJointAngularWeight_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (a : ι) (j : Fin 3) (θ : ι → (ι → InPoint) → ℝ)
    {Cs Cr : ℝ} (hCr : 0 ≤ Cr)
    (hs : ∀ x, (∑ b, exchangeFillingInputDirectionalDerivative a j (θ b) x ^ 2) ≤ Cs)
    (hr : ∀ z ∈ localHalfOpenCube 0 H, fderiv ℝ φ z (Pi.single j 1) ^ 2 ≤ Cr)
    (x : ι → InPoint) : exchangeFillingNativeJointAngularWeight o p H φ a j θ x ∈ Icc 0 (Cs + Cr) := by
  unfold exchangeFillingNativeJointAngularWeight
  constructor
  · exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
  · apply add_le_add (hs x)
    let A := exchangeFillingInputAngularWeight o p H φ j (x a)
    calc
      _ ≤ A.toReal * 1 := mul_le_mul_of_nonneg_left (by
        nlinarith only [Real.sin_sq_add_cos_sq (θ a x), sq_nonneg (Real.sin (θ a x))]) ENNReal.toReal_nonneg
      _ ≤ Cr := by
        rw [mul_one, ← ENNReal.toReal_ofReal hCr]
        exact ENNReal.toReal_mono ENNReal.ofReal_ne_top
          (exchangeFillingInputAngularWeight_le o p φ j hr (x a))

set_option maxHeartbeats 1600000 in
/-- On the actual smooth native exchange the angular correction is
one bounded quadratic observable of the input L² wave. -/
theorem norm_sq_exchangeFillingNativeJointDerivative_toLp_eq {H δ : ℝ}
    (hL : H ≤ L.val) (hM : H ≤ M.val) (hδ : 0 < δ)
    {φ : (Fin 3 → ℝ) → ℝ} (hφ : ContDiff ℝ smoothOrder φ)
    (hSupport : Function.support φ ⊆ localExchangeInset H δ)
    {m : ℕ} (a : Fin (m + 1)) (j : Fin 3)
    (θ : Fin (m + 1) → (Fin (m + 1) → InPoint) → ℝ) (hθ : ExchangeFillingScreenAnglesSmooth o p θ)
    (hPhysical : ∀ x a u, x a = Sum.inl u → θ a x = 0)
    (U : (Fin (m + 1) → InPoint) → ℂ) (hU : ExchangeFillingInputSmooth o p U) (n : ℕ)
    (hNum : ∀ x, localExchangePhysicalCount (exchangeFillingInputPhysicalTag ∘ x) ≠ n → U x = 0)
    (order : List (Fin (m + 1))) (hOrder : order.Nodup) (ha : a ∈ order)
    {Cs Cr : ℝ} (hCr : 0 ≤ Cr)
    (hs : ∀ x, (∑ b, exchangeFillingInputDirectionalDerivative a j (θ b) x ^ 2) ≤ Cs)
    (hr : ∀ z ∈ localHalfOpenCube 0 H, fderiv ℝ φ z (Pi.single j 1) ^ 2 ≤ Cr) :
    let ν := Measure.pi fun _ : Fin (m + 1) ↦ localExchangeSumVolume L M
    let hLp := memLp_exchangeFillingInputSmooth o p hU
    let u := hLp.1.toLp U
    let d := (hLp.2 a j).toLp (exchangeFillingInputDirectionalDerivative a j U)
    let W := exchangeFillingPointwiseChartRotation o p H φ order (exchangeFillingNativeRoutingValue θ U)
    let hW := exchangeFillingPointwiseChartRotation_smooth o p p hδ hL hM hφ hSupport order
      (exchangeFillingNativeRoutingValue_smooth o p hθ hU)
    let e := (memLp_exchangeFillingDirectionalDerivative o p hW a j).toLp
      (exchangeFillingDirectionalDerivative a j W)
    ‖e‖ ^ 2 = ‖d‖ ^ 2 +
      ∫ x, exchangeFillingNativeJointAngularWeight o p H φ a j θ x * ‖u x‖ ^ 2 ∂ν := by
  intro ν hLp u d W hW e
  let S (x : Fin (m + 1) → InPoint) := ∑ b, exchangeFillingInputDirectionalDerivative a j (θ b) x ^ 2
  let A (x : Fin (m + 1) → InPoint) := exchangeFillingInputAngularWeight o p H φ j (x a)
  let R (x : Fin (m + 1) → InPoint) := (A x).toReal * Real.cos (θ a x) ^ 2
  let C := exchangeFillingNativeJointAngularWeight o p H φ a j θ
  let Du := exchangeFillingInputDirectionalDerivative a j U
  let hDLp := hLp.2 a j
  let hELp := memLp_exchangeFillingDirectionalDerivative o p hW a j
  have hC1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hS (x : Fin (m + 1) → InPoint) : 0 ≤ S x := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hR (x : Fin (m + 1) → InPoint) : 0 ≤ R x := mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  have hA (x : Fin (m + 1) → InPoint) : A x ≤ ENNReal.ofReal Cr :=
    exchangeFillingInputAngularWeight_le o p φ j hr (x a)
  have hATop (x : Fin (m + 1) → InPoint) : A x ≠ ∞ := ((hA x).trans_lt ENNReal.ofReal_lt_top).ne
  have hRange := exchangeFillingNativeJointAngularWeight_bounds o p H φ a j θ hCr hs hr
  have hBound (x : Fin (m + 1) → InPoint) : C x ≤ Cs + Cr := (hRange x).2
  have hNonneg (x : Fin (m + 1) → InPoint) : 0 ≤ C x := (hRange x).1
  have hCMeas : Measurable C := measurable_exchangeFillingNativeJointAngularWeight o p H hC1 a j hθ
  have hCont := integrable_weighted_norm_sq C hCMeas hNonneg hBound u
  have hUMeas : Measurable U := (exchangeFillingInput_cover_measurable_bound o p fun s ↦ (hU s).continuous).1
  have hSMeas : Measurable S := Finset.measurable_sum _ fun b _ ↦
    (measurable_bound_exchangeFillingScreenAngleDerivative o p hθ a j b).1.pow_const 2
  have hSMass : Measurable (fun x ↦ ENNReal.ofReal (S x * ‖U x‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp (hSMeas.mul (hUMeas.norm.pow_const 2))
  have hEMeas : AEMeasurable (fun x ↦ ENNReal.ofReal (‖Du x‖ ^ 2)) ν :=
    ENNReal.measurable_ofReal.comp_aemeasurable (hDLp.aestronglyMeasurable.norm.aemeasurable.pow_const 2)
  have hF (x : Fin (m + 1) → InPoint) :
      ENNReal.ofReal (‖U x‖ ^ 2) * A x * ENNReal.ofReal (Real.cos (θ a x) ^ 2) =
        ENNReal.ofReal (R x * ‖U x‖ ^ 2) := by
    rw [ENNReal.ofReal_mul (hR x)]
    unfold R
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hATop x)]
    ac_rfl
  have hBalance := lintegral_exchangeFillingNativeJointKinetic o p hL hM hδ hφ hSupport a j θ hθ
    hPhysical U hU n hNum order hOrder ha
  have hAng := lintegral_exchangeFillingNativeAngularDensity_eq_input o p hL hM hC1 a j θ
    (hθ.measurable o p) hPhysical U hUMeas
  dsimp only at hBalance hAng
  rw [hAng] at hBalance
  change (∫⁻ x, ENNReal.ofReal (‖exchangeFillingDirectionalDerivative a j W x‖ ^ 2)
      ∂(Measure.pi fun _ ↦ pointVolume)) =
    (∫⁻ x, ENNReal.ofReal (‖Du x‖ ^ 2 + S x * ‖U x‖ ^ 2) ∂ν) +
    ∫⁻ x, ENNReal.ofReal (‖U x‖ ^ 2) * A x * ENNReal.ofReal (Real.cos (θ a x) ^ 2) ∂ν at hBalance
  have hScreenEnergy (x : Fin (m + 1) → InPoint) : ENNReal.ofReal (‖Du x‖ ^ 2 + S x * ‖U x‖ ^ 2) =
      ENNReal.ofReal (‖Du x‖ ^ 2) + ENNReal.ofReal (S x * ‖U x‖ ^ 2) :=
    ENNReal.ofReal_add (sq_nonneg _) (mul_nonneg (hS x) (sq_nonneg _))
  have hEnergy : ENNReal.ofReal (‖e‖ ^ 2) = ENNReal.ofReal (‖d‖ ^ 2) +
      ∫⁻ x, ENNReal.ofReal (C x * ‖u x‖ ^ 2) ∂ν := by
    rw [← exchangeFilling_lintegral_norm_sq_toLp hELp, ← exchangeFilling_lintegral_norm_sq_toLp hDLp, hBalance]
    simp_rw [hF, hScreenEnergy]
    rw [lintegral_add_left' hEMeas, add_assoc, ← lintegral_add_left hSMass]
    congr 1
    apply lintegral_congr_ae
    filter_upwards [hLp.1.coeFn_toLp] with x hx
    rw [← ENNReal.ofReal_add (mul_nonneg (hS x) (sq_nonneg _)) (mul_nonneg (hR x) (sq_nonneg _))]
    change u x = U x at hx
    rw [hx, show C x = S x + R x from rfl, add_mul]
  rw [← ofReal_integral_eq_lintegral_ofReal hCont
    (Eventually.of_forall fun x ↦ mul_nonneg (hNonneg x) (sq_nonneg _)), ← ENNReal.ofReal_add (sq_nonneg _)
      (integral_nonneg (fun x ↦ mul_nonneg (hNonneg x) (sq_nonneg _)))] at hEnergy
  have hEnergyNonneg : 0 ≤ ‖d‖ ^ 2 + ∫ x, C x * ‖u x‖ ^ 2 ∂ν :=
    add_nonneg (sq_nonneg _) (integral_nonneg (fun x ↦ mul_nonneg (hNonneg x) (sq_nonneg _)))
  have hReal := congrArg ENNReal.toReal hEnergy
  change (ENNReal.ofReal (‖e‖ ^ 2)).toReal =
    (ENNReal.ofReal (‖d‖ ^ 2 + ∫ x, C x * ‖u x‖ ^ 2 ∂ν)).toReal at hReal
  rw [ENNReal.toReal_ofReal (sq_nonneg ‖e‖), ENNReal.toReal_ofReal hEnergyNonneg] at hReal
  exact hReal

set_option maxHeartbeats 1300000 in
/-- The limits supplied by the native graph closure satisfy the exact
directional identity with the same angular charges on the limiting wave. -/
theorem norm_sq_exchangeFillingNativeJointDerivativeLimit_eq {H δ : ℝ}
    (hL : H ≤ L.val) (hM : H ≤ M.val) (hδ : 0 < δ)
    {φ : (Fin 3 → ℝ) → ℝ} (hφ : ContDiff ℝ smoothOrder φ)
    (hSupport : Function.support φ ⊆ localExchangeInset H δ)
    {m : ℕ} (a : Fin (m + 1)) (j : Fin 3)
    (θ : Fin (m + 1) → (Fin (m + 1) → InPoint) → ℝ) (hθ : ExchangeFillingScreenAnglesSmooth o p θ)
    (hPhysical : ∀ x a u, x a = Sum.inl u → θ a x = 0)
    (n : ℕ) (order : List (Fin (m + 1))) (hOrder : order.Nodup) (ha : a ∈ order)
    {Cs Cr : ℝ} (hCr : 0 ≤ Cr)
    (hs : ∀ x, (∑ b, exchangeFillingInputDirectionalDerivative a j (θ b) x ^ 2) ≤ Cs)
    (hr : ∀ z ∈ localHalfOpenCube 0 H, fderiv ℝ φ z (Pi.single j 1) ^ 2 ≤ Cr)
    (U : ℕ → (Fin (m + 1) → InPoint) → ℂ) (hU : ∀ k, ExchangeFillingInputSmooth o p (U k))
    (hNum : ∀ k x, localExchangePhysicalCount (exchangeFillingInputPhysicalTag ∘ x) ≠ n → U k x = 0)
    (u d : Lp ℂ 2 (Measure.pi fun _ : Fin (m + 1) ↦ localExchangeSumVolume L M))
    (e : Lp ℂ 2 (Measure.pi fun _ : Fin (m + 1) ↦ pointVolume))
    (hu : Tendsto (fun k ↦ (memLp_exchangeFillingInputSmooth o p (hU k)).1.toLp (U k)) atTop (𝓝 u))
    (hd : Tendsto (fun k ↦ ((memLp_exchangeFillingInputSmooth o p (hU k)).2 a j).toLp
      (exchangeFillingInputDirectionalDerivative a j (U k))) atTop (𝓝 d))
    (he :
      let W (k : ℕ) := exchangeFillingPointwiseChartRotation o p H φ order
        (exchangeFillingNativeRoutingValue θ (U k))
      let hW (k : ℕ) := exchangeFillingPointwiseChartRotation_smooth o p p hδ hL hM hφ hSupport order
        (exchangeFillingNativeRoutingValue_smooth o p hθ (hU k))
      Tendsto (fun k ↦ (memLp_exchangeFillingDirectionalDerivative o p (hW k) a j).toLp
        (exchangeFillingDirectionalDerivative a j (W k))) atTop (𝓝 e)) :
    ‖e‖ ^ 2 = ‖d‖ ^ 2 +
      ∫ x, exchangeFillingNativeJointAngularWeight o p H φ a j θ x * ‖u x‖ ^ 2
        ∂(Measure.pi fun _ ↦ localExchangeSumVolume L M) := by
  let ν := Measure.pi fun _ : Fin (m + 1) ↦ localExchangeSumVolume L M
  let C := exchangeFillingNativeJointAngularWeight o p H φ a j θ
  have hMeas : Measurable C := measurable_exchangeFillingNativeJointAngularWeight o p H
    (hφ.of_le (by simp)) a j hθ
  have hR := exchangeFillingNativeJointAngularWeight_bounds o p H φ a j θ hCr hs hr
  have hMass := continuous_integral_weighted_norm_sq (μ := ν) C hMeas
    (fun x ↦ (hR x).1) (fun x ↦ (hR x).2)
  have hRight := (hd.norm.pow 2).add ((hMass.tendsto u).comp hu)
  apply tendsto_nhds_unique (he.norm.pow 2)
  apply hRight.congr
  intro k
  exact (norm_sq_exchangeFillingNativeJointDerivative_toLp_eq o p hL hM hδ hφ hSupport a j θ hθ hPhysical
    (U k) (hU k) n (hNum k) order hOrder ha hCr hs hr).symm

end
end BoseEinstein
