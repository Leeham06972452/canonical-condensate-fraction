import BoseEinstein.ExchangeFillingNativeDerivativeLp
import BoseEinstein.LocalParticleExchangeKinetic

/-! The exact kinetic balance in the two matching one-coordinate charts. -/

namespace BoseEinstein

open Filter Set
open scoped Topology
noncomputable section

open private swapAt from BoseEinstein.ExchangeFillingCoordinateRotationWave
open private exchangeFillingChartSwap exchangeFillingChartCos exchangeFillingChartSin
  from BoseEinstein.ExchangeFillingLabelledSmoothWave
open private exchangeOneBodyCosine exchangeOneBodySignedSine
  from BoseEinstein.ExchangeFillingOneBodyWave
open private exchangeFillingChartProject_shift from BoseEinstein.ExchangeFillingNativeDerivativeCommute

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {L M : SideLength} (o : Torus L) (p : Torus M)

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)
local notation "Point" => ExchangeFillingChartPoint L M M

/-- Physical is encoded as false. Both auxiliary tags are nonphysical. -/
def exchangeFillingPhysicalTag : Point → Bool :=
  Sum.elim (Sum.elim (fun _ ↦ false) (fun _ ↦ true)) (fun _ ↦ true)

/-- With all other positions fixed, fixed physical number forbids a
simultaneously live physical and auxiliary one-coordinate component. -/
theorem exchangeFilling_oneLabel_pure_of_fixedPhysicalNumber
    (U : (ι → Point) → ℂ) (n : ℕ)
    (hNum : ∀ x, localExchangePhysicalCount (exchangeFillingPhysicalTag ∘ x) ≠ n → U x = 0)
    (a : ι) (x : ι → Point) :
    (∀ u : Torus L, U (Function.update x a (.inl (.inl u))) = 0) ∨
      (∀ v : Torus M, U (Function.update x a (.inl (.inr v))) = 0) := by
  let s := Function.update (exchangeFillingPhysicalTag ∘ x) a false
  have hL (u : Torus L) : exchangeFillingPhysicalTag ∘ Function.update x a (.inl (.inl u)) = s := by
    funext i
    by_cases hi : i = a
    · subst i
      simp [s, exchangeFillingPhysicalTag]
    · simp [s, hi, Function.comp_apply]
  have hM (v : Torus M) :
      exchangeFillingPhysicalTag ∘ Function.update x a (.inl (.inr v)) = localExchangeFlip a s := by
    funext i
    by_cases hi : i = a
    · subst i
      simp [s, exchangeFillingPhysicalTag]
    · rw [localExchangeFlip_apply_of_ne a s hi]
      simp [s, hi, Function.comp_apply]
  by_cases h : localExchangePhysicalCount s = n
  · right
    intro v
    apply hNum
    rw [hM v, ← h]
    exact localExchangePhysicalCount_flip_ne a s
  · left
    intro u
    apply hNum
    rwa [hL u]

private theorem exchangeFilling_scalarKinetic
    {g : ℝ → ℝ} {A B : ℝ → ℂ} {dg : ℝ} {dA dB : ℂ}
    (hg : HasDerivAt g dg 0) (hA : HasDerivAt A dA 0) (hB : HasDerivAt B dB 0)
    (hPure : (∀ t, A t = 0) ∨ (∀ t, B t = 0)) :
    ‖deriv (fun t ↦ (Real.cos (g t) : ℂ) * A t + (Real.sin (g t) : ℂ) * B t) 0‖ ^ 2 +
      ‖deriv (fun t ↦ -(Real.sin (g t) : ℂ) * A t + (Real.cos (g t) : ℂ) * B t) 0‖ ^ 2 =
      ‖dA‖ ^ 2 + ‖dB‖ ^ 2 + dg ^ 2 * (‖A 0‖ ^ 2 + ‖B 0‖ ^ 2) := by
  have hC := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hg.cos
  have hS := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hg.sin
  simp only [Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_neg] at hC hS
  change HasDerivAt (fun t ↦ (Real.cos (g t) : ℂ)) _ 0 at hC
  change HasDerivAt (fun t ↦ (Real.sin (g t) : ℂ)) _ 0 at hS
  have hF : HasDerivAt (fun t ↦ (Real.cos (g t) : ℂ) * A t + (Real.sin (g t) : ℂ) * B t) _ 0 :=
    (hC.mul hA).add (hS.mul hB)
  have hG : HasDerivAt (fun t ↦ -(Real.sin (g t) : ℂ) * A t + (Real.cos (g t) : ℂ) * B t) _ 0 :=
    (hS.neg.mul hA).add (hC.mul hB)
  rw [hF.deriv, hG.deriv]
  have hTrig := Real.sin_sq_add_cos_sq (g 0)
  rcases hPure with hAZ | hBZ
  · have hA0 : A = 0 := funext hAZ
    have hdA : dA = 0 := by rw [← hA.deriv, hA0]; exact deriv_const 0 0
    rw [hdA, hAZ 0]
    simp only [mul_zero, zero_add, add_zero, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im]
    linear_combination
      (dg ^ 2 * ((B 0).re ^ 2 + (B 0).im ^ 2) + dB.re ^ 2 + dB.im ^ 2) * hTrig
  · have hB0 : B = 0 := funext hBZ
    have hdB : dB = 0 := by rw [← hB.deriv, hB0]; exact deriv_const 0 0
    rw [hdB, hBZ 0]
    simp only [mul_zero, add_zero, norm_zero, zero_pow (by decide : 2 ≠ 0), Pi.neg_apply]
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im]
    linear_combination
      (dg ^ 2 * ((A 0).re ^ 2 + (A 0).im ^ 2) + dA.re ^ 2 + dA.im ^ 2) * hTrig

/-- The native exchange with all other labels frozen is exactly the
two-dimensional rotation on each pair of positions of the common chart. -/
def exchangeFillingOneLabelProjected (a : ι) (x : ι → Point) (b : Bool) (z : Fin 3 → ℝ) : ι → Point :=
  Function.update x a (exchangeFillingChartProject o p p (some b) z)

omit [Fintype ι] in
private theorem exchangeFillingOneLabelProjected_swap {H : ℝ} (hL : H ≤ L.val) (hM : H ≤ M.val)
    (a : ι) (x : ι → Point) (b : Bool) {z : Fin 3 → ℝ} (hz : z ∈ localHalfOpenCube 0 H) :
    swapAt (exchangeFillingChartSwap o p H) a (exchangeFillingOneLabelProjected o p a x b z) =
      exchangeFillingOneLabelProjected o p a x (!b) z := by
  have hZL : localExchangeProject L o z ∈ localExchangeCell L o H := by
    change localExchangeLift L o (localExchangeProject L o z) ∈ localHalfOpenCube 0 H
    rwa [localExchangeLift_project L o z (localExchange_cube_subset hL hz)]
  have hZM : localExchangeProject M p z ∈ localExchangeCell M p H := by
    change localExchangeLift M p (localExchangeProject M p z) ∈ localHalfOpenCube 0 H
    rwa [localExchangeLift_project M p z (localExchange_cube_subset hM hz)]
  funext i
  by_cases hi : i = a
  · subst i
    cases b
    · simp only [swapAt, ite_true, exchangeFillingOneLabelProjected, Function.update_self]
      change Sum.inl (localExchangeSwap L M o p H (Sum.inl (localExchangeProject L o z))) =
        Sum.inl (Sum.inr (localExchangeProject M p z))
      rw [localExchangeSwap_inl_of_mem L M o p hZL,
        localExchangeTransport_project L M o p (localExchange_cube_subset hL hz)]
    · simp only [swapAt, ite_true, exchangeFillingOneLabelProjected, Function.update_self]
      change Sum.inl (localExchangeSwap L M o p H (Sum.inr (localExchangeProject M p z))) =
        Sum.inl (Sum.inl (localExchangeProject L o z))
      rw [localExchangeSwap_inr_of_mem L M o p hZM,
        localExchangeTransport_project M L p o (localExchange_cube_subset hM hz)]
  · simp only [swapAt, hi, ite_false, exchangeFillingOneLabelProjected, Function.update_of_ne hi]

omit [Fintype ι] in
private theorem exchangeFillingOneLabelProjected_step {H : ℝ} (hL : H ≤ L.val) (hM : H ≤ M.val)
    (φ : (Fin 3 → ℝ) → ℝ) (a : ι) (x : ι → Point) (U : (ι → Point) → ℂ)
    (b : Bool) {z : Fin 3 → ℝ} (hz : z ∈ localHalfOpenCube 0 H) :
    exchangeFillingPointwiseChartStep o p H φ a U (exchangeFillingOneLabelProjected o p a x b z) =
      (localExchangeCoefficient (φ z) b b : ℂ) * U (exchangeFillingOneLabelProjected o p a x b z) +
      (localExchangeCoefficient (φ z) b (!b) : ℂ) * U (exchangeFillingOneLabelProjected o p a x (!b) z) := by
  rw [exchangeFillingPointwiseChartStep, exchangeFillingOneLabelProjected_swap o p hL hM a x b hz]
  cases b
  · simp [exchangeFillingOneLabelProjected, exchangeFillingChartProject, exchangeOneBodyCosine,
      exchangeOneBodySignedSine, localExchangeCoefficient, localExchangeAngle,
      localExchangeLift_project L o z (localExchange_cube_subset hL hz)]
  · simp [exchangeFillingOneLabelProjected, exchangeFillingChartProject, exchangeOneBodyCosine,
      exchangeOneBodySignedSine, localExchangeCoefficient, localExchangeAngle,
      localExchangeLift_project M p z (localExchange_cube_subset hM hz)]

omit [Fintype ι] in
private theorem exchangeFillingOneLabelProjected_shift (a : ι) (j : Fin 3) (t : ℝ)
    (x : ι → Point) (b : Bool) (z : Fin 3 → ℝ) :
    exchangeFillingShiftAt a j t (exchangeFillingOneLabelProjected o p a x b z) =
      exchangeFillingOneLabelProjected o p a x b (z + t • (Pi.single j 1 : Fin 3 → ℝ)) := by
  funext i
  by_cases hi : i = a
  · subst i
    simp only [exchangeFillingShiftAt, exchangeFillingOneLabelProjected, Function.update_self]
    exact (exchangeFillingChartProject_shift o p (some b) z j t).symm
  · simp only [exchangeFillingShiftAt, exchangeFillingOneLabelProjected, Function.update_of_ne hi]

set_option maxHeartbeats 1150000 in
/-- The two native one-label kinetic densities on the common interior
sum to the input densities plus the exact angular-gradient cost. -/
theorem exchangeFillingOneLabelKinetic_eq_on_chart
    {H : ℝ} (hL : H ≤ L.val) (hM : H ≤ M.val)
    {φ : (Fin 3 → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (a : ι) (j : Fin 3) (x : ι → Point) (U : (ι → Point) → ℂ)
    (hU : ExchangeFillingChartSmooth o p p U) (n : ℕ)
    (hNum : ∀ x, localExchangePhysicalCount (exchangeFillingPhysicalTag ∘ x) ≠ n → U x = 0)
    (z : Fin 3 → ℝ) (hz : ∀ k, z k ∈ Ioo 0 H) :
    let P := exchangeFillingOneLabelProjected o p a x false z
    let Q := exchangeFillingOneLabelProjected o p a x true z
    let V := exchangeFillingPointwiseChartStep o p H φ a U
    ‖exchangeFillingDirectionalDerivative a j V P‖ ^ 2 + ‖exchangeFillingDirectionalDerivative a j V Q‖ ^ 2 =
      ‖exchangeFillingDirectionalDerivative a j U P‖ ^ 2 + ‖exchangeFillingDirectionalDerivative a j U Q‖ ^ 2 +
        fderiv ℝ φ z (Pi.single j 1) ^ 2 * (‖U P‖ ^ 2 + ‖U Q‖ ^ 2) := by
  let zt (t : ℝ) := z + t • (Pi.single j 1 : Fin 3 → ℝ)
  let P := exchangeFillingOneLabelProjected o p a x false z
  let Q := exchangeFillingOneLabelProjected o p a x true z
  let V := exchangeFillingPointwiseChartStep o p H φ a U
  let A (t : ℝ) := U (exchangeFillingShiftAt a j t P)
  let B (t : ℝ) := U (exchangeFillingShiftAt a j t Q)
  have hNear : ∀ᶠ t in 𝓝 0, zt t ∈ localHalfOpenCube 0 H := by
    have hI (k : Fin 3) : ∀ᶠ t in 𝓝 0, zt t k ∈ Ioo 0 H := by
      have hFun : Continuous (fun t ↦ zt t k) :=
        (continuous_apply k).comp (continuous_const.add (continuous_id.smul continuous_const))
      exact hFun.continuousAt (by simpa [zt] using Ioo_mem_nhds (hz k).1 (hz k).2)
    filter_upwards [eventually_all.2 hI] with t ht
    exact fun k _ ↦ ⟨(ht k).1.le, by simpa only [Pi.zero_apply, zero_add] using (ht k).2⟩
  have hPA : (fun t ↦ V (exchangeFillingShiftAt a j t P)) =ᶠ[𝓝 0]
      (fun t ↦ (Real.cos (φ (zt t)) : ℂ) * A t + (Real.sin (φ (zt t)) : ℂ) * B t) := by
    filter_upwards [hNear] with t ht
    dsimp only [V, A, B, P, Q]
    simp only [exchangeFillingOneLabelProjected_shift]
    exact exchangeFillingOneLabelProjected_step o p hL hM φ a x U false ht
  have hQB : (fun t ↦ V (exchangeFillingShiftAt a j t Q)) =ᶠ[𝓝 0]
      (fun t ↦ -(Real.sin (φ (zt t)) : ℂ) * A t + (Real.cos (φ (zt t)) : ℂ) * B t) := by
    filter_upwards [hNear] with t ht
    dsimp only [V, A, B, P, Q]
    simp only [exchangeFillingOneLabelProjected_shift]
    rw [exchangeFillingOneLabelProjected_step o p hL hM φ a x U true ht]
    simp [localExchangeCoefficient, add_comm, zt]
  have hG : HasDerivAt (fun t ↦ φ (zt t)) (fderiv ℝ φ z (Pi.single j 1)) 0 := by
    have hPath : HasDerivAt zt (Pi.single j 1) 0 := by
      simpa only [zt, one_smul] using
        (((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single j (1 : ℝ))).const_add z)
    have hF : HasFDerivAt φ (fderiv ℝ φ z) (zt 0) := by
      simpa only [zt, zero_smul, add_zero] using (hφ.differentiable (by norm_num) z).hasFDerivAt
    exact hF.comp_hasDerivAt 0 hPath
  have hA : HasDerivAt A (exchangeFillingDirectionalDerivative a j U P) 0 :=
    (hU.differentiable_exchangeFillingShiftAt o p a j P).hasDerivAt
  have hB : HasDerivAt B (exchangeFillingDirectionalDerivative a j U Q) 0 :=
    (hU.differentiable_exchangeFillingShiftAt o p a j Q).hasDerivAt
  have hPure := exchangeFilling_oneLabel_pure_of_fixedPhysicalNumber U n hNum a x
  have hAZ (t : ℝ) : A t = U (exchangeFillingOneLabelProjected o p a x false (zt t)) :=
    congrArg U (exchangeFillingOneLabelProjected_shift o p a j t x false z)
  have hBZ (t : ℝ) : B t = U (exchangeFillingOneLabelProjected o p a x true (zt t)) :=
    congrArg U (exchangeFillingOneLabelProjected_shift o p a j t x true z)
  have hZero : (∀ t, A t = 0) ∨ (∀ t, B t = 0) :=
    hPure.imp (fun h t ↦ (hAZ t).trans (h _)) (fun h t ↦ (hBZ t).trans (h _))
  have hE := exchangeFilling_scalarKinetic hG hA hB hZero
  change ‖deriv _ 0‖ ^ 2 + ‖deriv _ 0‖ ^ 2 = _
  rw [hPA.deriv_eq, hQB.deriv_eq]
  rw [hAZ 0, hBZ 0, show zt 0 = z by simp [zt]] at hE
  exact hE

end
end BoseEinstein
