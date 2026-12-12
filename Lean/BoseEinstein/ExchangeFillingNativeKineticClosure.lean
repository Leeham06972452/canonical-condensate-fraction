import BoseEinstein.ExchangeFillingNativeKineticBound

/-! Passage from the smooth core to the closed native directional graph. -/

namespace BoseEinstein

open Filter Set MeasureTheory
open scoped Topology ENNReal BigOperators
noncomputable section

open private exchangeFillingInputDirectionalDerivative_hasDeriv
  from BoseEinstein.ExchangeFillingNativeRoutingIntegral

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {L M : SideLength} (o : Torus L) (p : Torus M)

local notation "InPoint" => Torus L ⊕ Torus M
local notation "OutPoint" => ExchangeFillingChartPoint L M M
local notation "pointVolume" => exchangeFillingWithSpectatorMeasure (localExchangeSumVolume L M)
  (volume : Measure (Torus M))

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem exchangeFillingNativeRoutingValue_sub
    (θ : ι → (ι → InPoint) → ℝ) (U V : (ι → InPoint) → ℂ) :
    exchangeFillingNativeRoutingValue θ (U - V) =
      exchangeFillingNativeRoutingValue θ U - exchangeFillingNativeRoutingValue θ V := by
  funext x
  simp only [exchangeFillingNativeRoutingValue, Pi.sub_apply, mul_sub]

omit [Fintype ι] in
private theorem exchangeFillingPointwiseChartRotation_sub (H : ℝ) (φ : (Fin 3 → ℝ) → ℝ)
    (order : List ι) (U V : (ι → OutPoint) → ℂ) :
    exchangeFillingPointwiseChartRotation o p H φ order (U - V) =
      exchangeFillingPointwiseChartRotation o p H φ order U -
      exchangeFillingPointwiseChartRotation o p H φ order V := by
  induction order with
  | nil => rfl
  | cons b rest ih =>
    simp only [exchangeFillingPointwiseChartRotation, List.foldr_cons] at ih ⊢
    rw [ih]
    funext x
    simp only [exchangeFillingPointwiseChartStep, Pi.sub_apply, mul_sub]
    ring

private theorem exchangeFillingInputDirectionalDerivative_sub (a : ι) (j : Fin 3)
    {U V : (ι → InPoint) → ℂ} (hU : ExchangeFillingInputSmooth o p U)
    (hV : ExchangeFillingInputSmooth o p V) :
    exchangeFillingInputDirectionalDerivative a j (U - V) =
      exchangeFillingInputDirectionalDerivative a j U - exchangeFillingInputDirectionalDerivative a j V := by
  funext x
  exact ((exchangeFillingInputDirectionalDerivative_hasDeriv o p a j U hU x).sub
    (exchangeFillingInputDirectionalDerivative_hasDeriv o p a j V hV x)).deriv

private theorem exchangeFillingDirectionalDerivative_sub (a : ι) (j : Fin 3)
    {U V : (ι → OutPoint) → ℂ} (hU : ExchangeFillingChartSmooth o p p U)
    (hV : ExchangeFillingChartSmooth o p p V) :
    exchangeFillingDirectionalDerivative a j (U - V) =
      exchangeFillingDirectionalDerivative a j U - exchangeFillingDirectionalDerivative a j V := by
  funext x
  exact ((hU.differentiable_exchangeFillingShiftAt o p a j x).hasDerivAt.sub
    (hV.differentiable_exchangeFillingShiftAt o p a j x).hasDerivAt).deriv

private theorem exchangeFilling_toLp_sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {U V W : Ω → ℂ} (hU : MemLp U 2 μ) (hV : MemLp V 2 μ) (hW : MemLp W 2 μ)
    (h : W = U - V) : hW.toLp W = hU.toLp U - hV.toLp V := by
  subst W
  exact hU.toLp_sub hV

set_option maxHeartbeats 900000 in
/-- Any wave and directional jet which are limits of smooth fixed-number
inputs have actual native exchange outputs with convergent directional
jets. In the hard-sphere case the approximating inputs can be chosen from
the smooth Dirichlet core. The output wave is the L² isometry on the limit. -/
theorem tendsto_exchangeFillingNativeJointDerivativeLP {H δ : ℝ}
    (hL : H ≤ L.val) (hM : H ≤ M.val) (hδ : 0 < δ)
    {φ : (Fin 3 → ℝ) → ℝ} (hφ : ContDiff ℝ smoothOrder φ)
    (hSupport : Function.support φ ⊆ localExchangeInset H δ)
    {m : ℕ} (a : Fin (m + 1)) (j : Fin 3)
    (θ : Fin (m + 1) → (Fin (m + 1) → InPoint) → ℝ)
    (hθ : ExchangeFillingScreenAnglesSmooth o p θ)
    (hPhysical : ∀ x a u, x a = Sum.inl u → θ a x = 0)
    (n : ℕ) (order : List (Fin (m + 1))) (hOrder : order.Nodup) (ha : a ∈ order)
    {Cs Cr : ℝ} (hCs : 0 ≤ Cs) (hCr : 0 ≤ Cr)
    (hs : ∀ x, (∑ b, exchangeFillingInputDirectionalDerivative a j (θ b) x ^ 2) ≤ Cs)
    (hr : ∀ z ∈ localHalfOpenCube 0 H, fderiv ℝ φ z (Pi.single j 1) ^ 2 ≤ Cr)
    (U : ℕ → (Fin (m + 1) → InPoint) → ℂ) (hU : ∀ k, ExchangeFillingInputSmooth o p (U k))
    (hNum : ∀ k x, localExchangePhysicalCount (exchangeFillingInputPhysicalTag ∘ x) ≠ n → U k x = 0)
    (hULp : ∀ k, MemLp (U k) 2 (Measure.pi fun _ ↦ localExchangeSumVolume L M))
    (hDU : ∀ k, MemLp (exchangeFillingInputDirectionalDerivative a j (U k)) 2
      (Measure.pi fun _ ↦ localExchangeSumVolume L M))
    (u d : Lp ℂ 2 (Measure.pi fun _ : Fin (m + 1) ↦ localExchangeSumVolume L M))
    (hu : Tendsto (fun k ↦ (hULp k).toLp (U k)) atTop (𝓝 u))
    (hd : Tendsto (fun k ↦ (hDU k).toLp (exchangeFillingInputDirectionalDerivative a j (U k))) atTop (𝓝 d)) :
    let T := exchangeFillingNativeJointRotation o p hL hM θ (hθ.measurable o p) hPhysical φ
      hφ.continuous.measurable (fun _ hx ↦ localExchangeInset_subset hδ (hSupport hx)) order
    let W (k : ℕ) := exchangeFillingPointwiseChartRotation o p H φ order (exchangeFillingNativeRoutingValue θ (U k))
    let hW (k : ℕ) := exchangeFillingPointwiseChartRotation_smooth o p p hδ hL hM hφ hSupport order
      (exchangeFillingNativeRoutingValue_smooth o p hθ (hU k))
    let D (k : ℕ) := (memLp_exchangeFillingDirectionalDerivative o p (hW k) a j).toLp
      (exchangeFillingDirectionalDerivative a j (W k))
    ∃ e : Lp ℂ 2 (Measure.pi fun _ : Fin (m + 1) ↦ pointVolume),
      Tendsto (fun k ↦ (T ((hULp k).toLp (U k)), D k)) atTop (𝓝 (T u, e)) ∧
        ‖e‖ ^ 2 ≤ ‖d‖ ^ 2 + (Cs + Cr) * ‖u‖ ^ 2 := by
  intro T W hW D
  let v (k : ℕ) := (hULp k).toLp (U k)
  let dv (k : ℕ) := (hDU k).toLp (exchangeFillingInputDirectionalDerivative a j (U k))
  have hDiff (i k : ℕ) : ‖D i - D k‖ ^ 2 ≤ ‖dv i - dv k‖ ^ 2 + (Cs + Cr) * ‖v i - v k‖ ^ 2 := by
    have hSub : ExchangeFillingInputSmooth o p (U i - U k) := fun s ↦ (hU i s).sub (hU k s)
    have hSubNum x (hx : localExchangePhysicalCount (exchangeFillingInputPhysicalTag ∘ x) ≠ n) :
        (U i - U k) x = 0 := by simp [hNum i x hx, hNum k x hx]
    have hDeriv := exchangeFillingInputDirectionalDerivative_sub o p a j (hU i) (hU k)
    have hSubDU : MemLp (exchangeFillingInputDirectionalDerivative a j (U i - U k)) 2
        (Measure.pi fun _ ↦ localExchangeSumVolume L M) := hDeriv ▸ (hDU i).sub (hDU k)
    have hSubU := (hULp i).sub (hULp k)
    let W' := exchangeFillingPointwiseChartRotation o p H φ order
      (exchangeFillingNativeRoutingValue θ (U i - U k))
    let hW' : ExchangeFillingChartSmooth o p p W' :=
      exchangeFillingPointwiseChartRotation_smooth o p p hδ hL hM hφ hSupport order
        (exchangeFillingNativeRoutingValue_smooth o p hθ hSub)
    have hWsub : W' = W i - W k := by
      unfold W'
      rw [exchangeFillingNativeRoutingValue_sub, exchangeFillingPointwiseChartRotation_sub]
    have hDsub : exchangeFillingDirectionalDerivative a j W' =
        exchangeFillingDirectionalDerivative a j (W i) - exchangeFillingDirectionalDerivative a j (W k) :=
      hWsub ▸ exchangeFillingDirectionalDerivative_sub o p a j (hW i) (hW k)
    have h := norm_sq_exchangeFillingNativeJointDerivative_toLp_le o p hL hM hδ hφ hSupport a j θ hθ hPhysical
      _ hSub n hSubNum order hOrder ha hCs hCr hs hr hSubU hSubDU
    change ‖(memLp_exchangeFillingDirectionalDerivative o p hW' a j).toLp
      (exchangeFillingDirectionalDerivative a j W')‖ ^ 2 ≤ _ at h
    rw [exchangeFilling_toLp_sub (memLp_exchangeFillingDirectionalDerivative o p (hW i) a j)
      (memLp_exchangeFillingDirectionalDerivative o p (hW k) a j) _ hDsub,
      exchangeFilling_toLp_sub (hDU i) (hDU k) _ hDeriv, (hULp i).toLp_sub (hULp k)] at h
    exact h
  have hDistV := cauchySeq_iff_tendsto_dist_atTop_0.mp (hu.cauchySeq)
  have hDistD := cauchySeq_iff_tendsto_dist_atTop_0.mp (hd.cauchySeq)
  have hBoundT : Tendsto (fun z : ℕ × ℕ ↦ ‖dv z.1 - dv z.2‖ ^ 2 + (Cs + Cr) * ‖v z.1 - v z.2‖ ^ 2)
      atTop (𝓝 0) := by
    simpa only [← dist_eq_norm, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] using
      (hDistD.pow 2).add ((hDistV.pow 2).const_mul (Cs + Cr))
  have hCauchy : CauchySeq D := by
    apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
    have hSQ : Tendsto (fun z : ℕ × ℕ ↦ ‖D z.1 - D z.2‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ sq_nonneg _) (fun z ↦ hDiff z.1 z.2) hBoundT
    have hRoot := Real.continuous_sqrt.continuousAt.tendsto.comp hSQ
    change Tendsto (fun z : ℕ × ℕ ↦ Real.sqrt (‖D z.1 - D z.2‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) at hRoot
    simp only [dist_eq_norm]
    simpa only [Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using hRoot
  obtain ⟨e, he⟩ := cauchySeq_tendsto_of_complete hCauchy
  refine ⟨e, ((T.continuous.tendsto u).comp hu).prodMk_nhds he, ?_⟩
  apply le_of_tendsto_of_tendsto' (he.norm.pow 2) ((hd.norm.pow 2).add ((hu.norm.pow 2).const_mul (Cs + Cr)))
  intro k
  exact norm_sq_exchangeFillingNativeJointDerivative_toLp_le o p hL hM hδ hφ hSupport a j θ hθ hPhysical
    (U k) (hU k) n (hNum k) order hOrder ha hCs hCr hs hr (hULp k) (hDU k)

end
end BoseEinstein
