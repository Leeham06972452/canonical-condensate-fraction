import BoseEinstein.CondensateProofScales

/-! # The order of limits for the accepted deletion transport error -/

namespace BoseEinstein

open Filter Set
open scoped Topology

noncomputable section

/-- The two centered likelihood errors and the deleted-endpoint error. -/
def deletionRouteTransportError (K κ ε : ℝ) : ℝ :=
  2 * Real.sqrt (Real.exp (K * κ) - 1) + ((1 - ε)⁻¹ - (1 - ε))

private theorem deletionRouteTransportError_mono {K x y u w : ℝ}
    (hK : 0 ≤ K) (hxy : x ≤ y) (huw : u ≤ w) (hw : w < 1) :
    deletionRouteTransportError K x u ≤ deletionRouteTransportError K y w := by
  have hExp : Real.exp (K * x) - 1 ≤ Real.exp (K * y) - 1 :=
    sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxy hK)) 1
  have hInv : (1 - u)⁻¹ ≤ (1 - w)⁻¹ := inv_anti₀ (sub_pos.mpr hw) (sub_le_sub_left huw 1)
  exact add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hExp) (by norm_num))
    (sub_le_sub hInv (sub_le_sub_left huw 1))

private theorem deletionRouteTransportError_nonneg {K κ ε : ℝ}
    (hK : 0 ≤ K) (hκ : 0 ≤ κ) (hε : 0 ≤ ε) (hε₁ : ε < 1) :
    0 ≤ deletionRouteTransportError K κ ε := by
  simpa [deletionRouteTransportError] using deletionRouteTransportError_mono hK hκ hε hε₁

/-- The exclusion errors and inverse-side atom bounds make the transport
error uniformly small on the actual rounded fine sides, in the prescribed
order of limits. -/
theorem eventually_deletionRouteTransportError_small
    {ι BoxIndex : Type*} {F : Filter ι} {therm : ι → Filter BoxIndex}
    {u : ι → ℝ} (hu : Tendsto u F (𝓝 0))
    (A : ℝ → ℝ) {K C B zMax ζ : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hzMax : 0 < zMax) (hζ : 0 < ζ) :
    CondensateScalesEventually F therm B fun _ rNom i _ r ↦
      ∀ κ ε, 0 ≤ κ → 0 ≤ ε →
        κ ≤ 14 * |A rNom| * u i + C / r → ε ≤ |A rNom| * u i →
        κ ≤ zMax ∧ ε < 1 ∧ deletionRouteTransportError K κ ε ∈ Ico 0 ζ := by
  have hDen : ContinuousAt (fun t : ℝ ↦ 1 - t) 0 := by fun_prop
  have hInv : ContinuousAt (fun t : ℝ ↦ (1 - t)⁻¹) 0 :=
    hDen.inv₀ (by norm_num)
  have hRoot : ContinuousAt (fun t : ℝ ↦ 2 * Real.sqrt (Real.exp (K * t) - 1)) 0 := by fun_prop
  have hCont : ContinuousAt (fun t : ℝ ↦ deletionRouteTransportError K t t) 0 :=
    hRoot.add (hInv.sub hDen)
  have hLimit : Tendsto (fun t : ℝ ↦ deletionRouteTransportError K t t) (𝓝 0) (𝓝 0) := by
    simpa [deletionRouteTransportError] using hCont.tendsto
  have hSmall := (tendsto_order.1 hLimit).2 ζ hζ
  rw [Metric.eventually_nhds_iff] at hSmall
  obtain ⟨δ, hδ, hδSmall⟩ := hSmall
  let s := min (δ / 2) (min (zMax / 2) (1 / 2))
  have hs : 0 < s := lt_min (half_pos hδ) (lt_min (half_pos hzMax) (by norm_num))
  have hsδ : s < δ := (min_le_left _ _).trans_lt (by linarith)
  have hsZ : s ≤ zMax := (min_le_right _ _).trans ((min_le_left _ _).trans (by linarith))
  have hs₁ : s < 1 := (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (by norm_num))
  have hS : deletionRouteTransportError K s s < ζ := hδSmall (by rwa [Real.dist_0_eq_abs, abs_of_pos hs])
  unfold CondensateScalesEventually
  refine Filter.Eventually.of_forall fun _ ↦ ?_
  filter_upwards [eventually_gt_atTop (max 0 (2 * C / s))] with rNom hrNom
  have hrNom₀ : 0 < rNom := (le_max_left _ _).trans_lt hrNom
  have hRatio : C / rNom ≤ s / 2 := by
    apply (div_le_iff₀ hrNom₀).2
    have hMul := (div_lt_iff₀ hs).mp ((le_max_right _ _).trans_lt hrNom)
    linarith only [hMul]
  have hU : Tendsto (fun i ↦ |A rNom| * u i) F (𝓝 0) := by simpa using hu.const_mul (|A rNom|)
  filter_upwards [(tendsto_order.1 hU).2 (s / 28) (by positivity)] with i hU
  refine Filter.Eventually.of_forall fun _ r hr κ ε hκ hε hκUpper hεUpper ↦ ?_
  have hCr : C / r ≤ s / 2 := (div_le_div_of_nonneg_left hC hrNom₀ hr.1).trans hRatio
  have hκs : κ ≤ s := by linarith only [hκUpper, hCr, hU]
  have hεs : ε ≤ s := by linarith only [hεUpper, hU, hs]
  exact ⟨hκs.trans hsZ, hεs.trans_lt hs₁,
    deletionRouteTransportError_nonneg hK hκ hε (hεs.trans_lt hs₁),
    (deletionRouteTransportError_mono hK hκs hεs hs₁).trans_lt hS⟩

end
end BoseEinstein
