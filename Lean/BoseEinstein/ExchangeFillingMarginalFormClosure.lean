import BoseEinstein.LocalExchangeOutputMarginalTests

/-! Passing the actual exchange marginal energy and hard-core support to an L² limit. -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology
noncomputable section

section Product

variable {X Y I J K : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

private theorem localExchangeOutputMarginal_rankOne_eq_norm [Countable I]
    (A : HilbertBasis I ℂ (Lp ℂ 2 μ)) (B : HilbertBasis J ℂ (Lp ℂ 2 ν))
    (u : Lp ℂ 2 μ) (f : Lp ℂ 2 (μ.prod ν)) :
    (localExchangeOutputMarginal B f (localExchangeRankOne u)).re = ‖partialInnerProductL u f‖ ^ 2 := by
  rw [localExchangeOutputMarginal_rankOne A]
  have h := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (B.repr (partialInnerProductL u f))
  rw [B.repr.norm_map] at h
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, HilbertBasis.repr_apply_apply,
    cutProductL2_partialInnerProductL] using h.tsum_eq

/-- Positive spectral energy bounds for actual output marginals pass
through norm convergence of the joint waves. The bound uses the limiting
budget and includes every spectral mode. -/
theorem exists_hasSum_localExchangeOutputMarginal_energy_of_tendsto [Countable I]
    (A : HilbertBasis I ℂ (Lp ℂ 2 μ)) (B : HilbertBasis J ℂ (Lp ℂ 2 ν))
    (P : K → Lp ℂ 2 μ) (E : K → ℝ) (hE : ∀ k, 0 ≤ E k)
    (f : ℕ → Lp ℂ 2 (μ.prod ν)) (g : Lp ℂ 2 (μ.prod ν))
    (hf : Tendsto f atTop (𝓝 g)) {b : ℕ → ℝ} {B₀ : ℝ} (hb : Tendsto b atTop (𝓝 B₀))
    (hApprox : ∀ n, ∃ C, HasSum (fun k ↦ E k *
      (localExchangeOutputMarginal B (f n) (localExchangeRankOne (P k))).re) C ∧ C ≤ b n) :
    ∃ C, HasSum (fun k ↦ E k * (localExchangeOutputMarginal B g (localExchangeRankOne (P k))).re) C ∧
      C ≤ B₀ := by
  let Q (u : Lp ℂ 2 (μ.prod ν)) (k : K) := E k * ‖partialInnerProductL (P k) u‖ ^ 2
  have hQ (u : Lp ℂ 2 (μ.prod ν)) (k : K) :
      Q u k = E k * (localExchangeOutputMarginal B u (localExchangeRankOne (P k))).re := by
    unfold Q
    rw [localExchangeOutputMarginal_rankOne_eq_norm A]
  have hPos (u : Lp ℂ 2 (μ.prod ν)) (k : K) : 0 ≤ Q u k := mul_nonneg (hE k) (sq_nonneg _)
  have hFin (s : Finset K) : (∑ k ∈ s, Q g k) ≤ B₀ := by
    have hCont (k : K) : Continuous (fun u : Lp ℂ 2 (μ.prod ν) ↦ Q u k) :=
      continuous_const.mul ((partialInnerProductL (P k)).continuous.norm.pow 2)
    apply le_of_tendsto_of_tendsto' (((continuous_finsetSum s (fun k _ ↦ hCont k)).tendsto g).comp hf) hb
    intro n
    obtain ⟨C, hC, hbound⟩ := hApprox n
    simp_rw [← hQ] at hC
    exact (hC.summable.sum_le_tsum s (fun k _ ↦ hPos (f n) k)).trans (hC.tsum_eq.le.trans hbound)
  have hS := summable_of_sum_le (hPos g) hFin
  exact ⟨∑' k, Q g k, hS.hasSum.congr_fun (fun k ↦ (hQ g k).symm), hS.tsum_le_of_sum_le hFin⟩

end Product

section Support

variable {Z : Type*} [MeasurableSpace Z] {ν : Measure Z}

/-- A fixed measurable exclusion region persists under L² convergence. -/
theorem ae_eq_zero_of_tendsto_exchangeFilling_on_measurableSet
    {s : Set Z} (hs : MeasurableSet s) {f : ℕ → Lp ℂ 2 ν} {g : Lp ℂ 2 ν}
    (hf : Tendsto f atTop (𝓝 g)) (hZero : ∀ n, ∀ᵐ z ∂ν, z ∈ s → f n z = 0) :
    ∀ᵐ z ∂ν, z ∈ s → g z = 0 := by
  let a : Z → ℂ := s.indicator (fun _ ↦ 1)
  have ha : MemLp a ∞ ν := memLp_top_of_bound (measurable_const.indicator hs).aestronglyMeasurable 1
    (Eventually.of_forall fun z ↦ by by_cases hz : z ∈ s <;> simp [a, hz])
  let P : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν := (ContinuousLinearMap.mul ℂ ℂ).holderL ν ∞ 2 2 (ha.toLp a)
  have hP (u : Lp ℂ 2 ν) : P u =ᵐ[ν] fun z ↦ a z * u z := by
    refine ((ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) (ha.toLp a) u).trans ?_
    filter_upwards [ha.coeFn_toLp] with z hz
    change (ha.toLp a) z * u z = a z * u z
    rw [hz]
  have hPf (n : ℕ) : P (f n) = 0 := by
    apply Lp.ext
    filter_upwards [hP (f n), hZero n, Lp.coeFn_zero ℂ 2 ν] with z h₁ h₂ h₃
    change P (f n) z = (0 : Lp ℂ 2 ν) z
    rw [h₁, h₃]
    by_cases hz : z ∈ s <;> simp [a, hz, h₂]
  have hConst : Tendsto (fun _ : ℕ ↦ (0 : Lp ℂ 2 ν)) atTop (𝓝 0) := tendsto_const_nhds
  have hZeroLimit : Tendsto (fun n ↦ P (f n)) atTop (𝓝 0) := hConst.congr fun n ↦ (hPf n).symm
  have hPg : P g = 0 := tendsto_nhds_unique ((P.continuous.tendsto g).comp hf) hZeroLimit
  filter_upwards [hP g, Lp.coeFn_zero ℂ 2 ν] with z hz h₀ hMem
  rwa [hPg, h₀, show a z = 1 by simp [a, hMem], one_mul, eq_comm] at hz

end Support

/-- Bosonic symmetry of the physical spectator columns persists under
L² convergence of the joint wave. -/
theorem isBosonic_localExchangeOutputColumn_of_tendsto {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} [IsFiniteMeasure ν] (b : Box) (v : Lp ℂ 2 ν)
    {f : ℕ → Lp ℂ 2 ((volume : Measure (Configuration b)).prod ν)}
    {g : Lp ℂ 2 ((volume : Measure (Configuration b)).prod ν)} (hf : Tendsto f atTop (𝓝 g))
    (hSym : ∀ n, IsBosonic b (localExchangeOutputColumn (f n) v)) :
    IsBosonic b (localExchangeOutputColumn g v) := by
  let μ := (volume : Measure (Configuration b))
  let S : Lp ℂ 2 (μ.prod ν) →ₗᵢ[ℂ] Lp ℂ 2 (ν.prod μ) :=
    Lp.compMeasurePreservingₗᵢ ℂ Prod.swap Measure.measurePreserving_swap
  have hC : Continuous (fun w : Lp ℂ 2 (μ.prod ν) ↦ localExchangeOutputColumn w v) :=
    (partialInnerProductL v).continuous.comp S.continuous
  have hMem := (isClosed_bosonicSubmodule b).mem_of_tendsto ((hC.tendsto g).comp hf)
    (Eventually.of_forall fun n ↦ (mem_bosonicSubmodule b _).2 (hSym n))
  exact (mem_bosonicSubmodule b _).1 hMem

end
end BoseEinstein
