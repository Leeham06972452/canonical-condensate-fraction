import BoseEinstein.CuttingProductL2
import BoseEinstein.RootPartialInnerProduct
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

/-!
# Product coordinates for output marginals

A species wave is represented in a product of the two configuration
Hilbert spaces. The product basis connects the occupation-coordinate
partial trace to integration in the spectator species.
-/

namespace BoseEinstein

open Filter MeasureTheory
open scoped ComplexConjugate ENNReal InnerProductSpace

noncomputable section

variable {X Y I J : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem cutProductL2_partialInnerProductL (u : Lp ℂ 2 μ) (v : Lp ℂ 2 ν)
    (f : Lp ℂ 2 (μ.prod ν)) :
    ⟪cutProductL2 u v, f⟫_ℂ = ⟪v, partialInnerProductL u f⟫_ℂ := by
  have hf := Lp.memLp f
  have h := cutProductCoefficient_eq_inner hf u v
  rw [Lp.toLp_coeFn] at h
  rw [← h, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [partialInnerProductL_ae u f] with y hy
  simp only [cutProductCoefficient, cutSliceCoefficient, RCLike.inner_apply] at *
  rw [hy]
  exact mul_comm _ _

omit [MeasurableSpace Y] [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
private theorem lpSlice_inner {f : X × Y → ℂ} {y : Y}
    (h : MemLp (fun x ↦ f (x, y)) 2 μ) (v : Lp ℂ 2 μ) :
    ⟪v, h.toLp (fun x ↦ f (x, y))⟫_ℂ = cutSliceCoefficient μ f v y := by
  rw [L2.inner_def, cutSliceCoefficient]
  apply integral_congr_ae
  filter_upwards [h.coeFn_toLp] with x hx
  rw [RCLike.inner_apply, hx, mul_comm]

set_option maxHeartbeats 600000 in
private theorem productOrthogonal_eq_zero [Countable I]
    (A : HilbertBasis I ℂ (Lp ℂ 2 μ)) (B : HilbertBasis J ℂ (Lp ℂ 2 ν))
    (f : Lp ℂ 2 (μ.prod ν)) (h : ∀ i j, ⟪cutProductL2 (A i) (B j), f⟫_ℂ = 0) :
    f = 0 := by
  have hPair (i : I) : partialInnerProductL (A i) f = 0 := by
    apply B.repr.injective
    apply Subtype.ext
    funext j
    rw [map_zero, lp.coeFn_zero, Pi.zero_apply, HilbertBasis.repr_apply_apply,
      ← cutProductL2_partialInnerProductL]
    exact h i j
  have hCut (i : I) : ∀ᵐ y ∂ν, cutSliceCoefficient μ f (A i) y = 0 := by
    have hAE := partialInnerProductL_ae (A i) f
    rw [hPair i] at hAE
    exact hAE.symm.trans (Lp.coeFn_zero _ _ _)
  have hAE : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, f (x, y) = 0 := by
    have hI := (Lp.memLp f).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
    filter_upwards [hI.prod_left_ae, ae_all_iff.2 hCut] with y hIy hc
    have hy : MemLp (fun x ↦ f (x, y)) 2 μ :=
      (memLp_two_iff_integrable_sq_norm ((Lp.stronglyMeasurable f).measurable.comp
        measurable_prodMk_right).aestronglyMeasurable).2 hIy
    have hSlice : hy.toLp (fun x ↦ f (x, y)) = 0 := by
      apply A.repr.injective
      apply Subtype.ext
      funext i
      rw [map_zero, lp.coeFn_zero, Pi.zero_apply, HilbertBasis.repr_apply_apply,
        lpSlice_inner]
      exact hc i
    have hRep := hy.coeFn_toLp
    rw [hSlice] at hRep
    exact hRep.symm.trans (Lp.coeFn_zero _ _ _)
  apply Lp.ext
  have hMeas : Measurable (fun p : Y × X ↦ f (p.2, p.1)) :=
    (Lp.stronglyMeasurable f).measurable.comp measurable_swap
  have hz : ∀ᵐ p ∂ν.prod μ, f (p.2, p.1) = 0 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hMeas measurable_const)).2 hAE
  have hSwap : MeasurePreserving Prod.swap (μ.prod ν) (ν.prod μ) :=
    Measure.measurePreserving_swap
  filter_upwards [hSwap.quasiMeasurePreserving.ae hz, Lp.coeFn_zero ℂ 2 (μ.prod ν)] with p hp hp0
  exact hp.trans hp0.symm

private theorem productOrthogonalComplement_eq_bot [Countable I]
    (A : HilbertBasis I ℂ (Lp ℂ 2 μ)) (B : HilbertBasis J ℂ (Lp ℂ 2 ν)) :
    (Submodule.span ℂ (Set.range (fun q : I × J ↦ cutProductL2 (A q.1) (B q.2))))ᗮ = ⊥ := by
  apply (Submodule.eq_bot_iff _).2
  intro f hf
  apply productOrthogonal_eq_zero A B f
  intro i j
  exact ((Submodule.span ℂ (Set.range (fun q : I × J ↦ cutProductL2 (A q.1) (B q.2)))).mem_orthogonal f).1 hf _
    (Submodule.subset_span (Set.mem_range_self (i, j)))

/-- The product of configuration-space bases, with the living species first. -/
def localExchangeProductBasis [Countable I]
    (A : HilbertBasis I ℂ (Lp ℂ 2 μ)) (B : HilbertBasis J ℂ (Lp ℂ 2 ν)) :
    HilbertBasis (I × J) ℂ (Lp ℂ 2 (μ.prod ν)) :=
  HilbertBasis.mkOfOrthogonalEqBot
    (orthonormal_cutProductL2 A.orthonormal B.orthonormal)
    (productOrthogonalComplement_eq_bot A B)

@[simp] theorem localExchangeProductBasis_apply [Countable I]
    (A : HilbertBasis I ℂ (Lp ℂ 2 μ)) (B : HilbertBasis J ℂ (Lp ℂ 2 ν)) (q : I × J) :
    localExchangeProductBasis A B q = cutProductL2 (A q.1) (B q.2) := by
  rw [localExchangeProductBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]

end
end BoseEinstein

