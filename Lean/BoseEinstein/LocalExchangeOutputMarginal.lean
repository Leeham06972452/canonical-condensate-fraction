import BoseEinstein.LocalExchangeOutputMarginalBasis
import BoseEinstein.LocalFockRestriction
import BoseEinstein.BoundedRealMultiplication

/-!
# Position law of the species partial trace

The marginal is a trace-class vector mixture. Its vectors are the
spectator-basis coefficients of the full wave, retaining their phase.
-/

namespace BoseEinstein

open Filter MeasureTheory
open scoped ComplexConjugate ENNReal InnerProductSpace

noncomputable section

variable {X Y I J : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

private def localExchangeSwap (f : Lp ℂ 2 (μ.prod ν)) : Lp ℂ 2 (ν.prod μ) :=
  Lp.compMeasurePreservingₗᵢ ℂ Prod.swap Measure.measurePreserving_swap f

private theorem localExchangeSwap_ae (f : Lp ℂ 2 (μ.prod ν)) :
    localExchangeSwap f =ᵐ[ν.prod μ] fun p ↦ f (p.2, p.1) :=
  Lp.coeFn_compMeasurePreserving f Measure.measurePreserving_swap

/-- The complex amplitude left after pairing against one spectator wave. -/
def localExchangeOutputColumn (f : Lp ℂ 2 (μ.prod ν)) (v : Lp ℂ 2 ν) : Lp ℂ 2 μ :=
  partialInnerProductL v (localExchangeSwap f)

theorem localExchangeOutputColumn_ae (f : Lp ℂ 2 (μ.prod ν)) (v : Lp ℂ 2 ν) :
    localExchangeOutputColumn f v =ᵐ[μ] fun x ↦ ∫ y, conj (v y) * f (x, y) ∂ν := by
  refine (partialInnerProductL_ae v (localExchangeSwap f)).trans ?_
  filter_upwards [Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae (localExchangeSwap_ae f))]
    with x hx
  unfold partialInnerProductAmplitude
  apply integral_congr_ae
  filter_upwards [hx] with y hy
  exact congrArg (conj (v y) * ·) hy

theorem inner_localExchangeOutputColumn (f : Lp ℂ 2 (μ.prod ν))
    (u : Lp ℂ 2 μ) (v : Lp ℂ 2 ν) :
    ⟪u, localExchangeOutputColumn f v⟫_ℂ = ⟪cutProductL2 u v, f⟫_ℂ := by
  rw [localExchangeOutputColumn, ← cutProductL2_partialInnerProductL]
  let swap : Lp ℂ 2 (μ.prod ν) →ₗᵢ[ℂ] Lp ℂ 2 (ν.prod μ) :=
    Lp.compMeasurePreservingₗᵢ ℂ Prod.swap
    (Measure.measurePreserving_swap (μ := ν) (ν := μ))
  change ⟪cutProductL2 v u, swap f⟫_ℂ = _
  have hTensor : cutProductL2 v u = swap (cutProductL2 u v) := by
    apply Lp.ext
    filter_upwards [cutProductL2_ae v u, localExchangeSwap_ae (cutProductL2 u v),
      Measure.measurePreserving_swap.quasiMeasurePreserving.ae (cutProductL2_ae u v)]
      with p hp hg hs
    change swap (cutProductL2 u v) p = _ at hg
    change cutProductL2 u v (p.2, p.1) = u p.2 * v p.1 at hs
    rw [hp, hg, hs, mul_comm]
  rw [hTensor, LinearIsometry.inner_map_map]

private theorem basis_hasSum_norm_sq {K H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (B : HilbertBasis K ℂ H) (f : H) :
    HasSum (fun k ↦ ‖⟪B k, f⟫_ℂ‖ ^ 2) (‖f‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map,
    HilbertBasis.repr_apply_apply] using
    lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (B.repr f)

set_option maxHeartbeats 700000 in
theorem hasSum_localExchangeOutputColumn_norm_sq [Countable I]
    (A : HilbertBasis I ℂ (Lp ℂ 2 μ)) (B : HilbertBasis J ℂ (Lp ℂ 2 ν))
    (f : Lp ℂ 2 (μ.prod ν)) :
    HasSum (fun j ↦ ‖localExchangeOutputColumn f (B j)‖ ^ 2) (‖f‖ ^ 2) := by
  let C := (localExchangeProductBasis A B).repr f
  have hWave (j : J) : occupationWaveSlice C j = A.repr (localExchangeOutputColumn f (B j)) := by
    apply Subtype.ext
    funext i
    simp only [C, occupationWaveSlice_apply, HilbertBasis.repr_apply_apply,
      localExchangeProductBasis_apply, inner_localExchangeOutputColumn]
  have h := hasSum_occupationWaveSliceWeight C
  rw [LinearIsometryEquiv.norm_map] at h
  refine h.congr_fun (fun j ↦ ?_)
  change _ = ‖occupationWaveSlice C j‖ ^ 2
  rw [hWave, LinearIsometryEquiv.norm_map]

/-- The output state as a norm-convergent sum of the spectator-column vector states. -/
def localExchangeOutputMarginal (B : HilbertBasis J ℂ (Lp ℂ 2 ν))
    (f : Lp ℂ 2 (μ.prod ν)) : LocalExpectation (Lp ℂ 2 μ) :=
  ∑' j, vectorExpectation (localExchangeOutputColumn f (B j))

private theorem summable_localExchangeOutputMarginal [Countable I]
    (A : HilbertBasis I ℂ (Lp ℂ 2 μ)) (B : HilbertBasis J ℂ (Lp ℂ 2 ν))
    (f : Lp ℂ 2 (μ.prod ν)) :
    Summable (fun j ↦ vectorExpectation (localExchangeOutputColumn f (B j))) :=
  Summable.of_norm_bounded (hasSum_localExchangeOutputColumn_norm_sq A B f).summable
    (fun _ ↦ norm_vectorExpectation_le _)

theorem localExchangeOutputMarginal_apply [Countable I]
    (A : HilbertBasis I ℂ (Lp ℂ 2 μ)) (B : HilbertBasis J ℂ (Lp ℂ 2 ν))
    (f : Lp ℂ 2 (μ.prod ν)) (M : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    localExchangeOutputMarginal B f M =
      ∑' j, ⟪localExchangeOutputColumn f (B j), M (localExchangeOutputColumn f (B j))⟫_ℂ := by
  exact (ContinuousLinearMap.apply ℂ ℂ M).map_tsum
    (summable_localExchangeOutputMarginal A B f)

theorem localExchangeOutputMarginal_id [Countable I]
    (A : HilbertBasis I ℂ (Lp ℂ 2 μ)) (B : HilbertBasis J ℂ (Lp ℂ 2 ν))
    (f : Lp ℂ 2 (μ.prod ν)) :
    localExchangeOutputMarginal B f (ContinuousLinearMap.id ℂ (Lp ℂ 2 μ)) =
      ((‖f‖ ^ 2 : ℝ) : ℂ) := by
  rw [localExchangeOutputMarginal_apply A]
  have h := (hasSum_localExchangeOutputColumn_norm_sq A B f).mapL Complex.ofRealCLM
  refine (tsum_congr (fun j ↦ ?_)).trans h.tsum_eq
  exact (inner_self_eq_norm_sq_to_K (localExchangeOutputColumn f (B j))).trans
    (Complex.ofReal_pow _ _).symm

theorem localExchangeOutputMarginal_traceClass [Countable I]
    (A : HilbertBasis I ℂ (Lp ℂ 2 μ)) (B : HilbertBasis J ℂ (Lp ℂ 2 ν))
    (f : Lp ℂ 2 (μ.prod ν)) :
    localExchangeOutputMarginal B f ∈ localTraceClassSubspace := by
  change localExchangeOutputMarginal B f ∈ closure
    (Submodule.span ℂ (Set.range (vectorExpectation (H := Lp ℂ 2 μ))))
  refine mem_closure_of_tendsto (summable_localExchangeOutputMarginal A B f).hasSum
    (Eventually.of_forall (fun s ↦ ?_))
  exact Submodule.sum_mem _ (fun j _ ↦ Submodule.subset_span (Set.mem_range_self _))

/-- Partial trace of a product wave: every bounded local observable is
evaluated by acting on the first factor of the joint state. -/
theorem localExchangeOutputMarginal_eq_joint [Countable I]
    (A : HilbertBasis I ℂ (Lp ℂ 2 μ)) (B : HilbertBasis J ℂ (Lp ℂ 2 ν))
    (f : Lp ℂ 2 (μ.prod ν)) (M : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    localExchangeOutputMarginal B f M =
      vectorExpectation ((localExchangeProductBasis A B).repr f)
        (occupationObservableLift
          (A.repr.toContinuousLinearEquiv.toContinuousLinearMap.comp
            (M.comp A.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap))) := by
  rw [← occupationReducedExpectation_eq_joint, occupationReducedExpectation_apply,
    localExchangeOutputMarginal_apply A]
  apply tsum_congr
  intro j
  have hWave : occupationWaveSlice ((localExchangeProductBasis A B).repr f) j =
      A.repr (localExchangeOutputColumn f (B j)) := by
    apply Subtype.ext
    funext i
    simp only [occupationWaveSlice_apply, HilbertBasis.repr_apply_apply,
      localExchangeProductBasis_apply, inner_localExchangeOutputColumn]
  rw [hWave]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.symm_apply_apply,
    LinearIsometryEquiv.inner_map_map]

/-- Partial trace on bounded expectations, using product coordinates and
their local observable lift. This applies also to a mixed joint state. -/
def localExchangePartialTrace [Countable I]
    (A : HilbertBasis I ℂ (Lp ℂ 2 μ)) (B : HilbertBasis J ℂ (Lp ℂ 2 ν)) :
    LocalExpectation (Lp ℂ 2 (μ.prod ν)) →L[ℂ] LocalExpectation (Lp ℂ 2 μ) :=
  (liftLocalExpectation A.repr.toContinuousLinearEquiv.toContinuousLinearMap).comp
    (restrictOccupationExpectation.comp
      (liftLocalExpectation
        (localExchangeProductBasis A B).repr.symm.toContinuousLinearEquiv.toContinuousLinearMap))

private theorem localExchangeAdjoint_isometry {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (e : H ≃ₗᵢ[ℂ] K) :
    e.toContinuousLinearEquiv.toContinuousLinearMap.adjoint =
      e.symm.toContinuousLinearEquiv.toContinuousLinearMap :=
  e.adjoint_eq_symm

@[simp] theorem localExchangePartialTrace_vector [Countable I]
    (A : HilbertBasis I ℂ (Lp ℂ 2 μ)) (B : HilbertBasis J ℂ (Lp ℂ 2 ν))
    (f : Lp ℂ 2 (μ.prod ν)) :
    localExchangePartialTrace A B (vectorExpectation f) = localExchangeOutputMarginal B f := by
  apply ContinuousLinearMap.ext
  intro M
  rw [localExchangeOutputMarginal_eq_joint A B f M]
  change vectorExpectation f (compressLocalObservable
    (localExchangeProductBasis A B).repr.symm.toContinuousLinearEquiv.toContinuousLinearMap
    (occupationObservableLift (compressLocalObservable
      A.repr.toContinuousLinearEquiv.toContinuousLinearMap M))) = _
  simp only [compressLocalObservable_apply, localExchangeAdjoint_isometry,
    LinearIsometryEquiv.symm_symm, vectorExpectation_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  rw [← (localExchangeProductBasis A B).repr.inner_map_map f,
    LinearIsometryEquiv.apply_symm_apply]

/-- The partial trace of a spectral mixture is the mixture of the
partial traces of its constituent unit waves. -/
theorem localExchangePartialTrace_mixed_apply {Ω : Type*} [Countable I]
    (A : HilbertBasis I ℂ (Lp ℂ 2 μ)) (B : HilbertBasis J ℂ (Lp ℂ 2 ν))
    (p : Ω → ℝ) (f : Ω → Lp ℂ 2 (μ.prod ν))
    (hp : ∀ a, 0 ≤ p a) (hP : Summable p) (hf : ∀ a, ‖f a‖ ≤ 1)
    (M : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    localExchangePartialTrace A B (mixedLocalExpectation p f) M =
      ∑' a, (p a : ℂ) * localExchangeOutputMarginal B (f a) M := by
  change mixedLocalExpectation p f _ = _
  rw [mixedLocalExpectation_apply p f hp hP hf]
  apply tsum_congr
  intro a
  apply congrArg ((p a : ℂ) * ·)
  exact congrArg (fun ω : LocalExpectation (Lp ℂ 2 μ) ↦ ω M)
    (localExchangePartialTrace_vector A B (f a))

end
end BoseEinstein

