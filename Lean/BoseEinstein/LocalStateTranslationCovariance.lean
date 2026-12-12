import BoseEinstein.LocalStateTranslationSpectrum
import BoseEinstein.BoundedRealMultiplication
import BoseEinstein.TraceFromEigen
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Extending translation invariance to local quadratic form expectations
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

noncomputable section

private theorem continuous_weighted_covariance {I H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (w : I → ℝ) (u : I → H) (hw : ∀ i, 0 ≤ w i)
    (hs : Summable (fun i ↦ w i * ‖u i‖ ^ 2)) :
    Continuous (fun x : H ↦ ∑' i, w i * ‖⟪x, u i⟫_ℂ‖ ^ 2) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hd := hs.mul_right ((‖x‖ + 1) ^ 2)
  apply tendsto_tsum_of_dominated_convergence hd
  · intro i
    exact (continuous_const.mul ((continuous_id.inner continuous_const).norm.pow 2)).continuousAt
  · filter_upwards [(continuous_norm.tendsto x).eventually (gt_mem_nhds (lt_add_one ‖x‖))] with y hy i
    have hb : ‖⟪y, u i⟫_ℂ‖ ≤ ‖u i‖ * (‖x‖ + 1) :=
      (norm_inner_le_norm _ _).trans ((mul_comm ‖y‖ ‖u i‖).le.trans
        (mul_le_mul_of_nonneg_left hy.le (norm_nonneg _)))
    rw [Real.norm_of_nonneg (mul_nonneg (hw i) (sq_nonneg _)), mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb 2) (hw i)

private theorem denseRange_adjoint_of_injective {E H : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (W : E →L[ℂ] H) (hW : Function.Injective W) :
    DenseRange W.adjoint := by
  have hKer : W.ker = ⊥ := LinearMap.ker_eq_bot.mpr hW
  have hOrth := W.adjoint.orthogonal_range
  rw [ContinuousLinearMap.adjoint_adjoint, hKer] at hOrth
  have hTop : W.adjoint.range.topologicalClosure = ⊤ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, hOrth, Submodule.bot_orthogonal_eq_top]
  intro x
  change x ∈ (W.adjoint.range.topologicalClosure : Set E)
  rw [hTop]
  trivial

private theorem weighted_covariance_eq_of_embedding {I E H : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (W : E →L[ℂ] H) (hW : Function.Injective W)
    (w : I → ℝ) (u u' : I → E) (hw : ∀ i, 0 ≤ w i)
    (hs : Summable (fun i ↦ w i * ‖u i‖ ^ 2)) (hs' : Summable (fun i ↦ w i * ‖u' i‖ ^ 2))
    (h : ∀ z : H, (∑' i, w i * ‖⟪z, W (u' i)⟫_ℂ‖ ^ 2) =
      ∑' i, w i * ‖⟪z, W (u i)⟫_ℂ‖ ^ 2) (z : E) :
    (∑' i, w i * ‖⟪z, u' i⟫_ℂ‖ ^ 2) = ∑' i, w i * ‖⟪z, u i⟫_ℂ‖ ^ 2 := by
  let A (x : E) := ∑' i, w i * ‖⟪x, u' i⟫_ℂ‖ ^ 2
  let B (x : E) := ∑' i, w i * ‖⟪x, u i⟫_ℂ‖ ^ 2
  have hClosed : IsClosed {x | A x = B x} := isClosed_eq
    (continuous_weighted_covariance w u' hw hs') (continuous_weighted_covariance w u hw hs)
  have hSubset : range W.adjoint ⊆ {x | A x = B x} := by
    rintro _ ⟨x, rfl⟩
    simpa only [mem_ofPred_eq, A, B, ContinuousLinearMap.adjoint_inner_left] using h x
  exact closure_minimal hSubset hClosed (denseRange_adjoint_of_injective W hW z)

private theorem weighted_norm_image_eq_of_covariance {I J E K : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (B : HilbertBasis J ℂ K) (A : E →L[ℂ] K)
    (w : I → ℝ) (u u' : I → E) (hw : ∀ i, 0 ≤ w i)
    (hs : Summable (fun i ↦ w i * ‖u i‖ ^ 2)) (hs' : Summable (fun i ↦ w i * ‖u' i‖ ^ 2))
    (h : ∀ z : E, (∑' i, w i * ‖⟪z, u' i⟫_ℂ‖ ^ 2) = ∑' i, w i * ‖⟪z, u i⟫_ℂ‖ ^ 2) :
    (∑' i, w i * ‖A (u' i)‖ ^ 2) = ∑' i, w i * ‖A (u i)‖ ^ 2 := by
  have hSum (U : I → E) (hU : Summable (fun i ↦ w i * ‖U i‖ ^ 2)) (R : E →L[ℂ] K) :
      Summable (fun i ↦ w i * ‖R (U i)‖ ^ 2) := by
    refine (hU.mul_left (‖R‖ ^ 2)).of_nonneg_of_le (fun i ↦ mul_nonneg (hw i) (sq_nonneg _)) (fun i ↦ ?_)
    rw [mul_left_comm, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (R.le_opNorm _) 2) (hw i)
  have hRow (U : I → E) (hU : Summable (fun i ↦ w i * ‖U i‖ ^ 2)) (x : E) :
      Summable (fun i ↦ w i * ‖⟪x, U i⟫_ℂ‖ ^ 2) := by
    refine (hU.mul_left (‖x‖ ^ 2)).of_nonneg_of_le (fun i ↦ mul_nonneg (hw i) (sq_nonneg _)) (fun i ↦ ?_)
    rw [mul_left_comm, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2) (hw i)
  have hDecompose (U : I → E) (hU : Summable (fun i ↦ w i * ‖U i‖ ^ 2)) :
      ENNReal.ofReal (∑' i, w i * ‖A (U i)‖ ^ 2) =
        ∑' j, ENNReal.ofReal (∑' i, w i * ‖⟪A.adjoint (B j), U i⟫_ℂ‖ ^ 2) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun i ↦ mul_nonneg (hw i) (sq_nonneg _)) (hSum U hU A)]
    simp_rw [ENNReal.ofReal_tsum_of_nonneg (fun i ↦ mul_nonneg (hw i) (sq_nonneg _)) (hRow U hU _)]
    rw [ENNReal.tsum_comm]
    refine tsum_congr (fun i ↦ ?_)
    simp_rw [ContinuousLinearMap.adjoint_inner_left, ENNReal.ofReal_mul (hw i)]
    rw [ENNReal.tsum_mul_left, tsum_ofReal_norm_sq_inner_basis B]
  have hEq := (hDecompose u' hs').trans ((tsum_congr fun j ↦ congrArg ENNReal.ofReal (h (A.adjoint (B j)))).trans
    (hDecompose u hs).symm)
  exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg (fun i ↦ mul_nonneg (hw i) (sq_nonneg _)))
    (tsum_nonneg (fun i ↦ mul_nonneg (hw i) (sq_nonneg _)))).mp hEq

variable {b : Box} {v : Interaction}

private def translatedFormState (z : Torus b.side) (u : hilbertFormDomain b v) : hilbertFormDomain b v :=
  ⟨(hilbertJetEquiv b).symm (cuttingTranslationJet b z (hilbertJetEquiv b u.val)),
    (mem_hilbertFormDomain b v _).2 (by
      rw [ContinuousLinearEquiv.apply_symm_apply]
      exact cuttingTranslationJet_mem_formDomain b v z ((mem_hilbertFormDomain b v _).1 u.property))⟩

private theorem translatedFormState_jet (z : Torus b.side) (u : hilbertFormDomain b v) :
    hilbertJetEquiv b (translatedFormState z u).val = cuttingTranslationJet b z (hilbertJetEquiv b u.val) :=
  (hilbertJetEquiv b).apply_symm_apply _

private theorem translatedFormState_norm_sq (z : Torus b.side) (u : hilbertFormDomain b v) :
    ‖translatedFormState z u‖ ^ 2 = ‖u‖ ^ 2 := by
  change ‖(translatedFormState z u).val‖ ^ 2 = ‖u.val‖ ^ 2
  rw [hilbertJet_norm_sq, hilbertJet_norm_sq, translatedFormState_jet]
  change ‖cuttingTranslationL2 b z (hilbertJetEquiv b u.val).1‖ ^ 2 +
    ∑ p : Direction b, ‖cuttingTranslationL2 b z ((hilbertJetEquiv b u.val).2 p)‖ ^ 2 = _
  simp only [LinearIsometry.norm_map]

private def waveProjection (b : Box) (v : Interaction) : hilbertFormDomain b v →L[ℂ] ConfigurationL2 b :=
  (ContinuousLinearMap.fst ℂ _ _).comp ((hilbertJetEquiv b).toContinuousLinearMap.comp
    (hilbertFormDomain b v).subtypeL)

private def derivativeProjection (b : Box) (v : Interaction) (p : Direction b) :
    hilbertFormDomain b v →L[ℂ] ConfigurationL2 b :=
  ((ContinuousLinearMap.proj p).comp (ContinuousLinearMap.snd ℂ _ _)).comp
    ((hilbertJetEquiv b).toContinuousLinearMap.comp (hilbertFormDomain b v).subtypeL)

/-- Invariance of the physical density matrix tested on rank-one position-Hilbert-space
projectors. The vectors defining the projectors need only be square integrable. -/
def SectorSpectralTrial.translationInvariantWaveCovariance (s : SectorSpectralTrial b v) : Prop :=
  ∀ (z : Torus b.side) (a : ConfigurationL2 b),
    (∑' i, s.weight i * ‖⟪a, cuttingTranslationL2 b z (formEmbedding b v (s.state i)).val⟫_ℂ‖ ^ 2) =
      ∑' i, s.weight i * ‖⟪a, (formEmbedding b v (s.state i)).val⟫_ℂ‖ ^ 2

private theorem spectralSpatialStationary_of_waveCovariance (s : SectorSpectralTrial b v)
    (h : s.translationInvariantWaveCovariance) (A : hilbertFormDomain b v →L[ℂ] ConfigurationL2 b)
    (hA : ∀ z u, A (translatedFormState z u) = cuttingTranslationL2 b z (A u)) :
    spectralSpatialStationary s.weight (A ∘ s.state) (localStateConfigurationShift b) := by
  intro z f hf hf₀ hfBound
  obtain ⟨M, hM⟩ := hfBound
  let ψ := A ∘ s.state
  let u' := translatedFormState (-z) ∘ s.state
  let W := waveProjection b v
  have hW : Function.Injective W := fun u w he ↦ formEmbedding_injective b v (Subtype.ext he)
  have hNorm (i : s.Index) : ‖(hilbertJetEquiv b (s.state i).val).1‖ = 1 :=
    s.orthonormal_state.norm_eq_one i
  have hS : Summable (fun i ↦ s.weight i * ‖s.state i‖ ^ 2) := by
    refine (s.weight_sum.summable.add s.energy_summable).of_nonneg_of_le
      (fun i ↦ mul_nonneg (s.weight_nonneg i) (sq_nonneg _)) (fun i ↦ ?_)
    change s.weight i * ‖(s.state i).val‖ ^ 2 ≤ s.weight i + s.weight i * _
    rw [hilbertJet_norm_sq, hNorm, one_pow, mul_add, mul_one]
    exact add_le_add_right (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (integral_nonneg (fun X ↦ mul_nonneg (v.pairEnergy_nonneg b X) (sq_nonneg _))))
      (s.weight_nonneg i)) _
  have hS' : Summable (fun i ↦ s.weight i * ‖u' i‖ ^ 2) := by
    simpa only [u', Function.comp_apply, translatedFormState_norm_sq] using hS
  have hTrans i : W (u' i) = cuttingTranslationL2 b (-z) (formEmbedding b v (s.state i)).val :=
    congrArg Prod.fst (translatedFormState_jet (-z) (s.state i))
  have hCov (a : ConfigurationL2 b) : (∑' i, s.weight i * ‖⟪a, W (u' i)⟫_ℂ‖ ^ 2) =
      ∑' i, s.weight i * ‖⟪a, W (s.state i)⟫_ℂ‖ ^ 2 := by
    simp_rw [hTrans]
    exact h (-z) a
  let g (X : Configuration b) := Real.sqrt (f X)
  have hg : MemLp (fun X ↦ (g X : ℂ)) ∞ (volume : Measure (Configuration b)) := by
    refine memLp_top_of_bound
      (Complex.continuous_ofReal.measurable.comp (Real.continuous_sqrt.measurable.comp hf)).aestronglyMeasurable
      (Real.sqrt M) (Eventually.of_forall (fun X ↦ ?_))
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (hM X)
  let R := (boundedRealMultiplication g hg).comp A
  have hTest (u : hilbertFormDomain b v) : ‖R u‖ ^ 2 = ∫ X, f X * ‖A u X‖ ^ 2 := by
    change ‖boundedRealMultiplication g hg (A u)‖ ^ 2 = _
    rw [norm_sq_boundedRealMultiplication_eq_integral]
    apply integral_congr_ae
    exact Eventually.of_forall (fun X ↦ by
      change g X ^ 2 * ‖A u X‖ ^ 2 = f X * ‖A u X‖ ^ 2
      rw [show g X ^ 2 = f X from Real.sq_sqrt (hf₀ X)])
  have hShift (i : s.Index) : ‖R (u' i)‖ ^ 2 =
      ∫ X, f (localStateConfigurationShift b z X) * ‖ψ i X‖ ^ 2 := by
    rw [hTest, show A (u' i) = cuttingTranslationL2 b (-z) (ψ i) from hA (-z) (s.state i)]
    let _ := configurationVolume_isAddHaarMeasure b
    calc
      _ = ∫ X, f (localStateConfigurationShift b z (localStateConfigurationShift b (-z) X)) *
          ‖ψ i (localStateConfigurationShift b (-z) X)‖ ^ 2 := by
        apply integral_congr_ae
        filter_upwards [cuttingTranslationL2_ae b (-z) (ψ i)] with X hX
        change cuttingTranslationL2 b (-z) (ψ i) X = ψ i (localStateConfigurationShift b (-z) X) at hX
        have hCancel : localStateConfigurationShift b z (localStateConfigurationShift b (-z) X) = X := by
          funext j
          change X j + -z + z = X j
          simp [add_assoc]
        rw [hX, hCancel]
      _ = _ := integral_add_right_eq_self
        (fun X : Configuration b ↦ f (localStateConfigurationShift b z X) * ‖ψ i X‖ ^ 2)
        (fun _ : Fin b.particles ↦ -z)
  have hEq := weighted_norm_image_eq_of_covariance (configurationFourierBasis b) R s.weight s.state u'
    s.weight_nonneg hS hS' (weighted_covariance_eq_of_embedding W hW s.weight s.state u'
      s.weight_nonneg hS hS' hCov)
  simpa only [hShift, hTest, ψ, Function.comp_apply] using hEq

/-- Invariance on the wave Hilbert space implies spatial stationarity of both wave and gradient
expectations of a finite-energy spectral trial. -/
theorem SectorSpectralTrial.translationInvariantSpatialMeans_of_waveCovariance (s : SectorSpectralTrial b v)
    (h : s.translationInvariantWaveCovariance) : s.translationInvariantSpatialMeans := by
  refine ⟨spectralSpatialStationary_of_waveCovariance s h (waveProjection b v) (fun z u ↦ ?_),
    fun p ↦ spectralSpatialStationary_of_waveCovariance s h (derivativeProjection b v p) (fun z u ↦ ?_)⟩
  · exact congrArg Prod.fst (translatedFormState_jet z u)
  · exact congrArg (fun u : Jet b ↦ u.2 p) (translatedFormState_jet z u)

/-- Translation invariance on each occupied wave sector suffices for both local Fock identities. -/
theorem FockSpectralTrial.translationInvariantSpatialMeans_of_waveCovariance {L : SideLength}
    (s : FockSpectralTrial L v) (h : ∀ n hn, (s.sector n hn).translationInvariantWaveCovariance) :
    s.translationInvariantSpatialMeans :=
  fun n hn ↦ (s.sector n hn).translationInvariantSpatialMeans_of_waveCovariance (h n hn)

end
end BoseEinstein
