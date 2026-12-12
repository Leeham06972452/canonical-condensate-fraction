import BoseEinstein.CanonicalMarkedColdSmearedTrace
import BoseEinstein.CanonicalMarkedColdArcRemoval

/-! # The normalized affine bound for finitely many removed short arcs -/

namespace BoseEinstein

open MeasureTheory Filter Set
open OAI.HardSphere
open scoped ComplexConjugate ENNReal InnerProductSpace

open private splitLoopEndpoints_joinConfiguration from BoseEinstein.MarkedBufferWavePairing
open private summable_coldDiagonalTraceTerm from BoseEinstein.CanonicalMarkedColdSpectralInterpolation

open private smearedArcWave measurable_smearedArcWave norm_smearedArcWave_le
  from BoseEinstein.CanonicalMarkedColdSmearedTrace

noncomputable section

/-- Rank-one test of the positive physical finite-product removal kernel. -/
def coldRemovedArcSmearedProductIntegral (b : Box) (m k : ℕ) (a : {a : ℝ // 0 < a})
    (s rest : ℝ) (g₀ : Fin k → Torus b.side → ℂ) : ℂ :=
  ∫ p : LabelledEndpoints (b.withParticles k),
    ((canonicalColdRemovedArcKernel b m k a s rest p).toReal : ℂ) *
      (smearedArcWave b k g₀ p.2 * conj (smearedArcWave b k g₀ p.1)) ∂EndpointVolume (b.withParticles k)

set_option maxHeartbeats 1600000 in
/-- The actual removed arc tested by a product of rank-one kernels is
the full-sector endpoint trace with the bath weight on its paired
coordinates. -/
theorem coldRemovedArcSmearedProductIntegral_eq_endpointTest (b : Box) (m k : ℕ)
    (a : {a : ℝ // 0 < a}) {s rest : ℝ} (hs : 0 < s) (hRest : 0 < rest)
    {g₀ : Fin k → Torus b.side → ℂ} (hg : ∀ i, Measurable (g₀ i)) {M : ℝ} (hM : 0 ≤ M) (hgB : ∀ i x, ‖g₀ i x‖ ≤ M) :
    coldRemovedArcSmearedProductIntegral b m k a s rest g₀ =
      ∫ p : LabelledEndpoints (b.withParticles (m + k)),
        (symmetrizedHeatKernel (b.withParticles (m + k)) (.hardSphere a) rest p : ℂ) *
          coldArcSmearedProductTest b m k a s g₀ p ∂EndpointVolume (b.withParticles (m + k)) := by
  let A := b.withParticles m
  let B := b.withParticles (m + k)
  let C := b.withParticles k
  let X := LabelledEndpoints A
  let Y := LabelledEndpoints C
  let μ := EndpointVolume A
  let ν := EndpointVolume C
  let E := splitLoopEndpoints B (finSumFinEquiv : Fin m ⊕ Fin k ≃ Fin B.particles)
  let K := hardSphereBridgeKernel A a s
  let H := symmetrizedHeatKernel B (.hardSphere a) rest
  let J (q : X × Y) : LabelledEndpoints B :=
    (joinConfiguration m k b.side (q.1.2, q.2.2), joinConfiguration m k b.side (q.1.1, q.2.1))
  let U (p : Y) := smearedArcWave b k g₀ p.2 * conj (smearedArcWave b k g₀ p.1)
  let F (q : X × Y) := (K q.1).toReal * H (J q)
  have hK : Measurable K := measurable_bridgeEndpointKernel A s (measurable_interactionPathWeight A (.hardSphere a) s)
  have hH : Measurable H := measurable_symmetrizedHeatKernel B (.hardSphere a) rest
  have hJoin := (joinConfiguration_continuous m k b.side).measurable
  have hJ : Measurable J :=
    (hJoin.comp (measurable_fst.snd.prodMk measurable_snd.snd)).prodMk
      (hJoin.comp (measurable_fst.fst.prodMk measurable_snd.fst))
  have hG := measurable_smearedArcWave b k hg
  have hU : Measurable U := (hG.comp measurable_snd).mul
    (Complex.continuous_conj.measurable.comp (hG.comp measurable_fst))
  have hF : Measurable F := (hK.ennreal_toReal.comp measurable_fst).mul (hH.comp hJ)
  obtain ⟨C₁, hC₁, hKBound⟩ := bridgeEndpointKernel_bounded A hs
    (interactionPathWeight_le_one A (.hardSphere a) hs.le)
  obtain ⟨C₂, hC₂, hHBound⟩ := symmetrizedHeatKernel_bounded B (.hardSphere a) hRest
  have hKF (p : X) : K p ≠ ∞ := ((hKBound p).trans_lt hC₁.lt_top).ne
  have hF₀ (q : X × Y) : 0 ≤ F q :=
    mul_nonneg ENNReal.toReal_nonneg (symmetrizedHeatKernel_nonneg B (.hardSphere a) _ _)
  have hFB (q : X × Y) : F q ≤ C₁.toReal * C₂ :=
    mul_le_mul (ENNReal.toReal_mono hC₁ (hKBound q.1)) (hHBound _) (symmetrizedHeatKernel_nonneg B (.hardSphere a) _ _)
      ENNReal.toReal_nonneg
  have hFI (p : Y) : Integrable (fun q : X ↦ F (q, p)) μ :=
    (integrable_const (C₁.toReal * C₂)).mono' (hF.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (Eventually.of_forall (fun q ↦ by rw [Real.norm_of_nonneg (hF₀ (q, p))]; exact hFB (q, p)))
  have hRow (p : Y) :
      ((canonicalColdRemovedArcKernel b m k a s rest p).toReal : ℂ) = ∫ q : X, (F (q, p) : ℂ) ∂μ := by
    have h' (q : X) : K q * ENNReal.ofReal (H (J (q, p))) = ENNReal.ofReal (F (q, p)) := by
      dsimp only [F]
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hKF q)]
    change ((∫⁻ q : X, K q * ENNReal.ofReal (H (J (q, p))) ∂μ).toReal : ℂ) = _
    simp_rw [h']
    rw [← ofReal_integral_eq_lintegral_ofReal (hFI p) (Eventually.of_forall (fun q ↦ hF₀ (q, p))),
      ENNReal.toReal_ofReal (integral_nonneg (fun q ↦ hF₀ (q, p)))]
    exact (Complex.ofRealCLM.integral_comp_comm (hFI p)).symm
  let W (q : X × Y) := (F q : ℂ) * U q.2
  have hW : Measurable W := (Complex.continuous_ofReal.measurable.comp hF).mul (hU.comp measurable_snd)
  have hWI : Integrable W (μ.prod ν) := by
    apply (integrable_const (C₁.toReal * C₂ * (M ^ k * M ^ k))).mono' hW.aestronglyMeasurable
    refine Eventually.of_forall (fun q ↦ ?_)
    dsimp only [W, U]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hF₀ q), norm_mul, Complex.norm_conj]
    exact mul_le_mul (hFB q) (mul_le_mul (norm_smearedArcWave_le b k hgB _) (norm_smearedArcWave_le b k hgB _) (norm_nonneg _) (pow_nonneg hM _))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg ENNReal.toReal_nonneg hC₂)
  let V (p : LabelledEndpoints B) := (H p : ℂ) * coldArcSmearedProductTest b m k a s g₀ p
  have hV : Measurable V := (Complex.continuous_ofReal.measurable.comp hH).mul
    (measurable_coldArcSmearedProductTest b m k a s hg)
  have hE : MeasurePreserving E (EndpointVolume B) (μ.prod ν) :=
    measurePreserving_splitLoopEndpoints B finSumFinEquiv
  have hSwap : MeasurePreserving (Prod.map Prod.swap Prod.swap : X × Y → X × Y) (μ.prod ν) (μ.prod ν) :=
    Measure.measurePreserving_swap.prod Measure.measurePreserving_swap
  have hVMap : MeasurePreserving J (μ.prod ν) (EndpointVolume B) := by
    have hJE (p : X × Y) : (E.symm ∘ Prod.map Prod.swap Prod.swap) p = J p := by
      apply E.injective
      rw [Function.comp_apply, E.apply_symm_apply]
      exact (splitLoopEndpoints_joinConfiguration b m k p.1.swap p.2.swap).symm
    rw [← funext hJE]
    exact (hE.symm E).comp hSwap
  have hKernelSym := interactionKernel_symmetric_ae A (.hardSphere a) hs
  calc
    _ = ∫ p : Y, (∫ q : X, (F (q, p) : ℂ) ∂μ) * U p ∂ν := by
      unfold coldRemovedArcSmearedProductIntegral
      simp_rw [hRow]
      rfl
    _ = ∫ q, W q ∂μ.prod ν := by
      rw [integral_prod_symm W hWI]
      apply integral_congr_ae
      exact Eventually.of_forall (fun p ↦ (integral_mul_const _ _).symm)
    _ = ∫ q, V (J q) ∂μ.prod ν := by
      apply integral_congr_ae
      filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae hKernelSym] with q hq
      have hJE : E (J q) = (q.1.swap, q.2.swap) :=
        splitLoopEndpoints_joinConfiguration b m k q.1.swap q.2.swap
      have hEval : coldArcSmearedProductTest b m k a s g₀ (J q) =
          (interactionKernel A (.hardSphere a) s q.1.swap : ℂ) * U q.2 := by
        change (interactionKernel A (.hardSphere a) s (E (J q)).1 : ℂ) *
          (smearedArcWave b k g₀ (E (J q)).2.1 * conj (smearedArcWave b k g₀ (E (J q)).2.2)) = _
        rw [hJE]
        rfl
      rw [show V (J q) = (H (J q) : ℂ) * coldArcSmearedProductTest b m k a s g₀ (J q) from rfl,
        hEval]
      change interactionKernel A (.hardSphere a) s q.1 = interactionKernel A (.hardSphere a) s q.1.swap at hq
      rw [← hq]
      change (↑((K q.1).toReal * H (J q)) : ℂ) * U q.2 = _
      rw [Complex.ofReal_mul]
      change ((K q.1).toReal : ℂ) * (H (J q) : ℂ) * U q.2 =
        (H (J q) : ℂ) * ((K q.1).toReal * U q.2)
      ring
    _ = _ := by
      rw [← hVMap.map_eq, integral_map hVMap.measurable.aemeasurable hV.aestronglyMeasurable]

set_option maxHeartbeats 2600000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- The normalized rank-one contribution is bounded by the two Gibbs
endpoint moments with precisely the physical time fractions. -/
theorem coldRemovedArcSmearedProductIntegral_normalized_le_affine (b : Box) (m k : ℕ)
    (a : {a : ℝ // 0 < a}) (T : Temperature) {s : ℝ} (hs : 0 < s) (hShort : s < T.val⁻¹)
    (g : Fin k → Lp ℂ 2 (volume : Measure (Torus b.side))) (g₀ : Fin k → Torus b.side → ℂ)
    (hg : ∀ i, Measurable (g₀ i)) {M : ℝ} (hM : 0 ≤ M) (hgB : ∀ i x, ‖g₀ i x‖ ≤ M) (hgEq : ∀ i, g i =ᵐ[volume] g₀ i)
    (hA : 0 < partitionFunction (hardSphereEigenenergy (b.withParticles m) a) T)
    (hB : 0 < partitionFunction (hardSphereEigenenergy (b.withParticles (m + k)) a) T) :
    let A := b.withParticles m
    let B := b.withParticles (m + k)
    letI := completeSpace_hardSphereSector A a.val
    letI := completeSpace_hardSphereSector B a.val
    let D : HardSphereL2 B a.val →L[ℂ] HardSphereL2 A a.val :=
      hardSphereSmearedAnnihilationProduct b a.val m k g
    let D' := ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := HardSphereL2 B a.val) (F := HardSphereL2 A a.val) D
    let r := s / T.val⁻¹
    let Z := partitionFunction (hardSphereEigenenergy B a) T
    ((m + k).descFactorial k : ℝ) * (coldRemovedArcSmearedProductIntegral b m k a s (T.val⁻¹ - s) g₀).re / Z ≤
      (1 - r) * ((∑' j, boltzmannWeight (hardSphereEigenenergy B a) T j * ‖D (hardSphereEigenbasis B a j)‖ ^ 2) / Z) +
      r * ((∑' i, boltzmannWeight (hardSphereEigenenergy A a) T i * ‖D' (hardSphereEigenbasis A a i)‖ ^ 2) / Z) := by
  intro A B D D' r Z
  have := completeSpace_hardSphereSector A a.val
  have := completeSpace_hardSphereSector B a.val
  let x := boltzmannWeight (hardSphereEigenenergy A a) T
  let y := boltzmannWeight (hardSphereEigenenergy B a) T
  have hβ : 0 < T.val⁻¹ := inv_pos.mpr T.property
  have hr : 0 ≤ r := div_nonneg hs.le hβ.le
  have hr' : r ≤ 1 := (div_le_one₀ hβ).mpr hShort.le
  have hEq := descFactorial_mul_integral_coldArcSmearedProductTest_eq_trace b m k a T hs hShort g g₀ hg hM hgB hgEq hA hB
  dsimp only at hEq
  rw [← coldRemovedArcSmearedProductIntegral_eq_endpointTest b m k a hs (sub_pos.mpr hShort) hg hM hgB] at hEq
  simp_rw [bufferedSpectralEntry_self_eq_ofReal] at hEq
  have hSum := tsum_coldDiagonalTraceTerm_le_affine (hardSphereEigenbasis A a) (hardSphereEigenbasis B a)
    x y (fun i ↦ (boltzmannWeight_pos (hardSphereEigenenergy A a) T i).le)
    (fun j ↦ (boltzmannWeight_pos (hardSphereEigenenergy B a) T j).le)
    (hardSphereBoltzmannTrace A a T).1 (hardSphereBoltzmannTrace B a T).1 hA hB D hr hr'
  have hSumm := summable_coldDiagonalTraceTerm (hardSphereEigenbasis A a) (hardSphereEigenbasis B a) x y
    (fun i ↦ (boltzmannWeight_pos (hardSphereEigenenergy A a) T i).le)
    (fun j ↦ (boltzmannWeight_pos (hardSphereEigenenergy B a) T j).le)
    (hardSphereBoltzmannTrace A a T).1 (hardSphereBoltzmannTrace B a T).1 hA hB D hr hr'
  change ((m + k).descFactorial k : ℂ) * (coldRemovedArcSmearedProductIntegral b m k a s (T.val⁻¹ - s) g₀) =
    ∑' p, ((coldDiagonalTraceTerm (hardSphereEigenbasis A a) (hardSphereEigenbasis B a) x y D r p : ℝ) : ℂ) at hEq
  have hCast := Complex.ofRealCLM.map_tsum hSumm
  change ((∑' p, coldDiagonalTraceTerm (hardSphereEigenbasis A a) (hardSphereEigenbasis B a) x y D r p : ℝ) : ℂ) =
    ∑' p, ((coldDiagonalTraceTerm (hardSphereEigenbasis A a) (hardSphereEigenbasis B a) x y D r p : ℝ) : ℂ) at hCast
  rw [← hCast] at hEq
  have hRe := congrArg Complex.re hEq
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, Complex.ofReal_re] at hRe
  rw [hRe]
  exact (div_le_div_of_nonneg_right hSum hB.le).trans_eq (by ring)

end
end BoseEinstein

