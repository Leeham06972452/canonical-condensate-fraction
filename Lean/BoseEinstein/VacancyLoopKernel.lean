import BoseEinstein.VacancyDyadicPathWeight

/-!
# Vacancy loop mass in terms of its endpoint kernels

Restricting the two bridges to the same vacancy mesh gives the product
of their restricted endpoint kernels at each closing permutation.
-/

namespace BoseEinstein

open MeasureTheory Set ProbabilityTheory
open OAI.HardSphere
open scoped ENNReal
noncomputable section

/-- The endpoint kernel of a hard-sphere branch restricted by the mesh. -/
def vacancyMeshBridgeKernel (b : Box) (a r t : ℝ) (z : Torus b.side) (n : ℕ) :
    LabelledEndpoints b → ℝ≥0∞ :=
  bridgeEndpointKernel b t (fun ω ↦ ENNReal.ofReal (vacancyPathMeshWeight b a r z n ω))

theorem measurable_vacancyMeshBridgeKernel (b : Box) (a r t : ℝ) (z : Torus b.side) (n : ℕ) :
    Measurable (vacancyMeshBridgeKernel b a r t z n) :=
  measurable_bridgeEndpointKernel b t (measurable_vacancyPathMeshWeight b a r z n).ennreal_ofReal

theorem vacancyMeshBridgeKernel_bounded (b : Box) (a r : ℝ) {t : ℝ} (ht : 0 < t)
    (z : Torus b.side) (n : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ p, vacancyMeshBridgeKernel b a r t z n p ≤ C := by
  apply bridgeEndpointKernel_bounded b ht
  intro ω
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (abs_vacancyPathMeshWeight_le b a r z n ω))

private def vacancyMeshBranchWeight (b : Box) (a r t : ℝ) (z : Torus b.side) (n : ℕ)
    (p : LabelledEndpoints b) (β : LoopBranch b) : ℝ≥0∞ :=
  displacementPDF b t (windingDisplacement b p β.1) *
    ENNReal.ofReal (vacancyPathMeshWeight b a r z n (loopBranchPath b t p β))

private theorem measurable_vacancyMeshBranchWeight (b : Box) (a r t : ℝ) (z : Torus b.side) (n : ℕ) :
    Measurable (Function.uncurry (vacancyMeshBranchWeight b a r t z n)) := by
  have hw : Measurable (fun q : (Direction b → ℤ) × LabelledEndpoints b ↦ windingDisplacement b q.2 q.1) :=
    measurable_from_prod_countable_right (fun k : Direction b → ℤ ↦ measurable_windingDisplacement b k)
  have hP : Measurable (fun q : LabelledEndpoints b × LoopBranch b ↦ displacementPDF b t (windingDisplacement b q.1 q.2.1)) :=
    (measurable_displacementPDF b t).comp (hw.comp (measurable_snd.fst.prodMk measurable_fst))
  exact hP.mul ((measurable_vacancyPathMeshWeight b a r z n).ennreal_ofReal.comp (measurable_loopBranchPath b t))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1100000 in
private theorem lintegral_vacancyMeshBranchWeight (b : Box) (a r t : ℝ) (z : Torus b.side) (n : ℕ)
    (p : LabelledEndpoints b) :
    (∫⁻ β, vacancyMeshBranchWeight b a r t z n p β ∂loopBranchReference b) =
      vacancyMeshBridgeKernel b a r t z n p := by
  let w (ω : ConfigurationPath b.particles b.side) := ENNReal.ofReal (vacancyPathMeshWeight b a r z n ω)
  let F (k : Direction b → ℤ) (β : CoordinatePaths b.particles) := w (loopBranchPath b t p (k, β))
  let D (k : Direction b → ℤ) := displacementPDF b t (windingDisplacement b p k)
  let W (q : LoopBranch b) := D q.1 * F q.1 q.2
  let H (k : Direction b → ℤ) := D k * ∫⁻ β, F k β ∂coordinateBridge b.particles
  have hm : Measurable W := Measurable.of_uncurry_left (f := vacancyMeshBranchWeight b a r t z n)
    (measurable_vacancyMeshBranchWeight b a r t z n) (x := p)
  have hD (k : Direction b → ℤ) : D k ≠ ∞ :=
    ENNReal.prod_ne_top (fun _ _ ↦ gaussianPDF_ne_top)
  change (∫⁻ β, W β ∂loopBranchReference b) = ∑' k, H k
  calc
    _ = ∫⁻ k : Direction b → ℤ, ∫⁻ β, W (k, β) ∂coordinateBridge b.particles ∂Measure.count :=
      lintegral_prod W hm.aemeasurable
    _ = ∫⁻ k, H k ∂Measure.count := lintegral_congr (fun k ↦ lintegral_const_mul' (D k) (F k) (hD k))
    _ = _ := lintegral_count H

private theorem vacancyMeshBranchWeight_indicator (b : Box) (a : {a : ℝ // 0 < a}) (r t : ℝ)
    (z : Torus b.side) (n : ℕ) (p : LabelledEndpoints b) (β : LoopBranch b) :
    vacancyMeshBranchWeight b a.val r t z n p β =
      ((fun u ↦ loopBranchPath b t p u) ⁻¹' vacancyPathMeshEvent b r z n).indicator
        (loopBranchWeight b (.hardSphere a) t p) β := by
  classical
  let ω := loopBranchPath b t p β
  by_cases hp : ω ∈ vacancyPathMeshEvent b r z n <;>
    by_cases hA : ω ∈ staysAllowed b.particles b.side a.val <;>
    simp [vacancyMeshBranchWeight, vacancyPathMeshWeight, loopBranchWeight, interactionPathWeight, hp, hA, ω]

set_option maxHeartbeats 900000 in
private theorem fixedPermutationLoopMeasure_vacancyDyadicEvent (b : Box) (a : {a : ℝ // 0 < a})
    (r t : ℝ) (z : Torus b.side) (n : ℕ) (σ : Equiv.Perm (Fin b.particles)) :
    fixedPermutationLoopMeasure b (.hardSphere a) t σ ((fun p ↦ (σ, p)) ⁻¹' vacancyDyadicEvent b t r z n) =
      ∫⁻ p : LabelledEndpoints b,
        vacancyMeshBridgeKernel b a.val r t z n p * vacancyMeshBridgeKernel b a.val r t z n
          (p.1, relabelConfiguration b σ p.2) ∂EndpointVolume b := by
  let E := (fun p : LoopPathSample b ↦ (σ, p)) ⁻¹' vacancyDyadicEvent b t r z n
  let W := vacancyMeshBranchWeight b a.val r t z n
  let K := vacancyMeshBridgeKernel b a.val r t z n
  let S (p : LoopPathSample b) := W p.1 p.2.1 * W (p.1.1, relabelConfiguration b σ p.1.2) p.2.2
  let μ := (EndpointVolume b).prod ((loopBranchReference b).prod (loopBranchReference b))
  have hE : MeasurableSet E := (measurable_const.prodMk measurable_id)
    (measurableSet_vacancyDyadicEvent b t r z n)
  have hK : Measurable (Function.uncurry W) := measurable_vacancyMeshBranchWeight b a.val r t z n
  have hS : Measurable S := by
    let A (p : LoopPathSample b) : LabelledEndpoints b × LoopBranch b := (p.1, p.2.1)
    let B (p : LoopPathSample b) : LabelledEndpoints b × LoopBranch b :=
      ((p.1.1, relabelConfiguration b σ p.1.2), p.2.2)
    have hA : Measurable A := measurable_fst.prodMk measurable_snd.fst
    have hR : Measurable (fun p : LoopPathSample b ↦ relabelConfiguration b σ p.1.2) :=
      (relabelConfiguration b σ).measurable.comp measurable_fst.snd
    have hB : Measurable B := (measurable_fst.fst.prodMk hR).prodMk measurable_snd.snd
    change Measurable (fun p ↦ Function.uncurry W (A p) * Function.uncurry W (B p))
    exact (hK.comp hA).mul (hK.comp hB)
  have hI : E.indicator (loopSampleWeight b (.hardSphere a) t σ) = S := by
    funext p
    let q := (p.1.1, relabelConfiguration b σ p.1.2)
    let A := (fun u ↦ loopBranchPath b t p.1 u) ⁻¹' vacancyPathMeshEvent b r z n
    let B := (fun u ↦ loopBranchPath b t q u) ⁻¹' vacancyPathMeshEvent b r z n
    have hM : p ∈ E ↔ p.2.1 ∈ A ∧ p.2.2 ∈ B := by
      simp only [E, A, B, mem_preimage, vacancyDyadicEvent, mem_ofPred_eq, vacancyPathMeshEvent, mem_iInter,
        vacancyHoleExterior, singletonBathBranches, q, forall_and]
    have hL := vacancyMeshBranchWeight_indicator b a r t z n p.1 p.2.1
    have hR := vacancyMeshBranchWeight_indicator b a r t z n q p.2.2
    change W p.1 p.2.1 = _ at hL
    change W q p.2.2 = _ at hR
    change E.indicator (loopSampleWeight b (.hardSphere a) t σ) p = W p.1 p.2.1 * W q p.2.2
    rw [hL, hR]
    change _ = A.indicator _ p.2.1 * B.indicator _ p.2.2
    by_cases hp : p.2.1 ∈ A
    · by_cases hq : p.2.2 ∈ B
      · rw [indicator_of_mem (hM.mpr ⟨hp, hq⟩), indicator_of_mem hp, indicator_of_mem hq]
        rfl
      · rw [indicator_of_notMem (fun h' ↦ hq (hM.mp h').2), indicator_of_notMem hq, mul_zero]
    · rw [indicator_of_notMem (fun h' ↦ hp (hM.mp h').1), indicator_of_notMem hp, zero_mul]
  change (μ.withDensity (loopSampleWeight b (.hardSphere a) t σ)) E = _
  rw [withDensity_apply _ hE, ← lintegral_indicator hE, hI, lintegral_prod _ hS.aemeasurable]
  apply lintegral_congr
  intro p
  let q := (p.1, relabelConfiguration b σ p.2)
  change (∫⁻ β : LoopBranch b × LoopBranch b, W p β.1 * W q β.2
    ∂(loopBranchReference b).prod (loopBranchReference b)) = K p * K q
  have hW (y : LabelledEndpoints b) : Measurable (W y) := Measurable.of_uncurry_left hK (x := y)
  have hWK (y : LabelledEndpoints b) : (∫⁻ β, W y β ∂loopBranchReference b) = K y :=
    lintegral_vacancyMeshBranchWeight b a.val r t z n y
  rw [lintegral_prod_mul (hW p).aemeasurable (hW q).aemeasurable, hWK, hWK]

/-- The unnormalized physical mesh mass is a permutation average of
products of the restricted kernels. -/
theorem permutationLoopMeasure_vacancyDyadicEvent (b : Box) (a : {a : ℝ // 0 < a}) (r t : ℝ)
    (z : Torus b.side) (n : ℕ) :
    permutationLoopMeasure b (.hardSphere a) t (vacancyDyadicEvent b t r z n) =
      ENNReal.ofReal ((b.particles.factorial : ℝ)⁻¹) *
      ∑ σ : Equiv.Perm (Fin b.particles), ∫⁻ p : LabelledEndpoints b,
        vacancyMeshBridgeKernel b a.val r t z n p * vacancyMeshBridgeKernel b a.val r t z n
          (p.1, relabelConfiguration b σ p.2) ∂EndpointVolume b := by
  let E := vacancyDyadicEvent b t r z n
  have hE : MeasurableSet E := measurableSet_vacancyDyadicEvent b t r z n
  rw [permutationLoopMeasure, Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  have hm : Measurable (fun p : LoopPathSample b ↦ (σ, p)) := measurable_const.prodMk measurable_id
  rw [Measure.map_apply hm hE]
  exact fixedPermutationLoopMeasure_vacancyDyadicEvent b a r t z n σ

end
end BoseEinstein
