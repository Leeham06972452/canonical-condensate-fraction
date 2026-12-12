import BoseEinstein.SparseProbeWarmCanonicalBathError
import BoseEinstein.SparseProbeBalancedMeshOffsets

/-! Integrate the canonical bath bound over the actual balanced
uniform-root probe unions. -/

namespace BoseEinstein

open Set MeasureTheory OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

set_option maxHeartbeats 2400000 in
/-- A bound on the true canonical charges at each fixed common offset
controls the actual uniform-root bath error in the balanced mesh. -/
theorem sparseProbeWarmBalancedBathError_le_of_commonOffset {I Q : Type*} [Fintype I] [Fintype Q]
    [MeasurableSpace Q] [MeasurableSingletonClass Q] (b : Box) (T : Temperature) (k : ℕ)
    (v : Interaction) (w : Torus b.side → ℝ) (q B : ℝ≥0∞) [SFinite (canonicalStaticFieldTiltedLaw b v T w (-1))]
    {m : ℕ} (hm : 0 < m) (sites : I → Q ↪ (Fin 3 → Fin m)) {trim : ℝ} (hTrim : 0 ≤ trim)
    (roots : I → CanonicalLoopSample b → Finset (Fin b.particles))
    (hRoots : ∀ i r, MeasurableSet {old | r ∈ roots i old})
    {u buffer : ℝ} (hu : 0 < u) (cutoff : Time) (hCutoff : 0 < (cutoff : ℝ))
    (hMesh : 4 * u ^ 2 ≤ T.val⁻¹ / 2) (hBuffer : buffer < T.val⁻¹ / 2)
    (hCutTime : buffer + u ^ 2 ≤ (T.val⁻¹ / 2) * (cutoff : ℝ)) (R : ℝ) :
    let μ := canonicalStaticFieldTiltedLaw b v T w (-1)
    let D₀ := torusTrimmedMeshCell b.side (fun _ ↦ ⟨0, hm⟩) trim
    let base (i : I) (j : Q) (z : Torus b.side) := z + sparseProbeMeshCoreShift b.side (sites i j)
    let charge (r : Fin b.particles) := sparseProbeWarmCanonicalBathCharge b T k r u buffer cutoff R
    (∀ j z, z ∈ D₀ →
      (∑ i, q * ∫⁻ old, ∑ r ∈ roots i old, charge r (old, base i j z) ∂μ) ≤ B) →
    let D (i : I) := ⋃ j, torusTrimmedMeshCell b.side (sites i j) trim
    (∑ i, q * ∫⁻ old, ∑ r ∈ roots i old, sparseProbeWarmCanonicalBathError b T k old r (D i) R ∂μ) ≤
      B * ((Fintype.card Q : ℝ≥0∞) * (volume : Measure (Torus b.side)) D₀) := by
  intro μ D₀ base charge hBound D
  let ν₀ := (volume : Measure (Torus b.side)).restrict D₀
  let ν := (Measure.count : Measure Q).prod ν₀
  have hD : MeasurableSet D₀ := measurableSet_torusTrimmedMeshCell b.side _ trim
  have : IsFiniteMeasure ν₀ := isFiniteMeasure_restrict.mpr (measure_lt_top _ _).ne
  have : SFinite ν := by unfold ν; infer_instance
  let F (i : I) (r : Fin b.particles) (p : CanonicalLoopSample b × (Q × Torus b.side)) := charge r (p.1, base i p.2.1 p.2.2)
  have hF (i : I) (r : Fin b.particles) : Measurable (F i r) := by
    have hCharge : Measurable (charge r) := measurable_sparseProbeWarmCanonicalBathCharge b T k r u buffer cutoff R
    let c (j : Q) := sparseProbeMeshCoreShift b.side (sites i j)
    have hC : Measurable c := measurable_of_countable c
    have hBase : Measurable (fun p : CanonicalLoopSample b × (Q × Torus b.side) ↦ base i p.2.1 p.2.2) :=
      measurable_snd.snd.add (hC.comp measurable_snd.fst)
    exact hCharge.comp (measurable_fst.prodMk hBase)
  have hInside : ∀ᵐ p ∂ν, p.2 ∈ D₀ :=
    (Measure.quasiMeasurePreserving_snd (μ := (Measure.count : Measure Q)) (ν := ν₀)).ae (ae_restrict_mem hD)
  have hBound' : ∀ᵐ x ∂ν, (∑ i, q * ∫⁻ old, ∑ r ∈ roots i old, F i r (old, x) ∂μ) ≤ B := by
    filter_upwards [hInside] with p hp
    exact hBound p.1 p.2 hp
  have hMass : ν univ = (Fintype.card Q : ℝ≥0∞) * (volume : Measure (Torus b.side)) D₀ := by
    unfold ν
    rw [← Set.univ_prod_univ, Measure.prod_prod, ← Finset.coe_univ, Measure.count_apply_finset, Finset.card_univ,
      Measure.restrict_apply_univ]
  have hMean := sparseProbe_warmBathCommonRootAverage_le_ae μ ν q B roots hRoots F hF hBound'
  rw [hMass] at hMean
  refine le_trans ?_ hMean
  refine Finset.sum_le_sum fun i _ ↦ mul_le_mul' le_rfl (lintegral_mono fun old ↦ ?_)
  refine Finset.sum_le_sum fun r _ ↦ ?_
  refine (sparseProbeWarmCanonicalBathError_le_charge b T k old r (D i) R hu cutoff hCutoff hMesh hBuffer hCutTime).trans_eq ?_
  have hCharge : Measurable (fun x : Torus b.side ↦ charge r (old, x)) :=
    (measurable_sparseProbeWarmCanonicalBathCharge b T k r u buffer cutoff R).comp
      (measurable_const.prodMk measurable_id)
  exact sparseProbe_lintegral_from_balancedMeshOffsets b.side hm (sites i) hTrim hCharge

end
end BoseEinstein
