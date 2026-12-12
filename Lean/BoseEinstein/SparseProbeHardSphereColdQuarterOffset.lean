import BoseEinstein.SparseProbeHardSphereColdQuarterContacts
import BoseEinstein.SparseProbeColdQuarterOffsetIntegral

/-! # Offset integration for the physical cold centered contact charge -/

namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting MarkedSegment OAI.HardSphere OAI.HardSphere.Wiener
open OpenArmFreezeContext
open scoped Classical ENNReal

open private measurePreserving_torus_add_right from BoseEinstein.UniformRootContact
open private sFinite_sparseProbeColdQuarterLiftedBranch from BoseEinstein.SparseProbeColdQuarterOffsetIntegral

noncomputable section

local notation "Frozen" root => (Finset.univ.erase root)

set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A uniform fixed-offset bound for the actual retained roots integrates
to the exact centered loss in `quarterRetainedRootMean`. -/
theorem quarterRetainedRootMean_coldBathLoss_le_of_fixedOffset
    (b : Box) (v : Interaction) (T : Temperature) {l t : ℝ} (hl : 0 < l) (ht : 0 < t)
    {m n : ℕ} (hm : 0 < m) {I Q : Type*} [Fintype I] [Fintype Q]
    (sites : I × Q ↪ Child m) (w : Torus b.side → ℝ) (q : ℝ≥0∞)
    (old : QuarterRetainedOldTest b (m := m))
    (hOld : ∀ τ σ root h, Measurable (old τ σ root (sites h)))
    (R buffer : ℝ) (cutoff : Time)
    (loss : QuarterRetainedExteriorWeight b (m := m))
    (hLoss : ∀ τ σ root (i : Child m) (e : SubperiodFrozenMarkExterior b (Frozen root)), loss τ σ root i e ≤
      ∫⁻ x in sparseProbeCell b.side i (1 / 4), sparseProbeColdQuarterBathCharge b t τ σ root e R buffer n cutoff x)
    (E : ℝ≥0∞) :
    let D₀ := torusTrimmedMeshCell b.side (fun _ ↦ ⟨0, hm⟩) (3 / 8)
    let Z := canonicalStaticFieldLoopMeasure b v T w (-1) univ
    let c := ENNReal.ofReal ((b.particles.factorial : ℝ)⁻¹)
    let N := Z⁻¹ * c ^ 2
    let F (k : Q) (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles) (i : I)
        (p : CanonicalSubperiodArmArray b) (z : Torus b.side) :=
      let sample := splitTiltedSubperiodArms b (Frozen root) p
      sparseProbeColdQuarterBathCharge b t τ σ root sample.1.1 R buffer n cutoff
        (z + sparseProbeMeshCoreShift b.side (sites (i, k))) * old τ σ root (sites (i, k)) sample
    (∀ k, ∀ z ∈ D₀,
      (q * N) * (∑ τ : Equiv.Perm (Fin b.particles), ∑ σ : Equiv.Perm (Fin b.particles),
        ∑ root : Fin b.particles, ∑ i : I, ∫⁻ p, F k τ σ root i p z ∂staticProbeSubperiodLiftedBranch b v l ht τ σ w) ≤ E) →
    q * quarterRetainedRootMean b v T l ht (Finset.univ.map sites) w old
      loss ≤
      (Fintype.card Q : ℝ≥0∞) * E * ENNReal.ofReal ((torusMeshWidth b.side m / 4) ^ 3) := by
  intro D₀ Z c N F hOffset
  let ν τ σ := staticProbeSubperiodLiftedBranch b v l ht τ σ w
  let η := (volume : Measure (Torus b.side)).restrict D₀
  have hD₀ : MeasurableSet D₀ := measurableSet_torusTrimmedMeshCell b.side _ _
  have hVol : η univ = ENNReal.ofReal ((torusMeshWidth b.side m / 4) ^ 3) := by
    rw [Measure.restrict_apply_univ, volume_torusTrimmedMeshCell b.side hm _ (by norm_num : (0 : ℝ) ≤ 3 / 8) (by norm_num)]
    congr 2
    ring
  have hF (k : Q) (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles) (i : I) :
      Measurable (fun p : CanonicalSubperiodArmArray b × Torus b.side ↦ F k τ σ root i p.1 p.2) := by
    let split := splitTiltedSubperiodArms b (Frozen root)
    have hE : Measurable (fun p : CanonicalSubperiodArmArray b × Torus b.side ↦ (split p.1).1.1) :=
      measurable_fst.fst.comp (split.measurable.comp measurable_fst)
    have hZ : Measurable (fun p : CanonicalSubperiodArmArray b × Torus b.side ↦
        p.2 + sparseProbeMeshCoreShift b.side (sites (i, k))) := measurable_snd.add_const _
    have hCharge := (measurable_sparseProbeColdQuarterBathCharge b t τ σ root R buffer n cutoff).comp (hE.prodMk hZ)
    have hTest : Measurable (fun p : CanonicalSubperiodArmArray b × Torus b.side ↦ old τ σ root (sites (i, k)) (split p.1)) :=
      (hOld τ σ root (i, k)).comp (split.measurable.comp measurable_fst)
    exact hCharge.mul hTest
  have hPoint (k : Q) (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles) (i : I)
      (p : CanonicalSubperiodArmArray b) :
      let sample := splitTiltedSubperiodArms b (Frozen root) p
      loss τ σ root (sites (i, k)) sample.1.1 *
        old τ σ root (sites (i, k)) sample ≤ ∫⁻ z, F k τ σ root i p z ∂η := by
    intro sample
    let charge := sparseProbeColdQuarterBathCharge b t τ σ root sample.1.1 R buffer n cutoff
    have hArg : Measurable (fun x : Torus b.side ↦ (sample.1.1, x)) := measurable_prodMk_left
    have hCharge : Measurable charge := by
      have h := (measurable_sparseProbeColdQuarterBathCharge b t τ σ root R buffer n cutoff).comp hArg
      exact h
    have hCell : sparseProbeCell b.side (sites (i, k)) (1 / 4) =
        sparseProbeShiftedCore b.side D₀ (sparseProbeMeshCoreShift b.side (sites (i, k))) := by
      unfold sparseProbeCell
      rw [show (1 - (1 / 4 : ℝ)) / 2 = 3 / 8 by norm_num]
      exact torusTrimmedMeshCell_eq_sparseProbeShiftedCore b.side hm (sites (i, k)) (by norm_num)
    have hShift : (∫⁻ x in sparseProbeCell b.side (sites (i, k)) (1 / 4), charge x) =
        ∫⁻ z, charge (z + sparseProbeMeshCoreShift b.side (sites (i, k))) ∂η := by
      rw [hCell, ← sparseProbe_map_restrict_rootOffset b.side hD₀ (sparseProbeMeshCoreShift b.side (sites (i, k)))]
      exact lintegral_map hCharge (measurePreserving_torus_add_right b.side _).measurable
    refine (mul_le_mul' (hLoss τ σ root (sites (i, k)) sample.1.1) le_rfl).trans_eq ?_
    change (∫⁻ x in sparseProbeCell b.side (sites (i, k)) (1 / 4), charge x) * old τ σ root (sites (i, k)) sample = _
    rw [hShift]
    exact (lintegral_mul_const _ (hCharge.comp (measurable_id.add_const _))).symm
  have hSwap (k : Q) (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles) (i : I) :
      (∫⁻ p, ∫⁻ z, F k τ σ root i p z ∂η ∂ν τ σ) = ∫⁻ z, ∫⁻ p, F k τ σ root i p z ∂ν τ σ ∂η := by
    let _ := sFinite_sparseProbeColdQuarterLiftedBranch b v hl ht τ σ w
    exact lintegral_lintegral_swap (hF k τ σ root i).aemeasurable
  have hOffsetInt (k : Q) : (q * N) * (∑ τ : Equiv.Perm (Fin b.particles), ∑ σ : Equiv.Perm (Fin b.particles),
      ∑ root : Fin b.particles, ∑ i : I, ∫⁻ p, ∫⁻ z, F k τ σ root i p z ∂η ∂ν τ σ) ≤ E * η univ := by
    have hMeas (τ σ root i) : Measurable (fun z ↦ ∫⁻ p, F k τ σ root i p z ∂ν τ σ) := by
      let _ := sFinite_sparseProbeColdQuarterLiftedBranch b v hl ht τ σ w
      exact (hF k τ σ root i).lintegral_prod_left'
    have hInner (τ σ root) : Measurable (fun z ↦ ∑ i : I, ∫⁻ p, F k τ σ root i p z ∂ν τ σ) :=
      Finset.measurable_fun_sum _ fun i _ ↦ hMeas τ σ root i
    have hMiddle (τ σ) : Measurable (fun z ↦ ∑ root : Fin b.particles, ∑ i : I,
        ∫⁻ p, F k τ σ root i p z ∂ν τ σ) := Finset.measurable_fun_sum _ fun root _ ↦ hInner τ σ root
    have hOuter (τ) : Measurable (fun z ↦ ∑ σ : Equiv.Perm (Fin b.particles), ∑ root : Fin b.particles, ∑ i : I,
        ∫⁻ p, F k τ σ root i p z ∂ν τ σ) := Finset.measurable_fun_sum _ fun σ _ ↦ hMiddle τ σ
    simp_rw [hSwap]
    simp_rw [← lintegral_finsetSum _ (fun i _ ↦ hMeas _ _ _ i),
      ← lintegral_finsetSum _ (fun root _ ↦ hInner _ _ root),
      ← lintegral_finsetSum _ (fun σ _ ↦ hMiddle _ σ), ← lintegral_finsetSum _ (fun τ _ ↦ hOuter τ)]
    rw [← lintegral_const_mul _ (Finset.measurable_fun_sum _ (fun τ _ ↦ hOuter τ)), ← lintegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hD₀] with z hz
    exact hOffset k z hz
  let L (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles) (i : Child m) :=
    ∫⁻ p, let sample := splitTiltedSubperiodArms b (Frozen root) p
      loss τ σ root i sample.1.1 * old τ σ root i sample ∂ν τ σ
  change q * (N * (∑ τ, ∑ σ, ∑ root, ∑ i ∈ Finset.univ.map sites, L τ σ root i)) ≤ _
  simp only [Finset.sum_map, Fintype.sum_prod_type, ← mul_assoc]
  refine (mul_le_mul' le_rfl (Finset.sum_le_sum fun τ _ ↦ Finset.sum_le_sum fun σ _ ↦ Finset.sum_le_sum fun root _ ↦
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ lintegral_mono (hPoint k τ σ root i))).trans ?_
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset I)) (t := (Finset.univ : Finset Q)),
    Finset.sum_comm (s := (Finset.univ : Finset (Fin b.particles))) (t := (Finset.univ : Finset Q)),
    Finset.sum_comm (s := (Finset.univ : Finset (Equiv.Perm (Fin b.particles)))) (t := (Finset.univ : Finset Q))]
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun k _ ↦ hOffsetInt k).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hVol, mul_assoc]

/-- The uniform offset estimate for hard spheres integrates to the exact replant rejection
on the same quarter cells. -/
theorem quarterRetainedRootMean_hardSphereColdBathLoss_le_of_fixedOffset
    (b : Box) (a : SideLength) (T : Temperature) {l t : ℝ} (hl : 0 < l) (ht : 0 < t)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {I Q : Type*} [Fintype I] [Fintype Q]
    (sites : I × Q ↪ Child m) (w : Torus b.side → ℝ) (q : ℝ≥0∞)
    (old : QuarterRetainedOldTest b (m := m))
    (hOld : ∀ τ σ root h, Measurable (old τ σ root (sites h)))
    (buffer : ℝ) (cutoff : Time) (hCutoff : 0 < (cutoff : ℝ))
    (hCover : buffer + t / (n : ℝ) ≤ t * (cutoff : ℝ)) (E : ℝ≥0∞) :
    let v := Interaction.hardSphere a
    let D₀ := torusTrimmedMeshCell b.side (fun _ ↦ ⟨0, hm⟩) (3 / 8)
    let Z := canonicalStaticFieldLoopMeasure b v T w (-1) univ
    let c := ENNReal.ofReal ((b.particles.factorial : ℝ)⁻¹)
    let N := Z⁻¹ * c ^ 2
    let F (k : Q) (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles) (i : I)
        (p : CanonicalSubperiodArmArray b) (z : Torus b.side) :=
      let sample := splitTiltedSubperiodArms b (Frozen root) p
      sparseProbeColdQuarterBathCharge b t τ σ root sample.1.1 a.val buffer n cutoff
        (z + sparseProbeMeshCoreShift b.side (sites (i, k))) * old τ σ root (sites (i, k)) sample
    (∀ k, ∀ z ∈ D₀,
      (q * N) * (∑ τ : Equiv.Perm (Fin b.particles), ∑ σ : Equiv.Perm (Fin b.particles),
        ∑ root : Fin b.particles, ∑ i : I, ∫⁻ p, F k τ σ root i p z ∂staticProbeSubperiodLiftedBranch b v l ht τ σ w) ≤ E) →
    q * quarterRetainedRootMean b v T l ht (Finset.univ.map sites) w old
      (fun τ σ root i e ↦ ENNReal.ofReal (hardSphereQuarterCenteredBathLoss b a t τ σ root i e)) ≤
      (Fintype.card Q : ℝ≥0∞) * E * ENNReal.ofReal ((torusMeshWidth b.side m / 4) ^ 3) :=
  quarterRetainedRootMean_coldBathLoss_le_of_fixedOffset b (.hardSphere a) T hl ht hm sites w q old hOld
    a.val buffer cutoff _
    (fun τ σ root i e ↦ hardSphereQuarterCenteredBathLoss_le_coldBathCharge b a ht τ σ root e i hn buffer cutoff hCutoff hCover)
    E

end
end BoseEinstein
