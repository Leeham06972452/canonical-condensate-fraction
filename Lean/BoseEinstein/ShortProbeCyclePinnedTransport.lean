import BoseEinstein.ShortProbeCycleChronologicalCoordinates
import BoseEinstein.ShortProbeFreeChronologicalLaw
import BoseEinstein.OpenArmFiniteKernelFubini

/-! Exact transportation of one physical permutation cycle into a diagonal pinned bridge. -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

private def shortProbeElementaryKernel (b : Box) (d : {t : ℝ // 0 < t}) :
    Kernel (LabelledEndpoints b) (ConfigurationPath b.particles b.side) where
  toFun := wholePeriodElementaryPinnedMeasure b d
  measurable' := by
    rw [← show (fun e ↦ (openArmCutPinnedMeasure b d [] e : Measure (ConfigurationPath b.particles b.side))) =
        wholePeriodElementaryPinnedMeasure b d from funext (openArmCutPinnedMeasure_nil b d)]
    exact measurable_openArmCutPinnedMeasure b d []

private instance shortProbeElementaryKernel_isFinite (b : Box) (d : {t : ℝ // 0 < t}) :
    IsFiniteKernel (shortProbeElementaryKernel b d) := by
  obtain ⟨C, hTop, hBound⟩ := bridgeEndpointKernel_bounded b d.property (fun _ ↦ le_rfl (a := (1 : ℝ≥0∞)))
  refine ⟨C, hTop.lt_top, fun e ↦ ?_⟩
  have := isProbabilityMeasure_freePinnedPathLaw b d.property e
  change wholePeriodElementaryPinnedMeasure b d e univ ≤ C
  rw [wholePeriodElementaryPinnedMeasure, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  exact hBound e

private theorem measurable_wholePeriodSlotEndpoints_one (b : Box) (σ : Equiv.Perm (Fin b.particles))
    (s : Bool × Fin b.particles) : Measurable (fun e ↦ wholePeriodSlotEndpoints b 1 σ e s) := by
  have hv (p : Bool × Fin b.particles) : Measurable (fun e ↦ wholePeriodVertexPosition b 1 e p) := by
    simp only [← wholePeriodVertexEquiv_apply]
    exact (measurable_pi_apply p).comp (wholePeriodVertexEquiv b 1).measurable
  exact (measurable_pi_iff.mpr fun _ ↦ hv (MarkedSegment.originalWholePeriodEdge (1⁻¹ * σ) s).1).prodMk
    (measurable_pi_iff.mpr fun _ ↦ hv (MarkedSegment.originalWholePeriodEdge (1⁻¹ * σ) s).2)

private def shortProbeSlotKernel (b : Box) (d : {t : ℝ // 0 < t}) (σ : Equiv.Perm (Fin b.particles))
    (s : Bool × Fin b.particles) : Kernel (LabelledEndpoints b) (ConfigurationPath 1 b.side) :=
  (shortProbeElementaryKernel ⟨1, b.side⟩ d).comap (fun e ↦ wholePeriodSlotEndpoints b 1 σ e s)
    (measurable_wholePeriodSlotEndpoints_one b σ s)

private instance shortProbeSlotKernel_isFinite (b : Box) (d : {t : ℝ // 0 < t})
    (σ : Equiv.Perm (Fin b.particles)) (s : Bool × Fin b.particles) :
    IsFiniteKernel (shortProbeSlotKernel b d σ s) := by
  let := shortProbeElementaryKernel_isFinite ⟨1, b.side⟩ d
  exact Kernel.IsFiniteKernel.comap (shortProbeElementaryKernel ⟨1, b.side⟩ d)
    (measurable_wholePeriodSlotEndpoints_one b σ s)

private def shortProbeJointConfigurations (L : SideLength) (n : ℕ) :
    (Fin n → Torus L) ≃ᵐ (Fin n → Configuration (⟨1, L⟩ : Box)) :=
  MeasurableEquiv.piCongrRight (fun _ : Fin n ↦ (MeasurableEquiv.funUnique (Fin 1) (Torus L)).symm)

private theorem measurePreserving_shortProbeJointConfigurations (L : SideLength) (n : ℕ) :
    MeasurePreserving (shortProbeJointConfigurations L n)
      (Measure.pi fun _ : Fin n ↦ (volume : Measure (Torus L)))
      (Measure.pi fun _ : Fin n ↦ (volume : Measure (Configuration (⟨1, L⟩ : Box)))) := by
  let F := (MeasurableEquiv.funUnique (Fin 1) (Torus L)).symm
  have hF : MeasurePreserving F (volume : Measure (Torus L)) (volume : Measure (Configuration ⟨1, L⟩)) :=
    (volume_preserving_funUnique (Fin 1) (Torus L)).symm _
  refine ⟨(shortProbeJointConfigurations L n).measurable, ?_⟩
  change (Measure.pi (fun _ : Fin n ↦ (volume : Measure (Torus L)))).map (fun y i ↦ F (y i)) = _
  rw [Measure.pi_map_pi (fun _ ↦ hF.measurable.aemeasurable)]
  exact congrArg Measure.pi (funext fun _ ↦ hF.map_eq)

set_option maxHeartbeats 1100000 in
/-- A physical cyclic permutation gives one heat-scaled, pinned diagonal
torus bridge cut into equally timed half-periods, with every winding included. -/
theorem lintegral_freePermutationLoopMeasure_finRotate_cutPinned (b : Box) (d : {t : ℝ // 0 < t})
    (n : ℕ) (hn : (List.replicate n d).length + 1 = 2 * b.particles)
    {f : (Fin ((List.replicate n d).length + 1) → ConfigurationPath 1 b.side) → ℝ≥0∞}
    (hf : Measurable f) :
    let B : Box := ⟨1, b.side⟩
    let lengths := List.replicate n d
    let J := shortProbeCycleSlotIndex hn
    let t := (openArmChainDuration d lengths).val
    (∫⁻ p, f (fun j ↦ (fixedTwoCutChronologicalPaths b d 1 (finRotate b.particles) p).2 (J.symm j))
        ∂freePermutationLoopMeasure b d.val (finRotate b.particles)) =
      ∫⁻ x, bridgeEndpointKernel B t (fun _ ↦ 1) (shortProbeDiagonalEndpoints b.side x) *
        ∫⁻ ω, f (fun j ↦ openArmChainPiece B lengths.length (openArmChainCut B d lengths ω) j)
          ∂freePinnedPathLaw B t (shortProbeDiagonalEndpoints b.side x) := by
  intro B lengths J t
  let I := Fin (lengths.length + 1)
  let R := MeasurableEquiv.piCongrLeft (fun _ : I ↦ ConfigurationPath 1 b.side) J
  let σ := finRotate b.particles
  let F (p : LabelledEndpoints b × WholePeriodPathArray b) := f (R p.2)
  let K := openArmFiniteProductKernel (shortProbeSlotKernel b d σ)
  let Q (e : LabelledEndpoints b) := ∫⁻ a, f (R a) ∂K e
  let V := shortProbeCycleRootJointEquiv b hn
  let A := shortProbeJointConfigurations b.side lengths.length
  let E := V.trans ((MeasurableEquiv.refl (Torus b.side)).prodCongr A)
  have hE : MeasurePreserving E (EndpointVolume b)
      ((volume : Measure (Torus b.side)).prod (Measure.pi fun _ : Fin lengths.length ↦ (volume : Measure (Configuration B)))) :=
    ((MeasurePreserving.id _).prod (measurePreserving_shortProbeJointConfigurations b.side lengths.length)).comp
      (measurePreserving_shortProbeCycleRootJointEquiv b hn)
  have hFR : Measurable (fun a : WholePeriodPathArray b ↦ f (R a)) := hf.comp R.measurable
  have hF : Measurable F := hFR.comp measurable_snd
  have hQ : Measurable Q := (hFR.comp measurable_snd).lintegral_kernel_prod_right' (κ := K)
  have hApply (a : WholePeriodPathArray b) (j : I) : R a j = a (J.symm j) := by
    have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : I ↦ ConfigurationPath 1 b.side)
      J a (J.symm j)
    simpa only [J, Equiv.apply_symm_apply] using h
  have hCanon := lintegral_freePermutationLoopMeasure_chronologicalPaths b d σ hF
  have hPoint (e : LabelledEndpoints b) :
      Q e = ∫⁻ a, f a ∂Measure.pi (openArmFlatPieceMeasureAt B d lengths
        (shortProbeDiagonalEndpoints b.side (E e).1) ((openArmJointCoordinates B lengths.length).symm (E e).2)) := by
    let m (s : Bool × Fin b.particles) := wholePeriodElementaryPinnedMeasure B d (wholePeriodSlotEndpoints b 1 σ e s)
    let m' (j : I) := m (J.symm j)
    have (j : I) : IsFiniteMeasure (m' j) := wholePeriodElementaryPinnedMeasure_isFinite B d _
    have hR : MeasurePreserving R (Measure.pi m) (Measure.pi m') := by
      have h := measurePreserving_piCongrLeft m' J
      have hm : (fun s ↦ m' (J s)) = m := by
        funext s
        simp [m']
      rw [hm] at h
      exact h
    change (∫⁻ a, f (R a) ∂Measure.pi m) = _
    rw [hR.lintegral_comp hf]
    congr 2
    funext j
    rw [openArmFlatPieceMeasureAt_eq_vertices, openArmPieceDuration_replicate, MeasurableEquiv.apply_symm_apply]
    have h := shortProbeCycleSlotEndpoints_eq_flat b hn e (J.symm j)
    change m' j = wholePeriodElementaryPinnedMeasure B d _
    unfold m' m
    congr 1
    have hJ : shortProbeCycleSlotIndex hn (J.symm j) = j := J.apply_symm_apply j
    have hRoot : (E e).1 = (V e).1 := rfl
    have hJoints : (E e).2 = fun i _ ↦ (V e).2 i := by
      funext i z
      rfl
    rw [hRoot, hJoints]
    simpa only [hJ] using h
  calc
    _ = ∫⁻ e, Q e ∂EndpointVolume b := by
      refine (lintegral_congr (fun p ↦ ?_)).trans hCanon
      exact congrArg f (funext fun j ↦ (hApply _ j).symm)
    _ = ∫⁻ q, Q (E.symm q) ∂(volume : Measure (Torus b.side)).prod
        (Measure.pi fun _ : Fin lengths.length ↦ (volume : Measure (Configuration B))) :=
      ((hE.symm E).lintegral_comp hQ).symm
    _ = _ := by
      have hQ' : Measurable (fun q : Torus b.side × (Fin lengths.length → Configuration B) ↦ Q (E.symm q)) :=
        hQ.comp E.symm.measurable
      rw [lintegral_prod _ hQ'.aemeasurable]
      apply lintegral_congr
      intro x
      let e := shortProbeDiagonalEndpoints b.side x
      let pay (p : (Fin lengths.length → Configuration B) × (I → ConfigurationPath 1 b.side)) := f p.2
      have hPay : Measurable pay := hf.comp measurable_snd
      have h := lintegral_openArmCutPinnedMeasure_fin B d lengths e hPay
      rw [openArmCutPinnedMeasure, openArmCutPinnedKernel_apply, lintegral_smul_measure,
        lintegral_map] at h
      · simp only [pay, smul_eq_mul] at h
        refine (lintegral_congr (fun y ↦ ?_)).trans (h.symm.trans ?_)
        · simpa only [E.apply_symm_apply] using hPoint (E.symm (x, y))
        · congr 1
          exact lintegral_congr (fun ω ↦ congrArg f (funext
            (openArmPieceCoordinates_flatten_apply B lengths.length (openArmChainCut B d lengths ω))))
      · exact ((hf.comp (openArmPieceCoordinates B lengths.length).measurable).comp
          (measurable_openArmChainFlatten B lengths.length).snd)
      · exact measurable_openArmChainCut B d lengths

end
end BoseEinstein
