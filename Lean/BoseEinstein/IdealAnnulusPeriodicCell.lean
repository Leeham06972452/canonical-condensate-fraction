import BoseEinstein.IdealAnnulusSmoothTrials
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Transport of compactly supported cell waves to the torus

A wave supported strictly inside the fundamental coordinate cube
extends smoothly through the periodic boundary. Its derivatives inside
the cube are the ordinary Euclidean derivatives.
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- The open position chart of the fundamental torus cube. -/
def fundamentalConfigurationInterior (b : Box) : Set (LiftedConfiguration b) :=
  {X | ∀ i j, 0 < X i j ∧ X i j < b.side.val}

theorem isOpen_fundamentalConfigurationInterior (b : Box) :
    IsOpen (fundamentalConfigurationInterior b) := by
  rw [show fundamentalConfigurationInterior b =
    ⋂ i : Fin b.particles, ⋂ j : Fin 3, {X : LiftedConfiguration b | 0 < X i j ∧ X i j < b.side.val} by
    ext X; simp only [fundamentalConfigurationInterior, mem_ofPred_eq, mem_iInter]]
  refine isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦ ?_
  have hi : Continuous (fun X : LiftedConfiguration b ↦ X i) := continuous_apply i
  have hj : Continuous (fun x : Fin 3 → ℝ ↦ x j) := continuous_apply j
  exact (isOpen_lt continuous_const (hj.comp hi)).inter (isOpen_lt (hj.comp hi) continuous_const)

private theorem continuous_projectConfiguration (b : Box) :
    Continuous (projectConfiguration b) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  have hi : Continuous (fun Y : LiftedConfiguration b ↦ Y i) := continuous_apply i
  have hj : Continuous (fun Y : Fin 3 → ℝ ↦ Y j) := continuous_apply j
  exact (AddCircle.continuous_mk' b.side.val).comp (hj.comp hi)

/-- Compactly supported Euclidean waves are read through the fundamental
coordinate chart to give waves on the position torus. -/
def extendConfigurationCellWave (b : Box) (F : LiftedConfiguration b → ℂ) :
    Configuration b → ℂ := F ∘ liftConfiguration b

private theorem lift_projectConfiguration_of_mem_interior (b : Box) (Y : LiftedConfiguration b)
    (hY : Y ∈ fundamentalConfigurationInterior b) :
    liftConfiguration b (projectConfiguration b Y) = Y := by
  funext i j
  exact liftedCoordinate_project_of_mem_Ico b.side ⟨(hY i j).1.le, (hY i j).2⟩

private theorem projectConfiguration_affine_branch (b : Box) (X Y Z : LiftedConfiguration b)
    (hY : projectConfiguration b Y = projectConfiguration b X) :
    projectConfiguration b (Z - X + Y) = projectConfiguration b Z := by
  funext i j
  have h := congrFun (congrFun hY i) j
  change (Y i j : AddCircle b.side.val) = (X i j : AddCircle b.side.val) at h
  change ((Z i j - X i j + Y i j : ℝ) : AddCircle b.side.val) = (Z i j : AddCircle b.side.val)
  rw [AddCircle.coe_add, AddCircle.coe_sub, h, sub_add_cancel]

/-- The topological support of the extended wave is contained in the
projection of the Euclidean support. -/
theorem tsupport_extendConfigurationCellWave_subset (b : Box) {F : LiftedConfiguration b → ℂ}
    (hF : HasCompactSupport F) :
    tsupport (extendConfigurationCellWave b F) ⊆ projectConfiguration b '' tsupport F := by
  refine closure_minimal ?_ (hF.image (continuous_projectConfiguration b)).isClosed
  intro X hX
  refine ⟨liftConfiguration b X, ?_, project_liftConfiguration b X⟩
  exact subset_closure hX

private theorem eventuallyEq_extendConfigurationCellWave_zero (b : Box) {F : LiftedConfiguration b → ℂ}
    (hc : HasCompactSupport F) (hs : tsupport F ⊆ fundamentalConfigurationInterior b)
    (X : LiftedConfiguration b)
    (hX : liftConfiguration b (projectConfiguration b X) ∉ fundamentalConfigurationInterior b) :
    (fun Z ↦ extendConfigurationCellWave b F (projectConfiguration b Z)) =ᶠ[𝓝 X] fun _ ↦ 0 := by
  let K := projectConfiguration b '' tsupport F
  have hK : IsClosed K := (hc.image (continuous_projectConfiguration b)).isClosed
  have hnot : projectConfiguration b X ∉ K := by
    rintro ⟨Y, hY, hproj⟩
    apply hX
    rw [← hproj, lift_projectConfiguration_of_mem_interior b Y (hs hY)]
    exact hs hY
  have hn : (projectConfiguration b) ⁻¹' Kᶜ ∈ 𝓝 X :=
    ((hK.isOpen_compl).preimage (continuous_projectConfiguration b)).mem_nhds hnot
  filter_upwards [hn] with Z hZ
  have hz : liftConfiguration b (projectConfiguration b Z) ∉ tsupport F := by
    intro h
    exact hZ ⟨_, h, project_liftConfiguration b _⟩
  change F (liftConfiguration b (projectConfiguration b Z)) = 0
  exact image_eq_zero_of_notMem_tsupport hz

/-- A smooth Euclidean wave with compact support in the open fundamental
cell gives a smooth periodic lift. -/
theorem contDiff_extendConfigurationCellWave (b : Box) {F : LiftedConfiguration b → ℂ}
    (hF : ContDiff ℝ smoothOrder F) (hc : HasCompactSupport F)
    (hs : tsupport F ⊆ fundamentalConfigurationInterior b) :
    ContDiff ℝ smoothOrder (fun X ↦ extendConfigurationCellWave b F (projectConfiguration b X)) := by
  rw [contDiff_iff_contDiffAt]
  intro X
  let Y := liftConfiguration b (projectConfiguration b X)
  by_cases hY : Y ∈ fundamentalConfigurationInterior b
  · let A (Z : LiftedConfiguration b) := Z - X + Y
    have hA : ContDiff ℝ smoothOrder A := (contDiff_id.sub contDiff_const).add contDiff_const
    have hAX : A X = Y := by dsimp only [A]; rw [sub_self, zero_add]
    have hn : A ⁻¹' fundamentalConfigurationInterior b ∈ 𝓝 X := by
      apply ((isOpen_fundamentalConfigurationInterior b).preimage hA.continuous).mem_nhds
      change A X ∈ fundamentalConfigurationInterior b
      rwa [hAX]
    apply (hF.comp hA).contDiffAt.congr_of_eventuallyEq
    filter_upwards [hn] with Z hZ
    have hproj : projectConfiguration b (A Z) = projectConfiguration b Z :=
      projectConfiguration_affine_branch b X Y Z (project_liftConfiguration b _)
    change F (liftConfiguration b (projectConfiguration b Z)) = F (A Z)
    rw [← hproj, lift_projectConfiguration_of_mem_interior b (A Z) hZ]
  · exact contDiffAt_const.congr_of_eventuallyEq (eventuallyEq_extendConfigurationCellWave_zero b hc hs X hY)

/-- The Cartesian form derivative of an extended wave is the Euclidean
derivative evaluated at the chosen position lift. -/
theorem coordinateDerivative_extendConfigurationCellWave (b : Box) {F : LiftedConfiguration b → ℂ}
    (hc : HasCompactSupport F) (hs : tsupport F ⊆ fundamentalConfigurationInterior b)
    (p : Direction b) (X : Configuration b) :
    coordinateDerivative b (extendConfigurationCellWave b F) p X =
      fderiv ℝ F (liftConfiguration b X) (Pi.single p.1 (Pi.single p.2 1)) := by
  let Y := liftConfiguration b X
  let G (Z : LiftedConfiguration b) := extendConfigurationCellWave b F (projectConfiguration b Z)
  let e : LiftedConfiguration b := Pi.single p.1 (Pi.single p.2 1)
  change fderiv ℝ G Y e = fderiv ℝ F Y e
  by_cases hY : Y ∈ fundamentalConfigurationInterior b
  · have hEq : G =ᶠ[𝓝 Y] F := by
      filter_upwards [(isOpen_fundamentalConfigurationInterior b).mem_nhds hY] with Z hZ
      change F (liftConfiguration b (projectConfiguration b Z)) = F Z
      rw [lift_projectConfiguration_of_mem_interior b Z hZ]
    rw [hEq.fderiv_eq]
  · have hY' : liftConfiguration b (projectConfiguration b Y) ∉ fundamentalConfigurationInterior b := by
      simpa only [Y, project_liftConfiguration] using hY
    have hEq : G =ᶠ[𝓝 Y] fun _ ↦ 0 := eventuallyEq_extendConfigurationCellWave_zero b hc hs Y hY'
    have hnot : Y ∉ tsupport F := fun h ↦ hY (hs h)
    rw [hEq.fderiv_eq, fderiv_fun_const, Pi.zero_apply, fderiv_of_notMem_tsupport ℝ hnot]

theorem measurePreserving_liftedCoordinate (L : SideLength) :
    MeasurePreserving (liftedCoordinate L) (volume : Measure (AddCircle L.val))
      ((volume : Measure ℝ).restrict (Ico 0 L.val)) := by
  let HI := (AddCircle.equivIoc L.val 0 : AddCircle L.val ≃ Ioc 0 (0 + L.val))
  let H (x : AddCircle L.val) := (HI x : ℝ)
  have h : MeasurePreserving H (volume : Measure (AddCircle L.val))
      ((volume : Measure ℝ).restrict (Ioc 0 (0 + L.val))) :=
    (measurePreserving_subtype_coe measurableSet_Ioc).comp (AddCircle.measurePreserving_equivIoc L.val)
  have hz : (volume : Measure (AddCircle L.val)) {0} = 0 := by
    have hproj (x : AddCircle L.val) : (H x : AddCircle L.val) = x := HI.symm_apply_apply x
    have hval : H (0 : AddCircle L.val) = L.val := by
      have hm : L.val ∈ Ioc 0 (0 + L.val) := ⟨L.property, by simp⟩
      have hv : H (L.val : AddCircle L.val) = L.val := by
        dsimp only [H, HI]
        rw [AddCircle.equivIoc_coe_eq hm]
      simpa only [AddCircle.coe_period] using hv
    have hS : H ⁻¹' ({L.val} : Set ℝ) = {0} := by
      ext x
      simp only [mem_preimage, mem_singleton_iff]
      constructor
      · intro hx
        rw [← hproj x, hx, AddCircle.coe_period]
      · intro hx
        rwa [hx]
    rw [← hS, ← Measure.map_apply h.measurable (measurableSet_singleton _), h.map_eq,
      Measure.restrict_apply (measurableSet_singleton _)]
    exact measure_mono_null inter_subset_left (measure_singleton _)
  have heq : liftedCoordinate L =ᵐ[(volume : Measure (AddCircle L.val))] H := by
    have hn : ∀ᵐ x : AddCircle L.val ∂volume, x ≠ 0 := compl_mem_ae_iff.2 hz
    filter_upwards [hn] with x hx
    have hlift : (liftedCoordinate L x : AddCircle L.val) = x := project_liftedCoordinate L x
    have hne : liftedCoordinate L x ≠ 0 := by
      intro hz
      apply hx
      rw [hz, AddCircle.coe_zero] at hlift
      exact hlift.symm
    have hmem : liftedCoordinate L x ∈ Ioc 0 (0 + L.val) :=
      ⟨(liftedCoordinate_mem_Ico L x).1.lt_of_ne hne.symm,
        by simpa only [zero_add] using (liftedCoordinate_mem_Ico L x).2.le⟩
    have hEq : H x = liftedCoordinate L x := by
      dsimp only [H, HI]
      conv_lhs => rw [← hlift, AddCircle.equivIoc_coe_eq hmem]
    exact hEq.symm
  refine ⟨(AddCircle.measurableEquivIco L.val 0).measurable.subtype_coe, ?_⟩
  rw [Measure.map_congr heq, h.map_eq]
  simp only [zero_add]
  exact Measure.restrict_congr_set Ico_ae_eq_Ioc.symm

/-- The half-open fundamental position cube, with no repeated torus points. -/
def fundamentalConfigurationBox (b : Box) : Set (LiftedConfiguration b) :=
  univ.pi (fun _ ↦ univ.pi (fun _ ↦ Ico 0 b.side.val))

/-- The coordinate lift preserves the product measure on the torus and
Lebesgue measure restricted to the fundamental cube. -/
theorem measurePreserving_liftConfiguration (b : Box) :
    MeasurePreserving (liftConfiguration b) (volume : Measure (Configuration b))
      ((volume : Measure (LiftedConfiguration b)).restrict (fundamentalConfigurationBox b)) := by
  let S : Set (Fin 3 → ℝ) := univ.pi (fun _ ↦ Ico 0 b.side.val)
  let F (x : Torus b.side) (j : Fin 3) := liftedCoordinate b.side (x j)
  have hF : MeasurePreserving F (volume : Measure (Torus b.side)) ((volume : Measure (Fin 3 → ℝ)).restrict S) := by
    change MeasurePreserving F (Measure.pi fun _ : Fin 3 ↦ (volume : Measure (AddCircle b.side.val)))
      ((Measure.pi fun _ : Fin 3 ↦ (volume : Measure ℝ)).restrict S)
    dsimp only [S]
    rw [Measure.restrict_pi_pi]
    exact measurePreserving_pi _ _ (fun _ ↦ measurePreserving_liftedCoordinate b.side)
  change MeasurePreserving (fun X i ↦ F (X i)) (Measure.pi fun _ : Fin b.particles ↦
    (volume : Measure (Torus b.side)))
    ((Measure.pi fun _ : Fin b.particles ↦ (volume : Measure (Fin 3 → ℝ))).restrict (univ.pi fun _ ↦ S))
  rw [Measure.restrict_pi_pi]
  exact measurePreserving_pi _ _ (fun _ ↦ hF)

/-- The integral of an extended cell wave is its integral on the
Euclidean fundamental cube. -/
theorem integral_comp_liftConfiguration_eq (b : Box) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : LiftedConfiguration b → E} (hF : AEStronglyMeasurable F
      ((volume : Measure (LiftedConfiguration b)).restrict (fundamentalConfigurationBox b))) :
    (∫ x, F (liftConfiguration b x) ∂(volume : Measure (Configuration b))) =
      ∫ Y in fundamentalConfigurationBox b, F Y := by
  have h := measurePreserving_liftConfiguration b
  have hmeas : AEStronglyMeasurable F ((volume : Measure (Configuration b)).map (liftConfiguration b)) :=
    h.map_eq.symm ▸ hF
  rw [← h.map_eq]
  exact (integral_map h.measurable.aemeasurable hmeas).symm

end
end BoseEinstein
