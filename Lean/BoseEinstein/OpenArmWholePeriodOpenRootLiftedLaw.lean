import BoseEinstein.OpenArmWholePeriodOpenRootStitchedLaw
import BoseEinstein.OpenArmWholePeriodPhysicalFreezeLaw

/-! The exact whole-period open law with tagged physical winding records. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory Set OAI.HardSphere
open scoped ENNReal

open private map_exteriorLiftKernel from BoseEinstein.OpenArmWholePeriodExteriorLifts

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

abbrev OpenRootLiftedSample (root : s.Active) :=
  s.OpenRootExposedArray root × (s.ExteriorLiftArray × ((s.Active × Fin 2) → s.FreezeArm))

private def openRootExteriorLiftKernel [Fintype s.Exterior] (root : s.Active) (x : Torus b.side) :
    Kernel (s.OpenRootExposedArray root) s.ExteriorLiftArray :=
  s.exteriorLiftKernel.comap
    (fun z ↦ (s.splitRootExposed root).symm (x, z)) ((s.splitRootExposed root).symm.measurable.comp measurable_prodMk_left)

private instance [Fintype s.Exterior] (root : s.Active) (x : Torus b.side) :
    IsFiniteKernel (s.openRootExteriorLiftKernel root x) := by
  unfold openRootExteriorLiftKernel
  infer_instance

/-- Lift one pinned arm with its physical tag, original clock and branch
orientation. Its root position is chosen independently on each side. -/
def openRootLiftedArmKernel (root : s.Active) (x y : Torus b.side) (j : s.Active × Fin 2) :
    Kernel (s.OpenRootExposedArray root) s.FreezeArm :=
  (s.freezeArmKernel j).comap
    (fun z ↦ ((s.splitRootExposed root).symm ((if (s.freezeArmIndex j).2 then y else x), z), fun _ ↦ 0))
    (((s.splitRootExposed root).symm.measurable.comp measurable_prodMk_left).prodMk measurable_const)

instance (root : s.Active) (x y : Torus b.side) (j : s.Active × Fin 2) :
    IsMarkovKernel (s.openRootLiftedArmKernel root x y j) := by
  unfold openRootLiftedArmKernel
  infer_instance

theorem map_openRootLiftedArmKernel_chronological (root : s.Active) (x y : Torus b.side)
    (j : s.Active × Fin 2) (z : s.OpenRootExposedArray root) :
    (s.openRootLiftedArmKernel root x y j z).map (s.chronologicalFreezeArm (s.freezeArmIndex j)) =
      freePinnedPathLaw ⟨1, b.side⟩ s.armDuration.val (s.openRootArmPins root x y z (s.freezeArmIndex j)) := by
  rw [openRootLiftedArmKernel, Kernel.comap_apply, s.map_freezeArmKernel_chronological]
  rfl

private def openRootLiftedProductKernel [Fintype s.Exterior] (root : s.Active) (x y : Torus b.side) :
    Kernel (s.OpenRootExposedArray root) (s.ExteriorLiftArray × ((s.Active × Fin 2) → s.FreezeArm)) :=
  (s.openRootExteriorLiftKernel root x).prod (openArmProductKernel (s.openRootLiftedArmKernel root x y))

private instance [Fintype s.Exterior] (root : s.Active) (x y : Torus b.side) :
    IsFiniteKernel (s.openRootLiftedProductKernel root x y) := by
  unfold openRootLiftedProductKernel
  infer_instance

def openRootLiftedReference [Fintype s.Exposed] [Fintype s.Exterior] (root : s.Active) (x y : Torus b.side) :
    Measure (s.OpenRootLiftedSample root) :=
  (s.rootRemovedExposedVolume root) ⊗ₘ s.openRootLiftedProductKernel root x y

private def projectOpenRootArmArray (ω : (s.Active × Fin 2) → s.FreezeArm) : s.ArmArray :=
  fun a ↦ s.chronologicalFreezeArm a (ω (s.freezeArmIndex.symm a))

private theorem measurable_projectOpenRootArmArray : Measurable s.projectOpenRootArmArray :=
  measurable_pi_iff.mpr fun a ↦ (s.measurable_chronologicalFreezeArm a).comp (measurable_pi_apply _)

private theorem map_openRootLiftedArmArray (root : s.Active) (x y : Torus b.side) (z : s.OpenRootExposedArray root) :
    (openArmProductKernel (s.openRootLiftedArmKernel root x y) z).map s.projectOpenRootArmArray =
      Measure.pi (fun a ↦ freePinnedPathLaw ⟨1, b.side⟩ s.armDuration.val (s.openRootArmPins root x y z a)) := by
  let π := MeasurableEquiv.piCongrLeft (fun _ : s.Arm ↦ ConfigurationPath 1 b.side) s.freezeArmIndex
  let φ (ω : (s.Active × Fin 2) → s.FreezeArm) (j : s.Active × Fin 2) :=
    s.chronologicalFreezeArm (s.freezeArmIndex j) (ω j)
  let μ (a : s.Arm) := freePinnedPathLaw ⟨1, b.side⟩ s.armDuration.val (s.openRootArmPins root x y z a)
  let _ (a : s.Arm) : IsProbabilityMeasure (μ a) := isProbabilityMeasure_freePinnedPathLaw _ s.armDuration.property _
  have hφ : Measurable φ := measurable_pi_iff.mpr fun j ↦
    (s.measurable_chronologicalFreezeArm _).comp (measurable_pi_apply j)
  have hπ : MeasurePreserving π (Measure.pi fun j ↦ μ (s.freezeArmIndex j)) (Measure.pi μ) :=
    measurePreserving_piCongrLeft μ s.freezeArmIndex
  have hΦ : (Measure.pi (fun j ↦ s.openRootLiftedArmKernel root x y j z)).map φ =
      Measure.pi (fun j ↦ μ (s.freezeArmIndex j)) := by
    rw [show φ = fun ω j ↦ s.chronologicalFreezeArm (s.freezeArmIndex j) (ω j) from rfl,
      Measure.pi_map_pi (fun j ↦ (s.measurable_chronologicalFreezeArm (s.freezeArmIndex j)).aemeasurable)]
    exact congrArg Measure.pi (funext fun j ↦ s.map_openRootLiftedArmKernel_chronological root x y j z)
  have hComp : s.projectOpenRootArmArray = π ∘ φ := by
    funext ω a
    simp [projectOpenRootArmArray, π, φ, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  change (Measure.pi (fun j ↦ s.openRootLiftedArmKernel root x y j z)).map _ = Measure.pi μ
  rw [hComp, ← Measure.map_map π.measurable hφ, hΦ, hπ.map_eq]

def projectOpenRootLiftedSample (root : s.Active) (p : s.OpenRootLiftedSample root) : s.OpenRootStitchedSample root :=
  (p.1, s.projectExteriorArray p.2.1, s.projectOpenRootArmArray p.2.2)

theorem measurable_projectOpenRootLiftedSample (root : s.Active) : Measurable (s.projectOpenRootLiftedSample root) :=
  measurable_fst.prodMk ((s.measurable_projectExteriorArray.prodMap s.measurable_projectOpenRootArmArray).comp measurable_snd)

/-- Erasing winds and arm tags recovers exactly the whole-arm reference,
including the independent two endpoints at the eligible root. -/
theorem measurePreserving_projectOpenRootLiftedSample [Fintype s.Exposed] [Fintype s.Exterior]
    (root : s.Active) (x y : Torus b.side) :
    MeasurePreserving (s.projectOpenRootLiftedSample root) (s.openRootLiftedReference root x y)
      ((s.rootRemovedExposedVolume root) ⊗ₘ s.openRootStitchedKernel root x y) := by
  let φ := Prod.map s.projectExteriorArray s.projectOpenRootArmArray
  have hφ := s.measurable_projectExteriorArray.prodMap s.measurable_projectOpenRootArmArray
  have hK : (s.openRootLiftedProductKernel root x y).map φ = s.openRootStitchedKernel root x y := by
    ext z : 1
    rw [Kernel.map_apply _ hφ, openRootLiftedProductKernel, Kernel.prod_apply, ← Measure.map_prod_map _ _
      s.measurable_projectExteriorArray s.measurable_projectOpenRootArmArray,
      openRootExteriorLiftKernel, Kernel.comap_apply, map_exteriorLiftKernel, s.map_openRootLiftedArmArray,
      s.openRootStitchedKernel_apply]
  refine ⟨s.measurable_projectOpenRootLiftedSample root, ?_⟩
  change ((s.rootRemovedExposedVolume root) ⊗ₘ s.openRootLiftedProductKernel root x y).map (Prod.map id φ) = _
  rw [← Measure.compProd_map hφ, hK]

def openRootLiftedWeight (root : s.Active) (v : Interaction) (x y : Torus b.side) : s.OpenRootLiftedSample root → ℝ≥0∞ :=
  s.openRootStitchedWeight root v x y ∘ s.projectOpenRootLiftedSample root

theorem measurable_openRootLiftedWeight (root : s.Active) (v : Interaction) (x y : Torus b.side) :
    Measurable (s.openRootLiftedWeight root v x y) :=
  (s.measurable_openRootStitchedWeight root v x y).comp (s.measurable_projectOpenRootLiftedSample root)

def openRootLiftedLaw [Fintype s.Exposed] [Fintype s.Exterior] (root : s.Active)
    (v : Interaction) (x y : Torus b.side) : Measure (s.OpenRootLiftedSample root) :=
  (s.openRootLiftedReference root x y).withDensity (s.openRootLiftedWeight root v x y)

/-- The physical lifted records project to the exact open kernel law
without changing any branch weight. -/
theorem map_openRootLiftedLaw_reconstruct [Fintype s.Exposed] [Fintype s.Exterior] (root : s.Active)
    (v : Interaction) (x y : Torus b.side) :
    (s.openRootLiftedLaw root v x y).map (s.reconstructOpenRoot root ∘ s.projectOpenRootLiftedSample root) =
      wholePeriodOpenRootChronologicalLaw b v s.halfTime (s.RootName root) s.first s.second x y := by
  rw [← Measure.map_map (s.measurable_reconstructOpenRoot root) (s.measurable_projectOpenRootLiftedSample root),
    openRootLiftedLaw, openRootLiftedWeight,
    map_withDensity_comp_of_preserving (s.measurePreserving_projectOpenRootLiftedSample root x y)
      (s.measurable_openRootStitchedWeight root v x y)]
  exact s.map_openRootStitchedLaw_reconstruct root v x y

end
end BoseEinstein.OpenArmWholePeriodStitch
