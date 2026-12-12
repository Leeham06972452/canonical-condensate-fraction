import BoseEinstein.OpenArmWholePeriodCutoffTests
import BoseEinstein.OpenArmConditionalGibbs

/-! # Exact cutoff in the actual tested whole-period survivor laws -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped ENNReal BigOperators

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (F : Finset s.Active)
variable [Fintype s.Exposed] [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm]
variable (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "Z" => s.PhysicalFreezeBranchRecord F
local notation "A" => s.FreezeArm
local notation "U" => RemainingArm F → A
local notation "geom" => s.physicalFreezeGeometry r reg clearance cap visitors fill
local notation "allowed" => OpenArmLocalVertexFreezeGeometry.allowedArms geom Finset.univ F s.physicalFreezeEnds fill
local notation "weight" => s.physicalFreezeUnaryDensity F v

theorem measurableSet_physicalAllowed (j : RemainingArm F) :
    MeasurableSet {p : Z × A | p.2 ∈ allowed p.1 j} :=
  (geom).measurableSet_recordedSectionArmAllowed Finset.univ F s.physicalFreezeEnds s.measurable_physicalFreezeEnds fill j

/-- Each actual surviving trajectory is tested against the fixed frozen
record, including its individual physical weight. -/
def physicalFreezeTestedArmMeasure (z : Z) (j : RemainingArm F) : Measure A :=
  ((s.liftedFreezeArmKernel j.val z.1).restrict (allowed z j)).withDensity (fun a ↦ weight j (z, a))

local notation "tested" => s.physicalFreezeTestedArmMeasure F v r reg clearance cap visitors fill

omit [Fintype s.Exposed] [DiscreteMeasurableSpace s.Arm] in
theorem physicalFreezeTestedArmMeasure_le (z : Z) (j : RemainingArm F) :
    tested z j ≤ s.liftedFreezeArmKernel j.val z.1 := by
  calc
    _ ≤ ((s.liftedFreezeArmKernel j.val z.1).restrict (allowed z j)).withDensity 1 :=
      withDensity_mono (Filter.Eventually.of_forall fun a ↦ s.physicalFreezeUnaryDensity_le_one F v j (z, a))
    _ = _ := withDensity_one
    _ ≤ _ := Measure.restrict_le_self

instance (z : Z) (j : RemainingArm F) : IsFiniteMeasure (tested z j) :=
  isFiniteMeasure_of_le _ (s.physicalFreezeTestedArmMeasure_le F v r reg clearance cap visitors fill z j)

/-- The conditional kernel that occurs verbatim in `physicalFreezeBranchLaw`. -/
def physicalFreezeSurvivorKernel : Kernel Z U :=
  ((openArmProductKernel (fun j : RemainingArm F ↦ s.liftedFreezeArmKernel j.val)).comap Prod.fst measurable_fst).withDensity
    (fun z u ↦ (univ.pi (allowed z)).indicator (fun a ↦ ∏ j, weight j (z, a j)) u)

local notation "survivor" => s.physicalFreezeSurvivorKernel F v r reg clearance cap visitors fill

private theorem measurable_survivorWeight :
    Measurable (fun p : Z × U ↦ (univ.pi (allowed p.1)).indicator (fun a ↦ ∏ j, weight j (p.1, a j)) p.2) := by
  let T : Set (Z × U) := {p | p.2 ∈ univ.pi (allowed p.1)}
  have hT : MeasurableSet T := by
    have hEq : T = ⋂ j, (fun p : Z × U ↦ (p.1, p.2 j)) ⁻¹' {p : Z × A | p.2 ∈ allowed p.1 j} := by
      ext p
      simp [T]
    rw [hEq]
    exact MeasurableSet.iInter fun j ↦ (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))
      (s.measurableSet_physicalAllowed F r reg clearance cap visitors fill j)
  let g (p : Z × U) : ℝ≥0∞ := ∏ j, weight j (p.1, p.2 j)
  have hg : Measurable g := Finset.measurable_prod _ fun j _ ↦
    (s.measurable_physicalFreezeUnaryDensity F v j).comp
      (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))
  exact hg.indicator hT

instance : IsFiniteKernel survivor := by
  unfold physicalFreezeSurvivorKernel
  apply Kernel.isFiniteKernel_withDensity_of_bounded _ ENNReal.one_ne_top
  intro z u
  exact (indicator_le_self' (fun _ _ ↦ bot_le) u).trans
    (Finset.prod_le_one fun j _ ↦ s.physicalFreezeUnaryDensity_le_one F v j (z, u j))

theorem physicalFreezeSurvivorKernel_apply (z : Z) : survivor z = Measure.pi (tested z) := by
  let μ (j : RemainingArm F) := s.liftedFreezeArmKernel j.val z.1
  let w (j : RemainingArm F) (a : A) := weight j (z, a)
  have hAllowed (j : RemainingArm F) : MeasurableSet (allowed z j) := measurable_prodMk_left (x := z)
    (s.measurableSet_physicalAllowed F r reg clearance cap visitors fill j)
  have hW (j : RemainingArm F) : Measurable (w j) :=
    (s.measurable_physicalFreezeUnaryDensity F v j).comp measurable_prodMk_left
  have (j : RemainingArm F) : IsProbabilityMeasure (μ j) := inferInstanceAs (IsProbabilityMeasure (s.liftedFreezeArmKernel j.val z.1))
  have (j : RemainingArm F) : SigmaFinite (μ j) := IsFiniteMeasure.toSigmaFinite _
  have (j : RemainingArm F) : IsFiniteMeasure ((μ j).withDensity (w j)) := by
    apply isFiniteMeasure_of_le (μ j)
    calc
      _ ≤ (μ j).withDensity 1 := withDensity_mono (Filter.Eventually.of_forall fun a ↦ s.physicalFreezeUnaryDensity_le_one F v j (z, a))
      _ = _ := withDensity_one
  have (j : RemainingArm F) : SigmaFinite ((μ j).withDensity (w j)) := IsFiniteMeasure.toSigmaFinite _
  rw [physicalFreezeSurvivorKernel, Kernel.withDensity_apply _ (s.measurable_survivorWeight F v r reg clearance cap visitors fill)]
  change (Measure.pi μ).withDensity _ = _
  rw [← openArm_restrictProduct_withDensity μ w hW (univ.pi (allowed z)) (MeasurableSet.univ_pi hAllowed),
    Measure.restrict_pi_pi]
  apply congrArg Measure.pi
  funext j
  exact restrict_withDensity (hAllowed j) _

/-- The bounded-degree product is the exact mutual density almost surely
under the actual tested survivor kernel, including zero-mass fibres. -/
theorem physicalFreezeMutualDensity_eq_cutoff_ae (hRange : confinementRange v ≤ r) (z : Z) :
    ∀ᵐ u ∂survivor z,
      s.physicalFreezeMutualDensity F v (z, u) = ∏ e ∈ s.freezeCutoffEdges F r cap z.1.1,
        ENNReal.ofReal (1 - s.freezeMutualDeficit F v e (fun j ↦ u j.val)) := by
  rw [s.physicalFreezeSurvivorKernel_apply]
  have hEach (j : RemainingArm F) : ∀ᵐ a ∂tested z j,
      openArmPhysicalAnchor b.side a = s.observedFreezeAnchor F z.1.1 j ∧ a ∈ allowed z j := by
    have hP := (s.liftedFreezeArmKernel_anchor_ae F z.1 j).mono (fun _ h ↦ h.2)
    have hRef : ∀ᵐ a ∂tested z j, openArmPhysicalAnchor b.side a = s.observedFreezeAnchor F z.1.1 j :=
      (Measure.absolutelyContinuous_of_le (s.physicalFreezeTestedArmMeasure_le F v r reg clearance cap visitors fill z j)).ae_le hP
    have hT : MeasurableSet (allowed z j) := measurable_prodMk_left (x := z)
      (s.measurableSet_physicalAllowed F r reg clearance cap visitors fill j)
    have hAC : tested z j ≪ (s.liftedFreezeArmKernel j.val z.1).restrict (allowed z j) := withDensity_absolutelyContinuous _ _
    exact hRef.and (hAC.ae_le (ae_restrict_mem hT))
  have hAll : ∀ᵐ a ∂Measure.pi (tested z), ∀ j,
      openArmPhysicalAnchor b.side (a j) = s.observedFreezeAnchor F z.1.1 j ∧ a j ∈ allowed z j := by
    rw [ae_all_iff]
    intro j
    exact (Measure.quasiMeasurePreserving_eval (tested z) j).ae (hEach j)
  filter_upwards [hAll] with u hu
  have hTests (j : RemainingArm F) := s.confinement_and_cap_of_physicalAllowed F r reg clearance cap visitors fill
    z j (u j) (hu j).1 (hu j).2
  exact s.physicalFreezeMutualDensity_eq_cutoff_product F v r cap hRange z u
    (fun j ↦ (hu j).1) (fun j ↦ (hTests j).1) (fun j ↦ (hTests j).2)

end
end BoseEinstein.OpenArmWholePeriodStitch
