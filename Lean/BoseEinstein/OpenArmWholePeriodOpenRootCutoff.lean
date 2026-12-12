import BoseEinstein.OpenArmWholePeriodOpenRootFreezeLaw
import BoseEinstein.OpenArmWholePeriodCutoffBranchMeasure

/-! The original bounded-degree cutoff remains exact after opening an eligible root. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory Set OAI.HardSphere OpenArmFreezeContext
open scoped ENNReal Classical

open private attachFreezeRecord measurable_attachFreezeRecord openRootBathReference
  from BoseEinstein.OpenArmWholePeriodOpenRootFreezeLaw

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)
variable [Fintype s.Exterior]

/-- The split endpoint changes neither anchor nor the original
50r occupancy test. -/
theorem confinement_and_cap_of_openRootAllowed (root : s.Active) (x y : Torus b.side)
    (r reg clearance : ℝ) (cap visitors : ℕ) (F : Finset s.Active) (fill : s.FreezeArm)
    (z : s.OpenRootFreezeRecord root F) (j : RemainingArm F) (a : s.FreezeArm)
    (hAnchor : openArmPhysicalAnchor b.side a = s.observedFreezeAnchor F (attachFreezeRecord s root x F z).1.1 j)
    (hAllowed : a ∈ (s.openRootPhysicalFreezeGeometry root x r reg clearance cap visitors fill).allowedArms
      Finset.univ F (s.openRootPhysicalFreezeEnds root x y) fill z j) :
    a.2.2.2 ∈ openArmConfined s.armDuration.val a.2.1 a.2.2.1 (10 * r) ∧
      (s.freezeAnchorNeighbors F r (attachFreezeRecord s root x F z).1.1 j).card ≤ cap := by
  let G := s.openRootPhysicalFreezeGeometry root x r reg clearance cap visitors fill
  let ends := s.openRootPhysicalFreezeEnds root x y z.1
  let D := splitArmRecord F ends z.2 (fun _ ↦ fill)
  let C := G.recordedContext z.1 F ends fill z.2
  let p := (a, ends j.val.1 j.val.2)
  have hPass : ¬ C.initialArmBad p := (hAllowed (Finset.mem_univ _)).1
  have hConf : ¬ C.armUnconfined a := fun h ↦ hPass (Or.inr (Or.inl h))
  have hCount : ¬ C.anchorCap < (C.originalAnchors.filter (C.anchorNeighbor a)).card :=
    fun h ↦ hPass (Or.inr (Or.inr (Or.inr (Or.inl h))))
  refine ⟨not_not.mp hConf, ?_⟩
  refine (Finset.card_le_card_of_injOn s.physicalFreezeAnchor (t := C.originalAnchors.filter (C.anchorNeighbor a))
    ?_ (fun _ _ _ _ h ↦ s.physicalFreezeAnchor_injective h)).trans (Nat.le_of_not_gt hCount)
  intro j' hj'
  let z' := attachFreezeRecord s root x F z
  have hDist : torusDistance b.side (s.observedFreezeAnchor F z'.1.1 j) ((s.freezePins j' z'.1.1).1 0) ≤ 50 * r :=
    (Finset.mem_filter.mp hj').2
  refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j', Finset.mem_univ _, rfl⟩, ?_⟩
  change s.physicalFreezeVertexPhase (s.physicalFreezeAnchor a.1) =
      s.physicalFreezeVertexPhase (s.physicalFreezeAnchor j') ∧
    torusDistance b.side (openArmPhysicalAnchor b.side a)
      (s.physicalFreezeVertex (z'.1, D) (s.physicalFreezeAnchor j')) ≤ 50 * r
  rw [s.physicalFreezeAnchor_phase, s.physicalFreezeAnchor_phase, s.physicalFreezeVertex_anchor, hAnchor]
  exact ⟨rfl, hDist⟩

omit [Fintype s.Exterior] in
private theorem openRootFreezeArmKernel_anchor_ae (root : s.Active) (x y : Torus b.side)
    (F : Finset s.Active) (z : s.OpenRootFreezeRecord root F) (j : RemainingArm F) :
    ∀ᵐ a ∂s.openRootFreezeArmKernel root x y j.val z.1,
      openArmPhysicalAnchor b.side a = s.observedFreezeAnchor F (attachFreezeRecord s root x F z).1.1 j := by
  let a := s.freezeArmIndex j.val
  let w := if a.2 then y else x
  let e : s.ExposedArray := (s.splitRootExposed root).symm (w, z.1.1)
  have h := s.freezeArmKernel_pins_ae j.val (e, fun _ ↦ 0)
  have hEq : (s.freezePins a e).1 0 = s.observedFreezeAnchor F (attachFreezeRecord s root x F z).1.1 j := by
    change (s.freezePins a ((s.splitRootExposed root).symm (w, z.1.1))).1 0 =
      (s.freezePins a ((s.splitRootExposed root).symm (x, z.1.1))).1 0
    rw [s.freezePins_insertRootExposed, s.freezePins_insertRootExposed]
  exact h.mono (fun _ ha ↦ ha.2.1.trans hEq)

variable (root : s.Active) (v : Interaction) (x y : Torus b.side) (r reg clearance : ℝ)
variable (cap visitors : ℕ) (F : Finset s.Active) (fill : s.FreezeArm)
variable [DiscreteMeasurableSpace s.Arm]

local notation "Geom" => s.openRootPhysicalFreezeGeometry root x r reg clearance cap visitors fill
local notation "ends" => s.openRootPhysicalFreezeEnds root x y
local notation "Allow" => OpenArmLocalVertexFreezeGeometry.allowedArms Geom Finset.univ F ends fill
local notation "Weight" => s.openRootFreezeUnaryDensity root v x F
local notation "Z" => s.OpenRootFreezeRecord root F
local notation "U" => RemainingArm F → s.FreezeArm

private def openRootSurvivorWeight (p : Z × U) : ℝ≥0∞ :=
  (univ.pi (Allow p.1)).indicator (fun a ↦ ∏ j, Weight j (p.1, a j)) p.2

private theorem measurable_openRootSurvivorWeight :
    Measurable (s.openRootSurvivorWeight root v x y r reg clearance cap visitors F fill) := by
  have hAllowed (j : RemainingArm F) : MeasurableSet {p : Z × s.FreezeArm | p.2 ∈ Allow p.1 j} :=
    (Geom).measurableSet_recordedSectionArmAllowed Finset.univ F ends (s.measurable_openRootPhysicalFreezeEnds root x y) fill j
  have hTest : MeasurableSet {p : Z × U | p.2 ∈ univ.pi (Allow p.1)} := by
    rw [show {p : Z × U | p.2 ∈ univ.pi (Allow p.1)} = ⋂ j,
        (fun p : Z × U ↦ (p.1, p.2 j)) ⁻¹' {p : Z × s.FreezeArm | p.2 ∈ Allow p.1 j} by ext p; simp]
    exact MeasurableSet.iInter fun j ↦ (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd)) (hAllowed j)
  have hMult : Measurable (fun p : Z × U ↦ ∏ j, Weight j (p.1, p.2 j)) :=
    Finset.measurable_prod _ fun j _ ↦ (s.measurable_openRootFreezeUnaryDensity root v x F j).comp
      (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))
  exact hMult.indicator hTest

/-- The survivor kernel for the actual open frozen branch. -/
def openRootFreezeSurvivorKernel : Kernel Z U :=
  ((openArmProductKernel (fun j : RemainingArm F ↦ s.openRootFreezeArmKernel root x y j.val)).comap Prod.fst measurable_fst).withDensity
    (Function.curry (s.openRootSurvivorWeight root v x y r reg clearance cap visitors F fill))

private theorem openRootFreezeSurvivorKernel_apply (z : Z) :
    s.openRootFreezeSurvivorKernel root v x y r reg clearance cap visitors F fill z =
      (Measure.pi (fun j : RemainingArm F ↦ s.openRootFreezeArmKernel root x y j.val z.1)).withDensity
        (fun a ↦ s.openRootSurvivorWeight root v x y r reg clearance cap visitors F fill (z, a)) := by
  have h : Measurable (Function.uncurry (Function.curry (s.openRootSurvivorWeight root v x y r reg clearance cap visitors F fill))) := by
    simpa only [Function.uncurry_curry] using
      s.measurable_openRootSurvivorWeight root v x y r reg clearance cap visitors F fill
  unfold openRootFreezeSurvivorKernel
  rw [Kernel.withDensity_apply _ h, Kernel.comap_apply]
  rfl

instance : IsFiniteKernel (s.openRootFreezeSurvivorKernel root v x y r reg clearance cap visitors F fill) := by
  unfold openRootFreezeSurvivorKernel
  apply Kernel.isFiniteKernel_withDensity_of_bounded _ ENNReal.one_ne_top
  intro z w
  change (univ.pi (Allow z)).indicator (fun a ↦ ∏ j, Weight j (z, a j)) w ≤ 1
  exact (indicator_le_self' (fun _ _ ↦ bot_le) w).trans (Finset.prod_le_one (fun j _ ↦
    s.physicalFreezeUnaryDensity_le_one F v j (attachFreezeRecord s root x F z, w j)))

def openRootFreezeCutoffDensity (root : s.Active) (v : Interaction) (x : Torus b.side)
    (r : ℝ) (cap : ℕ) (F : Finset s.Active) (p : s.OpenRootFreezeBranch root F) : ℝ≥0∞ :=
  s.physicalFreezeCutoffDensity F v r cap (attachFreezeRecord s root x F p.1, p.2)

omit [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm] in
theorem measurable_openRootFreezeCutoffDensity :
    Measurable (s.openRootFreezeCutoffDensity root v x r cap F) :=
  (s.measurable_physicalFreezeCutoffDensity F v r cap).comp
    ((measurable_attachFreezeRecord s root x F).prodMap measurable_id)

/-- The original mutual factor equals the physical bounded-degree cutoff
almost everywhere under the exact open survivor kernel. -/
theorem openRootFreezeMutualDensity_eq_cutoff_ae (hRange : confinementRange v ≤ r) (z : Z) :
    ∀ᵐ a ∂s.openRootFreezeSurvivorKernel root v x y r reg clearance cap visitors F fill z,
      s.openRootFreezeMutualDensity root v x F (z, a) = s.openRootFreezeCutoffDensity root v x r cap F (z, a) := by
  rw [s.openRootFreezeSurvivorKernel_apply root v x y r reg clearance cap visitors F fill]
  let μ := Measure.pi (fun j : RemainingArm F ↦ s.openRootFreezeArmKernel root x y j.val z.1)
  let W (a : U) := s.openRootSurvivorWeight root v x y r reg clearance cap visitors F fill (z, a)
  have hW : Measurable W := (s.measurable_openRootSurvivorWeight root v x y r reg clearance cap visitors F fill).comp
    measurable_prodMk_left
  have hAllowed : ∀ᵐ a ∂μ.withDensity W, a ∈ univ.pi (Allow z) := by
    apply (ae_withDensity_iff hW).mpr
    filter_upwards with a h
    by_contra ha
    exact h (Set.indicator_of_notMem ha _)
  let z' := attachFreezeRecord s root x F z
  have hAnchors : ∀ᵐ a ∂μ.withDensity W, ∀ j, openArmPhysicalAnchor b.side (a j) = s.observedFreezeAnchor F z'.1.1 j := by
    apply (withDensity_absolutelyContinuous μ W).ae_le
    change ∀ᵐ a : U ∂μ, ∀ j, openArmPhysicalAnchor b.side (a j) = s.observedFreezeAnchor F z'.1.1 j
    rw [ae_all_iff]
    intro j
    exact (Measure.quasiMeasurePreserving_eval (fun j : RemainingArm F ↦ s.openRootFreezeArmKernel root x y j.val z.1) j).ae
      (s.openRootFreezeArmKernel_anchor_ae root x y F z j)
  filter_upwards [hAllowed, hAnchors] with a ha hAnch
  have hTests (j : RemainingArm F) := s.confinement_and_cap_of_openRootAllowed root x y r reg clearance cap visitors F fill
    z j (a j) (hAnch j) (ha j (mem_univ j))
  exact s.physicalFreezeMutualDensity_eq_cutoff_product F v r cap hRange z' a hAnch
    (fun j ↦ (hTests j).1) (fun j ↦ (hTests j).2)

variable [Fintype s.Exposed]

/-- The actual reopened branch retains its exact frozen and unary
factors and may use the physical cutoff density for its mutual factor. -/
theorem openRootFreezeBranchLaw_eq_cutoff (hRange : confinementRange v ≤ r) :
    let κ := s.openRootFreezeArmKernel root x y
    let record := openRootBathReference s root x ⊗ₘ openArmProductKernel (fun j : FrozenArm F ↦ κ j.val)
    let μ := (record.restrict (OpenArmLocalVertexFreezeGeometry.validRecords Geom Finset.univ F ends fill)).withDensity
      (s.openRootFreezeRecordDensity root v x y F fill)
    s.openRootFreezeBranchLaw root v x y r reg clearance cap visitors F fill =
      (μ ⊗ₘ s.openRootFreezeSurvivorKernel root v x y r reg clearance cap visitors F fill).withDensity
        (s.openRootFreezeCutoffDensity root v x r cap F) := by
  intro κ record μ
  change (μ ⊗ₘ s.openRootFreezeSurvivorKernel root v x y r reg clearance cap visitors F fill).withDensity
    (s.openRootFreezeMutualDensity root v x F) = _
  apply withDensity_congr_ae
  apply Measure.ae_compProd_of_ae_ae (measurableSet_eq_fun (s.measurable_openRootFreezeMutualDensity root v x F)
    (s.measurable_openRootFreezeCutoffDensity root v x r cap F))
  exact Filter.Eventually.of_forall (s.openRootFreezeMutualDensity_eq_cutoff_ae root v x y r reg clearance cap visitors F fill hRange)

end
end BoseEinstein.OpenArmWholePeriodStitch
