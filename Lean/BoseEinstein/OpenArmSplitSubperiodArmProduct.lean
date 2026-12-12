import BoseEinstein.OpenArmSplitSubperiodTestLocality

/-! # The product of tested physical arms in a split-open slice -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext
open scoped ENNReal Classical

noncomputable section

variable (b : Box) (root : Fin b.particles) (v : Interaction) {r : ℝ}
variable (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))

/-- The exterior data and actual frozen lifted arm records of one branch. -/
abbrev SubperiodSplitFrozenArray := SubperiodSplitRecord b root × (FrozenArm F → SubperiodSplitArm b)

local notation "Z" => SubperiodSplitFrozenArray b root F
local notation "Arm" => SubperiodSplitArm b
local notation "pieces" => (fun d : Fin 2 ↦ subperiodArmPieces F d (subperiodCanonicalAssignment τ σ d)
  (subperiodSplitTrajectory b root r) (measurable_subperiodSplitTrajectory b root r))

/-- Exactly the two single-arm factors in the dynamic slice law, before
the survivor-surface test and interactions with other surviving arms. -/
def subperiodSplitArmWeight (j : RemainingArm F) (p : Z × Arm) : ℝ≥0∞ :=
  (pieces 0).factor subperiodArmInterval v r (.inr (.inl j)) p.1 (fun _ ↦ p.2) *
  (pieces 1).factor subperiodArmInterval v r (.inr (.inl j)) p.1 (fun _ ↦ p.2)

theorem measurable_subperiodSplitArmWeight (j : RemainingArm F) :
    Measurable (subperiodSplitArmWeight b root v (r := r) τ σ F j) := by
  let insert (p : Z × Arm) : Z × (RemainingArm F → Arm) := (p.1, fun _ ↦ p.2)
  have hInsert : Measurable insert := measurable_fst.prodMk (Measurable.of_eval fun _ ↦ measurable_snd)
  have hHalf (d : Fin 2) : Measurable (fun p : Z × Arm ↦
      (pieces d).factor subperiodArmInterval v r (.inr (.inl j)) p.1 (fun _ ↦ p.2)) := by
    change Measurable ((fun p : Z × (RemainingArm F → Arm) ↦
      (pieces d).factor subperiodArmInterval v r (.inr (.inl j)) p.1 p.2) ∘ insert)
    exact ((pieces d).measurable_factor subperiodArmInterval v r (.inr (.inl j))).comp hInsert
  unfold subperiodSplitArmWeight
  exact (hHalf 0).mul (hHalf 1)

theorem subperiodSplitArmWeight_le_one (j : RemainingArm F) (p : Z × Arm) :
    subperiodSplitArmWeight b root v (r := r) τ σ F j p ≤ 1 :=
  mul_le_one' ((pieces 0).factor_le_one subperiodArmInterval v r (.inr (.inl j)) p.1 (fun _ ↦ p.2))
    ((pieces 1).factor_le_one subperiodArmInterval v r (.inr (.inl j)) p.1 (fun _ ↦ p.2))

variable (hr : 0 < r) (x y : Torus b.side)
variable (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
variable (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
variable (S : Finset (Fin b.particles)) (fill : SubperiodSplitArm b)

local notation "geometryData" => subperiodSplitFreezeData b root x y r radius regularity clearance anchorCap visitorCap
local notation "allowed" => OpenArmDynamicFreezeGeometry.allowedArms
  (OpenArmSubperiodFreezeData.dynamicGeometry geometryData baseline) S F
  (OpenArmSubperiodFreezeData.markPosition geometryData)
local notation "κ" => subperiodSplitLiftedKernel b hr root τ σ x y
local notation "weight" => subperiodSplitArmWeight b root v (r := r) τ σ F

/-- The actual tested single-arm measure, retaining the surviving lift. -/
def subperiodSplitTestedArmMeasure (z : Z) (j : RemainingArm F) : Measure Arm :=
  ((κ j.val z.1).restrict (allowed fill z j)).withDensity (fun a ↦ weight j (z, a))

local notation "tested" => subperiodSplitTestedArmMeasure b root v τ σ F hr x y radius regularity clearance
  anchorCap visitorCap baseline S fill

theorem subperiodSplitTestedArmMeasure_le (z : Z) (j : RemainingArm F) : tested z j ≤ κ j.val z.1 := by
  calc
    tested z j ≤ ((κ j.val z.1).restrict (allowed fill z j)).withDensity 1 :=
      withDensity_mono (Filter.Eventually.of_forall fun a ↦
        subperiodSplitArmWeight_le_one b root v τ σ F j (z, a))
    _ = _ := withDensity_one
    _ ≤ _ := Measure.restrict_le_self

instance (z : Z) (j : RemainingArm F) : IsFiniteMeasure (tested z j) :=
  isFiniteMeasure_of_le _ (subperiodSplitTestedArmMeasure_le b root v τ σ F hr x y radius regularity
    clearance anchorCap visitorCap baseline S fill z j)

theorem subperiodSplitTestedArmMeasure_univ_le_one (z : Z) (j : RemainingArm F) :
    tested z j univ ≤ 1 := by
  have h := subperiodSplitTestedArmMeasure_le b root v τ σ F hr x y radius regularity
    clearance anchorCap visitorCap baseline S fill z j
  exact ((Measure.le_iff.mp h) univ MeasurableSet.univ).trans_eq (measure_univ)

/-- The interaction factors are already independent of both root positions.
The tested law depends on those positions only through the candidate's
own endpoint. -/
theorem subperiodSplitTestedArmMeasure_eq (x' y' : Torus b.side) (hRoot : root ∉ F)
    (z : Z) (j : RemainingArm F)
    (hEnd : subperiodSplitMarkPosition b root x y z.1 j.val.1 j.val.2 =
      subperiodSplitMarkPosition b root x' y' z.1 j.val.1 j.val.2) :
    tested z j = subperiodSplitTestedArmMeasure b root v τ σ F hr x' y' radius regularity clearance
      anchorCap visitorCap baseline S fill z j := by
  unfold subperiodSplitTestedArmMeasure
  exact congrArg (fun μ ↦ μ.withDensity (fun a ↦ weight j (z, a)))
    (subperiodSplitRestrictedArmMeasure_eq b root x y x' y' r radius regularity clearance
      anchorCap visitorCap z.1 fill baseline S hRoot z.2 j hr τ σ hEnd)

/-- The survivor kernel appearing verbatim in `subperiodDynamicSliceLaw`. -/
def subperiodSplitSurvivorKernel : Kernel Z (RemainingArm F → Arm) :=
  ((openArmProductKernel (fun j : RemainingArm F ↦ κ j.val)).comap Prod.fst measurable_fst).withDensity
    (fun z u ↦ (univ.pi (allowed fill z)).indicator (fun a ↦ ∏ j, weight j (z, a j)) u)

theorem subperiodSplitSurvivorKernel_apply (z : Z) :
    subperiodSplitSurvivorKernel b root v τ σ F hr x y radius regularity clearance
      anchorCap visitorCap baseline S fill z = Measure.pi (tested z) := by
  have hAllowed (j : RemainingArm F) : MeasurableSet {p : Z × Arm | p.2 ∈ allowed fill p.1 j} :=
    ((geometryData).dynamicGeometry baseline).measurableSet_recordedSectionArmAllowed S F
      (geometryData).markPosition (geometryData).measurable_markPositions fill j
  have hAllowed' (z : Z) (j : RemainingArm F) : MeasurableSet (allowed fill z j) :=
    measurable_prodMk_left (hAllowed j)
  let pass : Set (Z × (RemainingArm F → Arm)) := {p | p.2 ∈ univ.pi (allowed fill p.1)}
  have hPass : MeasurableSet pass := by
    have hSet : pass = ⋂ j, (fun p : Z × (RemainingArm F → Arm) ↦ (p.1, p.2 j)) ⁻¹'
        {p | p.2 ∈ allowed fill p.1 j} := by
      ext p
      simp only [pass, mem_univ_pi, mem_ofPred_eq, mem_iInter, mem_preimage]
    rw [hSet]
    exact MeasurableSet.iInter fun j ↦ (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))
      (hAllowed j)
  let g (p : Z × (RemainingArm F → Arm)) : ℝ≥0∞ := ∏ j, weight j (p.1, p.2 j)
  have hg : Measurable g := Finset.measurable_prod _ fun j _ ↦
    (measurable_subperiodSplitArmWeight b root v τ σ F j).comp
      (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))
  have hd : Measurable (Function.uncurry
      (fun (z : Z) (u : RemainingArm F → Arm) ↦
        (univ.pi (allowed fill z)).indicator (fun a ↦ ∏ j, weight j (z, a j)) u)) := hg.indicator hPass
  have hW (j : RemainingArm F) : Measurable (fun a ↦ weight j (z, a)) :=
    (measurable_subperiodSplitArmWeight b root v τ σ F j).comp measurable_prodMk_left
  have (j : RemainingArm F) : SigmaFinite (κ j.val z.1) := IsFiniteMeasure.toSigmaFinite _
  have (j : RemainingArm F) : IsFiniteMeasure ((κ j.val z.1).withDensity (fun a ↦ weight j (z, a))) := by
    apply isFiniteMeasure_of_le (κ j.val z.1)
    calc
      _ ≤ (κ j.val z.1).withDensity 1 := withDensity_mono (Filter.Eventually.of_forall fun a ↦
        subperiodSplitArmWeight_le_one b root v τ σ F j (z, a))
      _ = _ := withDensity_one
  have (j : RemainingArm F) : SigmaFinite ((κ j.val z.1).withDensity (fun a ↦ weight j (z, a))) :=
    IsFiniteMeasure.toSigmaFinite _
  rw [subperiodSplitSurvivorKernel, Kernel.withDensity_apply _ hd]
  change (Measure.pi (fun j : RemainingArm F ↦ κ j.val z.1)).withDensity _ = _
  rw [← openArm_restrictProduct_withDensity (fun j : RemainingArm F ↦ κ j.val z.1)
    (fun j a ↦ weight j (z, a)) hW (univ.pi (allowed fill z)) (MeasurableSet.univ_pi (hAllowed' z)),
    Measure.restrict_pi_pi]
  congr 1
  funext j
  exact restrict_withDensity (hAllowed' z j) _

/-- The surviving lifted coordinates belonging to labels other than the root. -/
abbrev SubperiodSplitBathArm {I : Type*} (root : I) (F : Finset I) :=
  {j : RemainingArm F // j.val.1 ≠ root}

/-- The product law on the surviving bath is common to all choices of
the two root positions. -/
theorem subperiodSplitTestedBathProduct_eq (x' y' : Torus b.side) (hRoot : root ∉ F) (z : Z) :
    Measure.pi (fun j : SubperiodSplitBathArm root F ↦ tested z j.val) =
      Measure.pi (fun j : SubperiodSplitBathArm root F ↦
        subperiodSplitTestedArmMeasure b root v τ σ F hr x' y' radius regularity clearance
          anchorCap visitorCap baseline S fill z j.val) := by
  apply congrArg Measure.pi
  funext j
  exact subperiodSplitTestedArmMeasure_eq b root v τ σ F hr x y radius regularity clearance
    anchorCap visitorCap baseline S fill x' y' hRoot z j.val
    (subperiodSplitMarkPosition_eq_of_ne_root b root x y x' y' z.1 j.property j.val.val.2)

/-- Identify an actual live root coordinate by its side. -/
def subperiodSplitRootArm {I : Type*} {root : I} {F : Finset I} (hRoot : root ∉ F)
    (s : Fin 2) : RemainingArm F := ⟨(root, s), hRoot⟩

private def subperiodSplitRootArmEquiv {I : Type*} {root : I} {F : Finset I} (hRoot : root ∉ F) :
    Fin 2 ≃ {j : RemainingArm F // ¬ j.val.1 ≠ root} where
  toFun s := ⟨subperiodSplitRootArm hRoot s, not_not_intro rfl⟩
  invFun j := j.val.val.2
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨⟨i, s⟩, _⟩, hi⟩
    have he : i = root := not_not.mp hi
    subst i
    rfl

/-- A bath-only multiplier integrates against the surviving product law
as its bath integral times the two live root masses. -/
theorem lintegral_subperiodSplitBathProduct {I A : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace A]
    {root : I} {F : Finset I} (hRoot : root ∉ F) (μ : RemainingArm F → Measure A)
    [∀ j, IsFiniteMeasure (μ j)] {f : (SubperiodSplitBathArm root F → A) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ u, f (fun j ↦ u j.val) ∂Measure.pi μ) =
      (∫⁻ u, f u ∂Measure.pi (fun j : SubperiodSplitBathArm root F ↦ μ j.val)) *
        (μ (subperiodSplitRootArm hRoot 0) univ * μ (subperiodSplitRootArm hRoot 1) univ) := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : RemainingArm F ↦ A) (fun j ↦ j.val.1 ≠ root)
  let bath := Measure.pi (fun j : SubperiodSplitBathArm root F ↦ μ j.val)
  let roots := Measure.pi (fun j : {j : RemainingArm F // ¬ j.val.1 ≠ root} ↦ μ j.val)
  have hE : MeasurePreserving e (Measure.pi μ) (bath.prod roots) :=
    measurePreserving_piEquivPiSubtypeProd μ (fun j ↦ j.val.1 ≠ root)
  have hMass : roots univ = μ (subperiodSplitRootArm hRoot 0) univ * μ (subperiodSplitRootArm hRoot 1) univ := by
    rw [show roots = Measure.pi (fun j : {j : RemainingArm F // ¬ j.val.1 ≠ root} ↦ μ j.val) from rfl,
      Measure.pi_univ, ← (subperiodSplitRootArmEquiv hRoot).prod_comp (fun j ↦ μ j.val univ), Fin.prod_univ_two]
    rfl
  have hF : Measurable (fun p : (SubperiodSplitBathArm root F → A) ×
      ({j : RemainingArm F // ¬ j.val.1 ≠ root} → A) ↦ f p.1) := hf.comp measurable_fst
  calc
    _ = ∫⁻ p, f p.1 ∂bath.prod roots := hE.lintegral_comp hF
    _ = (∫⁻ u, f u ∂bath) * roots univ := by
      rw [lintegral_prod _ hF.aemeasurable]
      simp only [lintegral_const]
      exact lintegral_mul_const (roots univ) hf
    _ = _ := by rw [hMass]

/-- The multiplier after erasing the two root lifts factors through the
actual slice-law survivor kernel at the recorded bath. -/
theorem lintegral_subperiodSplitSurvivorKernel_bath (z : Z) (hRoot : root ∉ F)
    {f : (SubperiodSplitBathArm root F → Arm) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ u, f (fun j ↦ u j.val) ∂subperiodSplitSurvivorKernel b root v τ σ F hr x y radius regularity clearance
      anchorCap visitorCap baseline S fill z) =
    (∫⁻ u, f u ∂Measure.pi (fun j : SubperiodSplitBathArm root F ↦ tested z j.val)) *
      (tested z (subperiodSplitRootArm hRoot 0) univ * tested z (subperiodSplitRootArm hRoot 1) univ) := by
  rw [subperiodSplitSurvivorKernel_apply]
  exact lintegral_subperiodSplitBathProduct hRoot (tested z) hf

end
end BoseEinstein
