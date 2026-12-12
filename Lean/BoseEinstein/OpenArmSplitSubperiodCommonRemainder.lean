import BoseEinstein.OpenArmSplitSubperiodArmProduct
import BoseEinstein.OpenArmSplitSubperiodRecordDensity

/-! # A common frozen remainder for bath-only tests -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext
open scoped ENNReal Classical

noncomputable section

variable (b : Box) (root : Fin b.particles) (v : Interaction) (l : ℝ) {r : ℝ} (hr : 0 < r)
variable (τ σ : Equiv.Perm (Fin b.particles)) (S F : Finset (Fin b.particles))
variable (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
variable (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
variable (fill : SubperiodSplitArm b)

local notation "Z" => SubperiodSplitFrozenArray b root F
local notation "Arm" => SubperiodSplitArm b
local notation "Live" => RemainingArm F → Arm
local notation "Bath" => SubperiodSplitBathArm root F → Arm
local notation "splitData" => fun x y ↦ subperiodSplitFreezeData b root x y r radius regularity clearance anchorCap visitorCap
local notation "survivor" => fun x y ↦ subperiodSplitSurvivorKernel b root v τ σ F hr x y radius regularity clearance
  anchorCap visitorCap baseline S fill
local notation "tested" => fun x y ↦ subperiodSplitTestedArmMeasure b root v τ σ F hr x y radius regularity clearance
  anchorCap visitorCap baseline S fill
local notation "frozenInteraction" => subperiodSplitFrozenInteraction b root r fill τ σ v l

/-- The unweighted exterior and frozen lifts at the two specified endpoints. -/
def subperiodSplitFrozenReference (x y : Torus b.side) : Measure Z :=
  subperiodSplitRecordLaw b root τ σ x y l ⊗ₘ
    openArmProductKernel (fun j : FrozenArm F ↦ subperiodSplitLiftedKernel b hr root τ σ x y j.val)

local notation "reference" => subperiodSplitFrozenReference b root l hr τ σ F

/-- The reference for a surviving root is common to all endpoint pairs. -/
theorem subperiodSplitFrozenReference_eq (hl : 0 < l) (hRoot : root ∉ F) (x y x' y' : Torus b.side) :
    reference x y = reference x' y' :=
  subperiodSplitFrozenPrior_eq b hl hr root τ σ x y x' y' F hRoot

/-- The single root-side factor uses its free heat, clearance, and the
mass of its allowed weighted pinned arm at that endpoint. -/
def subperiodSplitRootSideWeight (hRoot : root ∉ F) (d : Fin 2) (z : Z) (t : Torus b.side) : ℝ≥0∞ :=
  subperiodSplitRootHeat b root τ σ S r clearance d z.1 t *
    (tested t t) z (subperiodSplitRootArm hRoot d) univ

local notation "rootSide" => subperiodSplitRootSideWeight b root v hr τ σ S F radius regularity clearance
  anchorCap visitorCap baseline fill

private theorem subperiodSplitRootTestedMass_eq (hRoot : root ∉ F) (z : Z) (x y : Torus b.side) (d : Fin 2) :
    (tested x y) z (subperiodSplitRootArm hRoot d) univ =
      (tested (subperiodHalfAt (x, y) d) (subperiodHalfAt (x, y) d)) z (subperiodSplitRootArm hRoot d) univ := by
  apply congrArg (fun μ : Measure Arm ↦ μ univ)
  apply subperiodSplitTestedArmMeasure_eq b root v τ σ F hr x y radius regularity clearance
    anchorCap visitorCap baseline S fill _ _ hRoot z (subperiodSplitRootArm hRoot d)
  change subperiodSplitMarkPosition b root x y z.1 root d = _
  simp only [subperiodSplitRootArm, subperiodSplitMarkPosition_root]
  fin_cases d <;> rfl

/-- Record validity, common free heat, frozen interaction and the integral
of the specified test against the common tested bath measure. -/
def subperiodSplitCommonBathWeight (f : Z × Bath → ℝ≥0∞) (z : Z) : ℝ≥0∞ :=
  (if subperiodSplitCommonValid b root r radius regularity clearance anchorCap visitorCap baseline fill S F z then
    subperiodSplitCommonHeat b root τ σ l r z.1 * frozenInteraction z else 0) *
    ∫⁻ u, f (z, u) ∂Measure.pi (fun j : SubperiodSplitBathArm root F ↦ (tested 0 0) z j.val)

local notation "commonWeight" => subperiodSplitCommonBathWeight b root v l hr τ σ S F radius regularity clearance
  anchorCap visitorCap baseline fill

/-- The branch weight after integrating the live lifted array with the
specified test on its bath coordinates. -/
def subperiodSplitBathBranchDensity (f : Z × Bath → ℝ≥0∞) (x y : Torus b.side) (z : Z) : ℝ≥0∞ :=
  let D := splitData x y
  let G := D.dynamicGeometry baseline
  ((G.validRecords S F D.markPosition fill).indicator
      (fun q ↦ subperiodSplitHeat b root τ σ x y l r q.1 * frozenInteraction q) z) *
    ∫⁻ u, f (z, fun j ↦ u j.val) ∂(survivor x y) z

local notation "branchWeight" => subperiodSplitBathBranchDensity b root v l hr τ σ S F radius regularity clearance
  anchorCap visitorCap baseline fill

/-- The exact mixed-endpoint branch density is a product of two root-side
weights over one record coefficient. -/
theorem subperiodSplitBathBranchDensity_eq {f : Z × Bath → ℝ≥0∞} (hf : Measurable f)
    (hS : root ∈ S) (hRoot : root ∉ F) (x y : Torus b.side) (z : Z) :
    branchWeight f x y z = commonWeight f z * (rootSide hRoot 0 z x * rootSide hRoot 1 z y) := by
  have hRecord := subperiodSplit_indicatorFrozenDensity_eq b root r radius regularity clearance
    anchorCap visitorCap baseline fill τ σ v l x y hS hRoot z
  have hArm := lintegral_subperiodSplitSurvivorKernel_bath b root v τ σ F hr x y radius regularity clearance
    anchorCap visitorCap baseline S fill z hRoot (f := fun u ↦ f (z, u)) (hf.comp measurable_prodMk_left)
  have hBath := subperiodSplitTestedBathProduct_eq b root v τ σ F hr x y radius regularity clearance
    anchorCap visitorCap baseline S fill 0 0 hRoot z
  have hLeft := subperiodSplitRootTestedMass_eq b root v hr τ σ S F radius regularity clearance
    anchorCap visitorCap baseline fill hRoot z x y 0
  have hRight := subperiodSplitRootTestedMass_eq b root v hr τ σ S F radius regularity clearance
    anchorCap visitorCap baseline fill hRoot z x y 1
  change (tested x y) z (subperiodSplitRootArm hRoot 0) univ =
    (tested x x) z (subperiodSplitRootArm hRoot 0) univ at hLeft
  change (tested x y) z (subperiodSplitRootArm hRoot 1) univ =
    (tested y y) z (subperiodSplitRootArm hRoot 1) univ at hRight
  unfold subperiodSplitBathBranchDensity subperiodSplitCommonBathWeight subperiodSplitRootSideWeight
  dsimp only at hRecord hLeft hRight ⊢
  rw [hRecord, hArm, hBath, hLeft, hRight]
  ac_rfl

/-- The product of the two diagonal densities equals the product of their
crossed densities at every common remainder record. -/
theorem subperiodSplitBathBranchDensity_diagonal_mul {f : Z × Bath → ℝ≥0∞} (hf : Measurable f)
    (hS : root ∈ S) (hRoot : root ∉ F) (x y : Torus b.side) (z : Z) :
    branchWeight f x x z * branchWeight f y y z = branchWeight f x y z * branchWeight f y x z := by
  simp only [subperiodSplitBathBranchDensity_eq b root v l hr τ σ S F radius regularity clearance
    anchorCap visitorCap baseline fill hf hS hRoot]
  ac_rfl

/-- The diagonal affinity can be evaluated as the geometric mean of the
crossed densities on the same common reference measure. -/
theorem lintegral_subperiodSplitBathBranch_affinity_eq {f : Z × Bath → ℝ≥0∞} (hf : Measurable f)
    (hS : root ∈ S) (hRoot : root ∉ F) (x y : Torus b.side) :
    (∫⁻ z, (branchWeight f x x z * branchWeight f y y z) ^ (1 / 2 : ℝ) ∂reference 0 0) =
    ∫⁻ z, (branchWeight f x y z * branchWeight f y x z) ^ (1 / 2 : ℝ) ∂reference 0 0 := by
  apply lintegral_congr
  intro z
  rw [subperiodSplitBathBranchDensity_diagonal_mul b root v l hr τ σ S F radius regularity clearance
    anchorCap visitorCap baseline fill hf hS hRoot x y z]

/-- The physical slice before mutual surviving-arm interactions, weighted
by a test of the bath lifts and the frozen record. -/
def subperiodSplitBathBranchLaw (f : Z × Bath → ℝ≥0∞) (x y : Torus b.side) : Measure (Z × Live) :=
  let D := splitData x y
  let G := D.dynamicGeometry baseline
  (((reference x y).restrict (G.validRecords S F D.markPosition fill)).withDensity
      (fun z ↦ subperiodSplitHeat b root τ σ x y l r z.1 * frozenInteraction z) ⊗ₘ (survivor x y)).withDensity
    (fun p ↦ f (p.1, fun j ↦ p.2 j.val))

local notation "branchLaw" => subperiodSplitBathBranchLaw b root v l hr τ σ S F radius regularity clearance
  anchorCap visitorCap baseline fill

/-- The exact two-half mutual interaction appearing in the dynamic slice. -/
def subperiodSplitMutualInteractionWeight (p : Z × Live) : ℝ≥0∞ :=
  let assign := subperiodCanonicalAssignment τ σ
  let path := subperiodSplitTrajectory b root r
  let factor (d : Fin 2) := (subperiodArmPieces F d (assign d) path
    (measurable_subperiodSplitTrajectory b root r)).factor subperiodArmInterval v r
  (∏ e, factor 0 (.inr (.inr e)) p.1 p.2) * ∏ e, factor 1 (.inr (.inr e)) p.1 p.2

/-- For any physical branch whose mutual interaction factors through the
bath array, the bath-branch law is the exact original slice. -/
theorem subperiodSplitSliceLaw_eq_bathBranchLaw (f : Z × Bath → ℝ≥0∞) (x y : Torus b.side)
    (hBath : ∀ p : Z × Live, subperiodSplitMutualInteractionWeight b root v (r := r) τ σ F p =
      f (p.1, fun j ↦ p.2 j.val)) :
    subperiodSplitSliceLaw b v l hr root τ σ x y ((splitData x y).dynamicGeometry baseline) S F fill =
      branchLaw f x y := by
  have h : subperiodSplitMutualInteractionWeight b root v (r := r) τ σ F =
      fun p : Z × Live ↦ f (p.1, fun j ↦ p.2 j.val) := funext hBath
  unfold subperiodSplitBathBranchLaw
  rw [← h]
  unfold subperiodSplitSliceLaw subperiodDynamicSliceLaw
  dsimp only
  simp only [subperiodSplitFrozenInteraction, ← mul_assoc]
  rfl

private theorem measurable_subperiodSplitFrozenInteraction : Measurable (frozenInteraction : Z → ℝ≥0∞) := by
  let insert (z : Z) : Z × Live := (z, fun _ ↦ fill)
  have hInsert : Measurable insert := measurable_id.prodMk measurable_const
  have hExt (d : Fin 2) : Measurable (fun z : Z ↦
      interactionPathWeight b v l (subperiodOpenRootExterior b root z.1 d)) :=
    (measurable_interactionPathWeight b v l).comp ((measurable_pi_apply d).comp
      ((measurable_subperiodOpenRootExterior b root).comp measurable_fst))
  let pieces (d : Fin 2) := subperiodArmPieces F d (subperiodCanonicalAssignment τ σ d)
    (subperiodSplitTrajectory b root r) (measurable_subperiodSplitTrajectory b root r)
  have hFrozen (d : Fin 2) : Measurable (fun z : Z ↦
      (pieces d).factor subperiodArmInterval v r (.inl ()) z (fun _ ↦ fill)) := by
    change Measurable ((fun p : Z × Live ↦ (pieces d).factor subperiodArmInterval v r (.inl ()) p.1 p.2) ∘ insert)
    exact ((pieces d).measurable_factor subperiodArmInterval v r (.inl ())).comp hInsert
  unfold subperiodSplitFrozenInteraction
  exact ((hExt 0).mul (hExt 1)).mul ((hFrozen 0).mul (hFrozen 1))

private theorem subperiodSplitSurvivorKernel_isFinite (x y : Torus b.side) : IsFiniteKernel (survivor x y) := by
  unfold subperiodSplitSurvivorKernel
  apply Kernel.isFiniteKernel_withDensity_of_bounded _ ENNReal.one_ne_top
  intro z u
  exact (indicator_le_self' (fun _ _ ↦ bot_le) u).trans
    (Finset.prod_le_one fun j _ ↦ subperiodSplitArmWeight_le_one b root v τ σ F j (z, u j))

/-- Projecting the weighted branch onto the frozen record gives its
pointwise density with respect to a single reference for every endpoint pair. -/
theorem map_subperiodSplitBathBranchLaw_fst (hl : 0 < l) {f : Z × Bath → ℝ≥0∞} (hf : Measurable f)
    (hRoot : root ∉ F) (x y : Torus b.side) :
    (branchLaw f x y).map Prod.fst = (reference 0 0).withDensity (branchWeight f x y) := by
  let D := splitData x y
  let G := D.dynamicGeometry baseline
  let V := G.validRecords S F D.markPosition fill
  let H (z : Z) := subperiodSplitHeat b root τ σ x y l r z.1 * frozenInteraction z
  let J (p : Z × Live) := f (p.1, fun j ↦ p.2 j.val)
  let K := survivor x y
  let μ := reference x y
  have hV : MeasurableSet V := G.measurableSet_recordedSectionValid S F D.markPosition D.measurable_markPositions fill
  have hH : Measurable H := ((measurable_subperiodSplitHeat b root τ σ x y l r).comp measurable_fst).mul
    (measurable_subperiodSplitFrozenInteraction b root v l τ σ F fill)
  have hJ : Measurable J := hf.comp (measurable_fst.prodMk (Measurable.of_eval fun j ↦
    (measurable_pi_apply j.val).comp measurable_snd))
  have : IsFiniteKernel K := subperiodSplitSurvivorKernel_isFinite b root v hr τ σ S F radius regularity clearance
    anchorCap visitorCap baseline fill x y
  have hI : Measurable (fun z ↦ ∫⁻ u, J (z, u) ∂K z) := hJ.lintegral_kernel_prod_right'
  have : IsFiniteMeasure (subperiodSplitRecordLaw b root τ σ x y l) :=
    subperiodSplitRecordLaw_isFinite b root τ σ x y hl
  have : IsFiniteMeasure μ := by unfold μ subperiodSplitFrozenReference; infer_instance
  have : IsFiniteMeasure (μ.restrict V) := isFiniteMeasure_of_le μ Measure.restrict_le_self
  have : SigmaFinite (μ.restrict V) := IsFiniteMeasure.toSigmaFinite _
  have : SFinite (μ.restrict V) := instSFiniteOfSigmaFinite
  have : SFinite ((μ.restrict V).withDensity H) := Measure.withDensity.instSFinite
  rw [← subperiodSplitFrozenReference_eq b root l hr τ σ F hl hRoot x y 0 0]
  change (((((μ.restrict V).withDensity H) ⊗ₘ K).withDensity J).map Prod.fst) = _
  ext E hE
  have hPre : Prod.fst ⁻¹' E = E ×ˢ (univ : Set Live) := by ext p; simp
  rw [Measure.map_apply measurable_fst hE, hPre, withDensity_apply _ (hE.prod MeasurableSet.univ),
    Measure.setLIntegral_compProd hJ hE MeasurableSet.univ]
  simp only [Measure.restrict_univ]
  rw [← withDensity_indicator hV,
    setLIntegral_withDensity_eq_setLIntegral_mul μ (hH.indicator hV) hI hE, withDensity_apply _ hE]
  rfl

/-- The integrated mixed-endpoint branch weight is the product of the two
root-side weights integrated against the common recorded bath coefficient. -/
theorem subperiodSplitBathBranchLaw_mass_eq (hl : 0 < l) {f : Z × Bath → ℝ≥0∞} (hf : Measurable f)
    (hS : root ∈ S) (hRoot : root ∉ F) (x y : Torus b.side) :
    branchLaw f x y univ =
      ∫⁻ z, commonWeight f z * (rootSide hRoot 0 z x * rootSide hRoot 1 z y) ∂reference 0 0 := by
  have hMap := map_subperiodSplitBathBranchLaw_fst b root v l hr τ σ S F radius regularity clearance
    anchorCap visitorCap baseline fill hl hf hRoot x y
  rw [← show (branchLaw f x y).map Prod.fst univ = branchLaw f x y univ from by
    rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ],
    hMap, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact lintegral_congr (subperiodSplitBathBranchDensity_eq b root v l hr τ σ S F radius regularity clearance
    anchorCap visitorCap baseline fill hf hS hRoot x y)

end
end BoseEinstein
