import BoseEinstein.OpenArmCanonicalSubperiodLiftedLaw
import BoseEinstein.OpenArmSubperiodOpenRootPinnedArray

/-! # The physical lifted subperiod ensemble at separate open-root endpoints -/
namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open OpenArmFreezeContext
open scoped ENNReal

noncomputable section

abbrev SubperiodSplitRecord (b : Box) (root : Fin b.particles) :=
  SubperiodEndpointRecord b (SubperiodOpenRootEndpointData b root)

abbrev SubperiodSplitArm (b : Box) := OpenArmPhysicalArm (Fin b.particles × Fin 2)

/-- Phase zero uses the same bath labels on both sides and inserts the given
root position into its own half-branch. -/
def subperiodSplitMarkPosition (b : Box) (root : Fin b.particles) (x y : Torus b.side)
    (z : SubperiodSplitRecord b root) (i : Fin b.particles) (d : Fin 2) : Torus b.side :=
  (splitRootConfiguration b root).symm (subperiodHalfAt (x, y) d, z.1.2) i

theorem measurable_subperiodSplitMarkPosition (b : Box) (root : Fin b.particles) (x y : Torus b.side)
    (i : Fin b.particles) (d : Fin 2) :
    Measurable (fun z ↦ subperiodSplitMarkPosition b root x y z i d) :=
  (measurable_pi_apply i).comp ((splitRootConfiguration b root).symm.measurable.comp
    (measurable_const.prodMk measurable_fst.snd))

@[simp] theorem subperiodSplitMarkPosition_root (b : Box) (root : Fin b.particles) (x y : Torus b.side)
    (z : SubperiodSplitRecord b root) (d : Fin 2) :
    subperiodSplitMarkPosition b root x y z root d = subperiodHalfAt (x, y) d := by
  change ((splitRootConfiguration b root) ((splitRootConfiguration b root).symm
    (subperiodHalfAt (x, y) d, z.1.2))).1 = _
  rw [MeasurableEquiv.apply_symm_apply]

theorem subperiodSplitMarkPosition_bath (b : Box) (root : Fin b.particles) (x y : Torus b.side)
    (z : SubperiodSplitRecord b root) (j : {i : Fin b.particles // i ≠ root}) (d : Fin 2) :
    subperiodSplitMarkPosition b root x y z j.val d = z.1.2 j := by
  change ((splitRootConfiguration b root) ((splitRootConfiguration b root).symm
    (subperiodHalfAt (x, y) d, z.1.2))).2 j = _
  rw [MeasurableEquiv.apply_symm_apply]

/-- In the split layout the root has two vertex identifiers. Every other
mark has a single vertex read from the common bath configuration. -/
def subperiodSplitFreezeData (b : Box) (root : Fin b.particles) (x y : Torus b.side)
    (armTime radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ) :
    OpenArmSubperiodFreezeData (SubperiodSplitRecord b root) (Fin b.particles) (Fin b.particles) b.side where
  duration := armTime
  r := radius
  u := regularity
  clearance := clearance
  anchorCap := anchorCap
  visitorCap := visitorCap
  anchorPosition z j := (subperiodHalfAt z.2 j.2).1 j.1
  markPosition := subperiodSplitMarkPosition b root x y
  markVertexSide i d := if i = root then d else 0
  markPosition_eq_vertex := by
    intro z i d
    by_cases hi : i = root
    · simp only [hi, ite_true]
    · have h (d' : Fin 2) := subperiodSplitMarkPosition_bath b root x y z ⟨i, hi⟩ d'
      exact (h _).trans (h d).symm
  measurable_anchorPosition j := (measurable_pi_apply j.1).comp
    ((measurable_subperiodHalfAt j.2).fst.comp measurable_snd)
  measurable_markPosition i d := measurable_subperiodSplitMarkPosition b root x y i d

/-- The exterior prior includes the midpoint and common bath endpoint
configuration together with the two exterior trajectories. -/
def subperiodSplitRecordLaw (b : Box) (root : Fin b.particles) (τ σ : Equiv.Perm (Fin b.particles))
    (x y : Torus b.side) (l : ℝ) : Measure (SubperiodSplitRecord b root) :=
  subperiodEndpointRecordLaw b (subperiodOpenRootPins b root τ x) (subperiodOpenRootPins b root σ y)
    (measurable_subperiodOpenRootPins b root τ x) (measurable_subperiodOpenRootPins b root σ y)
    ((volume : Measure (Configuration b)).prod (volume : Measure (BathConfiguration b root))) l

theorem subperiodSplitRecordLaw_isFinite (b : Box) (root : Fin b.particles) (τ σ : Equiv.Perm (Fin b.particles))
    (x y : Torus b.side) {l : ℝ} (hl : 0 < l) : IsFiniteMeasure (subperiodSplitRecordLaw b root τ σ x y l) := by
  have := subperiodEndpointRecordKernel_isFinite b (subperiodOpenRootPins b root τ x) (subperiodOpenRootPins b root σ y)
    (measurable_subperiodOpenRootPins b root τ x) (measurable_subperiodOpenRootPins b root σ y) hl
  unfold subperiodSplitRecordLaw subperiodEndpointRecordLaw
  infer_instance

def subperiodSplitArmPins (b : Box) (root : Fin b.particles) (τ σ : Equiv.Perm (Fin b.particles))
    (x y : Torus b.side) (j : Fin b.particles × Fin 2) : SubperiodSplitRecord b root → LabelledEndpoints ⟨1, b.side⟩ :=
  subperiodEndpointArmPins b (subperiodOpenRootPins b root τ x) (subperiodOpenRootPins b root σ y)
    (subperiodCanonicalAssignment τ σ) j

theorem measurable_subperiodSplitArmPins (b : Box) (root : Fin b.particles) (τ σ : Equiv.Perm (Fin b.particles))
    (x y : Torus b.side) (j : Fin b.particles × Fin 2) : Measurable (subperiodSplitArmPins b root τ σ x y j) :=
  measurable_subperiodEndpointArmPins b (subperiodOpenRootPins b root τ x) (subperiodOpenRootPins b root σ y)
    (measurable_subperiodOpenRootPins b root τ x) (measurable_subperiodOpenRootPins b root σ y)
    (subperiodCanonicalAssignment τ σ) j

theorem subperiodSplitArmPins_eq_observed (b : Box) (root : Fin b.particles) (τ σ : Equiv.Perm (Fin b.particles))
    (x y : Torus b.side) (j : Fin b.particles × Fin 2) (z : SubperiodSplitRecord b root) :
    subperiodSplitArmPins b root τ σ x y j z =
      (fun _ ↦ (subperiodHalfAt z.2 j.2).1 (subperiodCanonicalAnchorTag τ σ j).1,
        fun _ ↦ subperiodSplitMarkPosition b root x y z j.1 j.2) := by
  rcases j with ⟨i, d⟩
  fin_cases d <;> simp [subperiodSplitArmPins, subperiodEndpointArmPins,
    subperiodCanonicalAnchorTag, subperiodCanonicalAssignment, subperiodHalfAt, openArmSingletonEndpoints,
    subperiodOpenRootPins, subperiodSplitMarkPosition, relabelConfiguration_apply]
  rw [show (1 : Fin 2) = (0 : Fin 1).succ from rfl]
  simp only [Fin.cases_succ, relabelConfiguration_apply, Equiv.apply_symm_apply]

def subperiodSplitHeat (b : Box) (root : Fin b.particles) (τ σ : Equiv.Perm (Fin b.particles))
    (x y : Torus b.side) (l r : ℝ) : SubperiodSplitRecord b root → ℝ≥0∞ :=
  subperiodEndpointHeat b (subperiodOpenRootPins b root τ x) (subperiodOpenRootPins b root σ y) l r

theorem measurable_subperiodSplitHeat (b : Box) (root : Fin b.particles) (τ σ : Equiv.Perm (Fin b.particles))
    (x y : Torus b.side) (l r : ℝ) : Measurable (subperiodSplitHeat b root τ σ x y l r) :=
  measurable_subperiodEndpointHeat b (subperiodOpenRootPins b root τ x) (subperiodOpenRootPins b root σ y)
    (measurable_subperiodOpenRootPins b root τ x) (measurable_subperiodOpenRootPins b root σ y) l r

def subperiodSplitLiftedKernel (b : Box) {r : ℝ} (hr : 0 < r) (root : Fin b.particles)
    (τ σ : Equiv.Perm (Fin b.particles)) (x y : Torus b.side) (j : Fin b.particles × Fin 2) :
    Kernel (SubperiodSplitRecord b root) (SubperiodSplitArm b) :=
  (openArmTaggedLiftedPinnedKernel (subperiodCanonicalAnchorTag τ σ j) b.side hr).comap
    (subperiodSplitArmPins b root τ σ x y j) (measurable_subperiodSplitArmPins b root τ σ x y j)

instance (b : Box) {r : ℝ} (hr : 0 < r) (root : Fin b.particles) (τ σ : Equiv.Perm (Fin b.particles))
    (x y : Torus b.side) (j : Fin b.particles × Fin 2) :
    IsMarkovKernel (subperiodSplitLiftedKernel b hr root τ σ x y j) := by
  unfold subperiodSplitLiftedKernel
  infer_instance

def subperiodSplitTrajectory (b : Box) (root : Fin b.particles) (r : ℝ)
    (_ : Fin b.particles × Fin 2) (_ : SubperiodSplitRecord b root) (a : SubperiodSplitArm b) :
    ConfigurationPath 1 b.side := openArmPinnedSamplePath b.side r a.2

theorem measurable_subperiodSplitTrajectory (b : Box) (root : Fin b.particles) (r : ℝ)
    (j : Fin b.particles × Fin 2) : Measurable (fun p : SubperiodSplitRecord b root × SubperiodSplitArm b ↦
      subperiodSplitTrajectory b root r j p.1 p.2) :=
  (measurable_openArmPinnedSamplePath b.side r).comp measurable_snd.snd

/-- The physical subperiod law with all winding and bridge-noise records. -/
def subperiodSplitLiftedLaw (b : Box) (v : Interaction) (l : ℝ) {r : ℝ} (hr : 0 < r)
    (root : Fin b.particles) (τ σ : Equiv.Perm (Fin b.particles)) (x y : Torus b.side) :
    Measure (SubperiodSplitRecord b root × ((Fin b.particles × Fin 2) → SubperiodSplitArm b)) :=
  (subperiodSplitRecordLaw b root τ σ x y l ⊗ₘ openArmProductKernel (subperiodSplitLiftedKernel b hr root τ σ x y))
    |>.withDensity (fun p ↦ subperiodSplitHeat b root τ σ x y l r p.1 *
      subperiodFreezeWeight (subperiodCanonicalAssignment τ σ) (subperiodSplitTrajectory b root r)
        (subperiodOpenRootExterior b root) v l r p)

/-- Projection of the exact lifted split law preserves the full open-root
path ensemble and its open-kernel mass. -/
theorem map_subperiodSplitLiftedLaw (b : Box) (v : Interaction) {l r : ℝ} (hl : 0 < l) (hr : 0 < r)
    (root : Fin b.particles) (τ σ : Equiv.Perm (Fin b.particles)) (x y : Torus b.side) :
    (subperiodSplitLiftedLaw b v l hr root τ σ x y).map (Prod.map id (openArmProjectTaggedArmArray b.side r)) =
      subperiodOpenRootPinnedArrayMeasure b v l hr root τ σ (subperiodCanonicalAssignment τ σ) x y := by
  have := subperiodSplitRecordLaw_isFinite b root τ σ x y hl
  exact map_subperiodLiftedLaw b v l hr (subperiodSplitRecordLaw b root τ σ x y l) (subperiodCanonicalAssignment τ σ)
    (subperiodSplitArmPins b root τ σ x y) (measurable_subperiodSplitArmPins b root τ σ x y)
    (subperiodCanonicalAnchorTag τ σ) (subperiodOpenRootExterior b root) (measurable_subperiodOpenRootExterior b root)
    (subperiodSplitHeat b root τ σ x y l r) (measurable_subperiodSplitHeat b root τ σ x y l r)

theorem openRootDensityTwoCuts_eq_subperiodSplitLiftedMass (b : Box) (v : Interaction) {l r : ℝ}
    (hl : 0 < l) (hr : 0 < r) (root : Fin b.particles) (τ σ : Equiv.Perm (Fin b.particles)) (x y : Torus b.side) :
    openRootDensityTwoCuts b v (l + r) root τ σ x y = subperiodSplitLiftedLaw b v l hr root τ σ x y univ := by
  rw [openRootDensityTwoCuts_eq_subperiodPinnedArrayMass b v hl hr root τ σ (subperiodCanonicalAssignment τ σ),
    ← map_subperiodSplitLiftedLaw b v hl hr root τ σ x y, Measure.map_apply
      (measurable_id.prodMap (measurable_openArmProjectTaggedArmArray b.side r)) MeasurableSet.univ, preimage_univ]

private abbrev SplitGeometry (b : Box) (root : Fin b.particles) :=
  OpenArmDynamicFreezeGeometry (SubperiodSplitRecord b root) (Fin b.particles) (Fin b.particles × Fin 2)
    (Fin b.particles × Fin 2) (OpenArmSubperiodVertex (Fin b.particles) (Fin b.particles)) b.side

local instance (b : Box) (root : Fin b.particles) (S : Finset (Fin b.particles)) :
    MeasurableSpace (FreezeOutcome (SubperiodSplitRecord b root) (SubperiodSplitArm b) S) :=
  @Sigma.instMeasurableSpace S.powerset
    (fun F ↦ (SubperiodSplitRecord b root × (FrozenArm F.val → SubperiodSplitArm b)) ×
      (RemainingArm F.val → SubperiodSplitArm b)) (fun _ ↦ inferInstance)

/-- The split-open branch density, with each surviving lift tested against
the recorded bath from this terminal branch. -/
def subperiodSplitSliceLaw (b : Box) (v : Interaction) (l : ℝ) {r : ℝ} (hr : 0 < r)
    (root : Fin b.particles) (τ σ : Equiv.Perm (Fin b.particles)) (x y : Torus b.side)
    (G : SplitGeometry b root) (S F : Finset (Fin b.particles)) (fill : SubperiodSplitArm b) :
    Measure ((SubperiodSplitRecord b root × (FrozenArm F → SubperiodSplitArm b)) ×
      (RemainingArm F → SubperiodSplitArm b)) :=
  subperiodDynamicSliceLaw (subperiodCanonicalAssignment τ σ) (subperiodSplitTrajectory b root r)
    (subperiodOpenRootExterior b root) (measurable_subperiodSplitTrajectory b root r)
    v l r (subperiodSplitHeat b root τ σ x y l r) G S F (subperiodSplitMarkPosition b root x y) fill
    (subperiodSplitRecordLaw b root τ σ x y l) (subperiodSplitLiftedKernel b hr root τ σ x y)

/-- The physical split law at the two prescribed endpoints has the exact
weighted terminal freezing decomposition under the split-vertex protocol. -/
theorem map_subperiodSplitLiftedLaw_observe (b : Box) (v : Interaction) {l r : ℝ} (hl : 0 < l) (hr : 0 < r)
    (root : Fin b.particles) (τ σ : Equiv.Perm (Fin b.particles)) (x y : Torus b.side)
    (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
    (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
    (S : Finset (Fin b.particles)) (fill : SubperiodSplitArm b) :
    let D := subperiodSplitFreezeData b root x y r radius regularity clearance anchorCap visitorCap
    let G := D.dynamicGeometry baseline
    (subperiodSplitLiftedLaw b v l hr root τ σ x y).map (G.observe S D.markPosition) =
      ∑ F : S.powerset, (subperiodSplitSliceLaw b v l hr root τ σ x y G S F.val fill).map (tagFreezeOutcome S F) := by
  intro D G
  have := subperiodSplitRecordLaw_isFinite b root τ σ x y hl
  exact map_subperiodDynamicFreeze_eq_sum (subperiodCanonicalAssignment τ σ) (subperiodSplitTrajectory b root r)
    (subperiodOpenRootExterior b root) (measurable_subperiodSplitTrajectory b root r)
    (measurable_subperiodOpenRootExterior b root) v l hr.le (subperiodSplitHeat b root τ σ x y l r)
    (measurable_subperiodSplitHeat b root τ σ x y l r) G S D.markPosition D.measurable_markPositions fill
    (subperiodSplitRecordLaw b root τ σ x y l) (subperiodSplitLiftedKernel b hr root τ σ x y)

/-- The total mass of the observed branch measures is the open-root scalar
at the two given positions. -/
theorem openRootDensityTwoCuts_eq_sum_subperiodSplitSliceMass (b : Box) (v : Interaction) {l r : ℝ}
    (hl : 0 < l) (hr : 0 < r) (root : Fin b.particles) (τ σ : Equiv.Perm (Fin b.particles)) (x y : Torus b.side)
    (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
    (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
    (S : Finset (Fin b.particles)) (fill : SubperiodSplitArm b) :
    let D := subperiodSplitFreezeData b root x y r radius regularity clearance anchorCap visitorCap
    let G := D.dynamicGeometry baseline
    openRootDensityTwoCuts b v (l + r) root τ σ x y =
      ∑ F : S.powerset, subperiodSplitSliceLaw b v l hr root τ σ x y G S F.val fill univ := by
  intro D G
  let μ := subperiodSplitLiftedLaw b v l hr root τ σ x y
  have hObs := G.measurable_observe S D.markPosition D.measurable_markPositions fill
  rw [openRootDensityTwoCuts_eq_subperiodSplitLiftedMass b v hl hr root τ σ x y]
  change μ univ = _
  have hMass : (μ.map (G.observe S D.markPosition)) univ = μ univ := by
    rw [Measure.map_apply hObs MeasurableSet.univ, preimage_univ]
  rw [← hMass]
  have hMap := map_subperiodSplitLiftedLaw_observe b v hl hr root τ σ x y radius regularity clearance anchorCap visitorCap
    baseline S fill
  change μ.map (G.observe S D.markPosition) = _ at hMap
  rw [hMap, Measure.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro F _
  have hTag : Measurable (tagFreezeOutcome (Ω := SubperiodSplitRecord b root) (A := SubperiodSplitArm b) S F) :=
    Measurable.of_le_map (iInf_le _ F)
  rw [Measure.map_apply hTag MeasurableSet.univ, preimage_univ]

/-- Keeping only branches where the distinguished mark survives gives a
lower bound, with the same geometric tests and physical densities. -/
theorem sum_surviving_subperiodSplitSliceMass_le_openRootDensityTwoCuts (b : Box) (v : Interaction) {l r : ℝ}
    (hl : 0 < l) (hr : 0 < r) (root : Fin b.particles) (τ σ : Equiv.Perm (Fin b.particles)) (x y : Torus b.side)
    (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
    (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
    (S : Finset (Fin b.particles)) (fill : SubperiodSplitArm b) :
    let D := subperiodSplitFreezeData b root x y r radius regularity clearance anchorCap visitorCap
    let G := D.dynamicGeometry baseline
    (∑ F : S.powerset with root ∉ F.val, subperiodSplitSliceLaw b v l hr root τ σ x y G S F.val fill univ) ≤
      openRootDensityTwoCuts b v (l + r) root τ σ x y := by
  intro D G
  rw [openRootDensityTwoCuts_eq_sum_subperiodSplitSliceMass b v hl hr root τ σ x y radius regularity clearance
    anchorCap visitorCap baseline S fill]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ ↦ bot_le)

/-- The retained split subperiod contribution summed with the original two
permutation factorials. All phase-zero labels are eligible in this regime. -/
def canonicalSubperiodSurvivingRootKernel (b : Box) (v : Interaction) (T : Temperature)
    (l : ℝ) {r : ℝ} (hr : 0 < r) (x y : Torus b.side) (radius regularity clearance : ℝ)
    (anchorCap visitorCap : ℕ)
    (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
    (fill : SubperiodSplitArm b) : ℝ≥0∞ :=
  let S : Finset (Fin b.particles) := Finset.univ
  let Z := ENNReal.ofReal (interactionPartitionFunction b v T)
  let Nf := (b.particles.factorial : ℝ≥0∞)
  Z⁻¹ * Nf⁻¹ * Nf⁻¹ * ∑ root : Fin b.particles,
    ∑ τ : Equiv.Perm (Fin b.particles), ∑ σ : Equiv.Perm (Fin b.particles),
      let D := subperiodSplitFreezeData b root x y r radius regularity clearance anchorCap visitorCap
      let G := D.dynamicGeometry baseline
      ∑ F : S.powerset with root ∉ F.val, subperiodSplitSliceLaw b v l hr root τ σ x y G S F.val fill univ

/-- The canonical open kernel dominates the surviving split-root law with
its physical weights and canonical normalization at every pair of endpoints. -/
theorem canonicalSubperiodSurvivingRootKernel_le (b : Box) (v : Interaction) (T : Temperature)
    {l r : ℝ} (hl : 0 < l) (hr : 0 < r) (ht : l + r = T.val⁻¹ / 2) (x y : Torus b.side)
    (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
    (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
    (fill : SubperiodSplitArm b) :
    canonicalSubperiodSurvivingRootKernel b v T l hr x y radius regularity clearance anchorCap visitorCap
      baseline fill ≤ canonicalOpenCycleKernel b v T x y := by
  rw [canonicalOpenCycleKernel_eq_twoCuts b v T x y]
  unfold canonicalSubperiodSurvivingRootKernel
  apply mul_le_mul' le_rfl
  exact Finset.sum_le_sum (fun root _ ↦ Finset.sum_le_sum (fun τ _ ↦ Finset.sum_le_sum (fun σ _ ↦ by
    rw [← ht]
    exact sum_surviving_subperiodSplitSliceMass_le_openRootDensityTwoCuts b v hl hr root τ σ x y
      radius regularity clearance anchorCap visitorCap baseline Finset.univ fill)))

end
end BoseEinstein
