import BoseEinstein.OpenArmCanonicalTimePartition
import BoseEinstein.CanonicalClosedTwoCutLaw
import BoseEinstein.CanonicalOpenMarkedCuts
import BoseEinstein.CanonicalPinnedBranches
import BoseEinstein.SubperiodTorusThreeCut
import BoseEinstein.SoftPathSplit

/-! # Actual two-cut sample densities in physical piece factors -/

namespace BoseEinstein

open MeasureTheory
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal BigOperators

noncomputable section

variable {b : Box} {P Q : Fin b.particles → Type*}
  [∀ i, Fintype (P i)] [∀ i, Fintype (Q i)]

/-- A fixed winding and bridge noise contribute the Gaussian density
times the physical interaction factors of their actual cut paths. -/
def loopBranchCutWeight (v : Interaction) (t : ℝ)
    (cut : (i : Fin b.particles) → P i → OpenArmCutInterval)
    (e : LabelledEndpoints b) (r : LoopBranch b) : ℝ≥0∞ :=
  let ω := loopBranchPath b t e r
  displacementPDF b t (windingDisplacement b e r.1) *
    ∏ i, ∏ j ∈ Finset.univ.filter (fun j ↦ i < j), ∏ p : P i, ∏ q : P j,
      (cut i p).pairFactor (cut j q) b v t ω i j

theorem loopBranchWeight_eq_cutWeight (v : Interaction) {t : ℝ} (ht : 0 ≤ t)
    (cut : (i : Fin b.particles) → P i → OpenArmCutInterval)
    (hCover : ∀ i s, ∃! k, s ∈ (cut i k).owned)
    (e : LabelledEndpoints b) (r : LoopBranch b) :
    loopBranchWeight b v t e r = loopBranchCutWeight v t cut e r := by
  unfold loopBranchWeight loopBranchCutWeight
  rw [interactionPathWeight_eq_prod_cutPairFactors v ht _ cut hCover]

/-- Both actual pinned branches of the original loop sample factor
before applying the reversal of the first branch. -/
theorem loopSampleWeight_eq_cutWeights (v : Interaction) {t : ℝ} (ht : 0 ≤ t)
    (cut₁ : (i : Fin b.particles) → P i → OpenArmCutInterval)
    (cut₂ : (i : Fin b.particles) → Q i → OpenArmCutInterval)
    (h₁ : ∀ i s, ∃! k, s ∈ (cut₁ i k).owned) (h₂ : ∀ i s, ∃! k, s ∈ (cut₂ i k).owned)
    (σ : Equiv.Perm (Fin b.particles)) (p : LoopPathSample b) :
    loopSampleWeight b v t σ p =
      loopBranchCutWeight v t cut₁ p.1 p.2.1 *
      loopBranchCutWeight v t cut₂ (p.1.1, relabelConfiguration b σ p.1.2) p.2.2 := by
  unfold loopSampleWeight
  rw [loopBranchWeight_eq_cutWeight v ht cut₁ h₁,
    loopBranchWeight_eq_cutWeight v ht cut₂ h₂]

/-- A full fixed-two-cut closed law has the Gaussian and cut-piece
factors as its density under the existing winding-and-noise reference. -/
theorem fixedTwoCutLoopMeasure_eq_cutWeights (v : Interaction) {t : ℝ} (ht : 0 ≤ t)
    (cut₁ : (i : Fin b.particles) → P i → OpenArmCutInterval)
    (cut₂ : (i : Fin b.particles) → Q i → OpenArmCutInterval)
    (h₁ : ∀ i s, ∃! k, s ∈ (cut₁ i k).owned) (h₂ : ∀ i s, ∃! k, s ∈ (cut₂ i k).owned)
    (τ σ : Equiv.Perm (Fin b.particles)) :
    fixedTwoCutLoopMeasure b v t τ σ =
      ((EndpointVolume b).prod ((loopBranchReference b).prod (loopBranchReference b))).withDensity
        (fun p : LoopPathSample b ↦
          loopBranchCutWeight v t cut₁ (p.1.1, relabelConfiguration b τ p.1.2) p.2.1 *
          loopBranchCutWeight v t cut₂ (p.1.1, relabelConfiguration b σ p.1.2) p.2.2) := by
  unfold fixedTwoCutLoopMeasure
  congr 1
  funext p
  rw [loopBranchWeight_eq_cutWeight v ht cut₁ h₁,
    loopBranchWeight_eq_cutWeight v ht cut₂ h₂]

/-- With separate positions at the two reopened root ends, the physical
fixed two-cut density integrates the same branch factors. All other
original cut positions and the midpoint are shared between the branches. -/
theorem openRootDensityTwoCuts_eq_lintegral_cutWeights (v : Interaction) {t : ℝ} (ht : 0 < t)
    (cut₁ : (i : Fin b.particles) → P i → OpenArmCutInterval)
    (cut₂ : (i : Fin b.particles) → Q i → OpenArmCutInterval)
    (h₁ : ∀ i s, ∃! k, s ∈ (cut₁ i k).owned) (h₂ : ∀ i s, ∃! k, s ∈ (cut₂ i k).owned)
    (root : Fin b.particles) (τ σ : Equiv.Perm (Fin b.particles)) (x y : Torus b.side) :
    openRootDensityTwoCuts b v t root τ σ x y =
      ∫⁻ Z : Configuration b, ∫⁻ U : BathConfiguration b root,
        ∫⁻ p : LoopBranch b × LoopBranch b,
          loopBranchCutWeight v t cut₁
            (Z, relabelConfiguration b τ ((splitRootConfiguration b root).symm (x, U))) p.1 *
          loopBranchCutWeight v t cut₂
            (Z, relabelConfiguration b σ ((splitRootConfiguration b root).symm (y, U))) p.2
            ∂(loopBranchReference b).prod (loopBranchReference b) := by
  unfold openRootDensityTwoCuts
  refine lintegral_congr (fun Z ↦ lintegral_congr (fun U ↦ ?_))
  let e₁ : LabelledEndpoints b :=
    (Z, relabelConfiguration b τ ((splitRootConfiguration b root).symm (x, U)))
  let e₂ : LabelledEndpoints b :=
    (Z, relabelConfiguration b σ ((splitRootConfiguration b root).symm (y, U)))
  change ENNReal.ofReal (interactionKernel b v t e₁ * interactionKernel b v t e₂) = _
  rw [ENNReal.ofReal_mul (interactionKernel_nonneg b v t e₁),
    ofReal_interactionKernel b v ht e₁, ofReal_interactionKernel b v ht e₂,
    ← lintegral_loopBranchWeight b v t e₁, ← lintegral_loopBranchWeight b v t e₂,
    ← lintegral_prod_mul (measurable_loopBranchWeight_at b v t e₁).aemeasurable
      (measurable_loopBranchWeight_at b v t e₂).aemeasurable]
  apply lintegral_congr
  intro p
  rw [loopBranchWeight_eq_cutWeight v ht.le cut₁ h₁,
    loopBranchWeight_eq_cutWeight v ht.le cut₂ h₂]

/-- Push the physical cut factors of a winding-and-noise branch onto
its pinned torus path, with the free heat density retained. -/
theorem lintegral_loopBranchCutWeight_eq_pinned (v : Interaction) {t : ℝ} (ht : 0 < t)
    (cut : (i : Fin b.particles) → P i → OpenArmCutInterval)
    (hCover : ∀ i s, ∃! k, s ∈ (cut i k).owned)
    (e : LabelledEndpoints b) {f : ConfigurationPath b.particles b.side → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ r, loopBranchCutWeight v t cut e r * f (loopBranchPath b t e r) ∂loopBranchReference b) =
      bridgeEndpointKernel b t (fun _ ↦ 1) e *
        ∫⁻ ω, interactionPathWeight b v t ω * f ω ∂freePinnedPathLaw b t e := by
  let B := loopBranchPath b t e
  have hB : Measurable B := measurable_loopBranchPath_fixedEndpoints b t e
  have hWeight := measurable_loopBranchWeight_at b v t e
  simp_rw [← loopBranchWeight_eq_cutWeight v ht.le cut hCover]
  change (∫⁻ r, (loopBranchWeight b v t e * (f ∘ B)) r ∂loopBranchReference b) = _
  rw [← lintegral_withDensity_eq_lintegral_mul _ hWeight (hf.comp hB)]
  change (∫⁻ r, f (loopBranchPath b t e r)
    ∂(loopBranchReference b).withDensity (loopBranchWeight b v t e)) = _
  rw [← lintegral_map hf (measurable_loopBranchPath_fixedEndpoints b t e),
    map_loopBranchWeight_eq_pinnedBranchMeasure b v ht e,
    lintegral_smul_measure, interactionPinnedBranchMeasure,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_interactionPathWeight b v t) hf]
  rfl

private theorem interactionPathWeight_subperiodSplit (b : Box) (v : Interaction)
    {l r : ℝ} (hl : 0 < l) (hr : 0 < r) (ω : ConfigurationPath b.particles b.side) :
    let p := subperiodCutPaths b (subperiodCutTime l r hl hr) ω
    interactionPathWeight b v (l + r) ω =
      interactionPathWeight b v l p.2.1 * interactionPathWeight b v r p.2.2 := by
  intro p
  cases v with
  | bounded w =>
      change ENNReal.ofReal (softPathWeight b w (l + r) ω) =
        ENNReal.ofReal (softPathWeight b w l p.2.1) * ENNReal.ofReal (softPathWeight b w r p.2.2)
      rw [← ENNReal.ofReal_mul (softPathWeight_pos b w l p.2.1).le]
      exact congrArg ENNReal.ofReal (softPathWeight_split b w l r hl hr ω)
  | hardSphere a =>
      let A := staysAllowed b.particles b.side a.val
      have h : ω ∈ A ↔ p.2.1 ∈ A ∧ p.2.2 ∈ A :=
        staysAllowed_split b.particles b.side a.val (subperiodCutTime l r hl hr)
          (subperiodCutTime_pos hl hr) (subperiodCutTime_lt_one hl hr) ω
      change A.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω =
        A.indicator (fun _ ↦ 1) p.2.1 * A.indicator (fun _ ↦ 1) p.2.2
      by_cases h₁ : p.2.1 ∈ A <;> by_cases h₂ : p.2.2 ∈ A <;> simp [h, h₁, h₂]

/-- The physical interaction density of the three adjacent subperiod
pieces, with their actual elapsed durations. -/
def subperiodThreeCutInteractionWeight (v : Interaction) (l m r : ℝ)
    (p : SubperiodThreeCutPaths b) : ℝ≥0∞ :=
  interactionPathWeight b v l p.2.1 *
    (interactionPathWeight b v m p.2.2.2.1 * interactionPathWeight b v r p.2.2.2.2)

theorem measurable_subperiodThreeCutInteractionWeight (v : Interaction) (l m r : ℝ) :
    Measurable (subperiodThreeCutInteractionWeight (b := b) v l m r) :=
  ((measurable_interactionPathWeight b v l).comp measurable_snd.fst).mul
    (((measurable_interactionPathWeight b v m).comp measurable_snd.snd.snd.fst).mul
      ((measurable_interactionPathWeight b v r).comp measurable_snd.snd.snd.snd))

theorem interactionPathWeight_eq_subperiodThreeCut (v : Interaction)
    {l m r : ℝ} (hl : 0 < l) (hm : 0 < m) (hr : 0 < r) (ω : ConfigurationPath b.particles b.side) :
    let u := subperiodCutTime l (m + r) hl (add_pos hm hr)
    let s := subperiodCutTime m r hm hr
    interactionPathWeight b v (l + (m + r)) ω =
      subperiodThreeCutInteractionWeight v l m r (subperiodCutTail b s (subperiodCutPaths b u ω)) := by
  intro u s
  rw [interactionPathWeight_subperiodSplit b v hl (add_pos hm hr) ω]
  change interactionPathWeight b v l (subperiodCutPaths b u ω).2.1 *
    interactionPathWeight b v (m + r) (subperiodCutPaths b u ω).2.2 = _
  rw [interactionPathWeight_subperiodSplit b v hm hr (subperiodCutPaths b u ω).2.2]
  rfl

/-- A branch expressed in its physical cut factors disintegrates on the
torus at both subperiod joints. The first and last pieces can be the
arms and the middle piece their exterior, with the original interaction
weight carried exactly by the three adjacent factors. -/
theorem lintegral_loopBranchCutWeight_subperiodThreeCut (v : Interaction)
    {l m r : ℝ} (hl : 0 < l) (hm : 0 < m) (hr : 0 < r)
    (cut : (i : Fin b.particles) → P i → OpenArmCutInterval)
    (hCover : ∀ i s, ∃! k, s ∈ (cut i k).owned)
    (e : LabelledEndpoints b) {f : SubperiodThreeCutPaths b → ℝ≥0∞} (hf : Measurable f) :
    let t := l + (m + r)
    let u := subperiodCutTime l (m + r) hl (add_pos hm hr)
    let s := subperiodCutTime m r hm hr
    let K (a : ℝ) := bridgeEndpointKernel b a (fun _ ↦ 1)
    let B (a : ℝ) := freePinnedPathLaw b a
    (∫⁻ p, loopBranchCutWeight v t cut e p *
      f (subperiodCutTail b s (subperiodCutPaths b u (loopBranchPath b t e p))) ∂loopBranchReference b) =
      ∫⁻ Y, ∫⁻ Z, (K l (e.1, Y) * (K m (Y, Z) * K r (Z, e.2))) *
        ∫⁻ p, subperiodThreeCutInteractionWeight v l m r (Y, (p.1, (Z, p.2))) * f (Y, (p.1, (Z, p.2)))
          ∂(B l (e.1, Y)).prod ((B m (Y, Z)).prod (B r (Z, e.2))) := by
  intro t u s K B
  let path (ω : ConfigurationPath b.particles b.side) := subperiodCutTail b s (subperiodCutPaths b u ω)
  have hPath : Measurable path := (measurable_subperiodCutTail b s).comp (measurable_subperiodCutPaths b u)
  let g (p : SubperiodThreeCutPaths b) := subperiodThreeCutInteractionWeight v l m r p * f p
  have hg : Measurable g := (measurable_subperiodThreeCutInteractionWeight v l m r).mul hf
  have ht : 0 < t := add_pos hl (add_pos hm hr)
  calc
    _ = K t e * ∫⁻ ω, interactionPathWeight b v t ω * f (path ω) ∂B t e :=
      lintegral_loopBranchCutWeight_eq_pinned v ht cut hCover e (hf.comp hPath)
    _ = K t e * ∫⁻ ω, g (path ω) ∂B t e := by
      congr 1
      exact lintegral_congr (fun ω ↦ congrArg (fun z ↦ z * f (path ω))
        (interactionPathWeight_eq_subperiodThreeCut v hl hm hr ω))
    _ = _ := freePinnedPathLaw_subperiodThreeCut b hl hm hr e hg

end
end BoseEinstein
