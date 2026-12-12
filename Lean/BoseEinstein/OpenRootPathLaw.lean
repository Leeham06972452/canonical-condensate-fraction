import BoseEinstein.ZeroModeSpatialKernel
import BoseEinstein.HalfPeriodBranchMarginal
import BoseEinstein.ClosedCycleInsertion

/-!
# The open path law at a marked particle

Both half-period path measures use the same midpoint and the same
nonroot endpoint configuration. The two root endpoints are independent
integration variables. Summing the bridge noises leaves the spatial
kernel of the open-root trace.
-/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The midpoint, bath endpoints, and the two endpoints of the open particle. -/
abbrev OpenRootEndpoints (b : Box) (root : Fin b.particles) :=
  (Configuration b × BathConfiguration b root) × (Torus b.side × Torus b.side)

/-- An open-root sample includes the two half-period winding and bridge variables. -/
abbrev OpenRootPathSample (b : Box) (root : Fin b.particles) :=
  OpenRootEndpoints b root × (LoopBranch b × LoopBranch b)

/-- The two endpoint pairs defining the half-period bridges of an open sample. -/
def openRootBranchEndpoints (b : Box) (root : Fin b.particles)
    (σ : Equiv.Perm (Fin b.particles)) (p : OpenRootEndpoints b root) :
    LabelledEndpoints b × LabelledEndpoints b :=
  let e := (splitRootConfiguration b root).symm
  ((p.1.1, e (p.2.1, p.1.2)), (p.1.1, relabelConfiguration b σ (e (p.2.2, p.1.2))))

theorem measurable_openRootBranchEndpoints (b : Box) (root : Fin b.particles)
    (σ : Equiv.Perm (Fin b.particles)) : Measurable (openRootBranchEndpoints b root σ) := by
  let e := (splitRootConfiguration b root).symm
  let h := e.measurable
  exact (measurable_fst.fst.prodMk (h.comp (measurable_snd.fst.prodMk measurable_fst.snd))).prodMk
    (measurable_fst.fst.prodMk ((relabelConfiguration b σ).measurable.comp
      (h.comp (measurable_snd.snd.prodMk measurable_fst.snd))))

/-- The two half-period path weights before the bath and the bridge noises are integrated. -/
def openRootPathWeight (b : Box) (v : Interaction) (t : ℝ) (root : Fin b.particles)
    (σ : Equiv.Perm (Fin b.particles)) (p : OpenRootPathSample b root) : ℝ≥0∞ :=
  let q := openRootBranchEndpoints b root σ p.1
  loopBranchWeight b v t q.1 p.2.1 * loopBranchWeight b v t q.2 p.2.2

theorem measurable_openRootPathWeight (b : Box) (v : Interaction) (t : ℝ) (root : Fin b.particles)
    (σ : Equiv.Perm (Fin b.particles)) : Measurable (openRootPathWeight b v t root σ) := by
  let e := openRootBranchEndpoints b root σ
  let A (p : OpenRootPathSample b root) : LabelledEndpoints b × LoopBranch b := ((e p.1).1, p.2.1)
  let B (p : OpenRootPathSample b root) : LabelledEndpoints b × LoopBranch b := ((e p.1).2, p.2.2)
  have he : Measurable e := measurable_openRootBranchEndpoints b root σ
  have hEnd := he.comp
    (measurable_fst : Measurable (Prod.fst : OpenRootPathSample b root → OpenRootEndpoints b root))
  have hA : Measurable A := hEnd.fst.prodMk measurable_snd.fst
  have hB : Measurable B := hEnd.snd.prodMk measurable_snd.snd
  let G (p : LabelledEndpoints b × LoopBranch b) := loopBranchWeight b v t p.1 p.2
  have hG : Measurable G := measurable_loopBranchWeight b v t
  have hAG := hG.comp hA
  have hBG := hG.comp hB
  change Measurable (fun p : OpenRootPathSample b root ↦ G (A p) * G (B p))
  exact hAG.mul hBG

/-- The product of Lebesgue endpoint measures and the two winding and bridge references. -/
abbrev openRootPathReference (b : Box) (root : Fin b.particles) : Measure (OpenRootPathSample b root) :=
  (volume : Measure (OpenRootEndpoints b root)).prod ((loopBranchReference b).prod (loopBranchReference b))

/-- The unnormalized FK path measure for a fixed label and closing permutation. -/
def fixedOpenRootPathMeasure (b : Box) (v : Interaction) (t : ℝ) (root : Fin b.particles)
    (σ : Equiv.Perm (Fin b.particles)) : Measure (OpenRootPathSample b root) :=
  (openRootPathReference b root).withDensity (openRootPathWeight b v t root σ)

private theorem lintegral_openRootPathWeight_branches (b : Box) (v : Interaction)
    {t : ℝ} (ht : 0 < t) (root : Fin b.particles) (σ : Equiv.Perm (Fin b.particles))
    (p : OpenRootEndpoints b root) :
    (∫⁻ r : LoopBranch b × LoopBranch b, openRootPathWeight b v t root σ (p, r)
      ∂(loopBranchReference b).prod (loopBranchReference b)) =
      ENNReal.ofReal (openRootPair b v t root σ p.1.1 p.1.2 p.2.1 p.2.2) := by
  let q := openRootBranchEndpoints b root σ p
  change (∫⁻ r : LoopBranch b × LoopBranch b, loopBranchWeight b v t q.1 r.1 *
    loopBranchWeight b v t q.2 r.2 ∂(loopBranchReference b).prod (loopBranchReference b)) = _
  rw [lintegral_prod_mul (measurable_loopBranchWeight_at b v t q.1).aemeasurable
    (measurable_loopBranchWeight_at b v t q.2).aemeasurable,
    lintegral_loopBranchWeight, lintegral_loopBranchWeight,
    ← ofReal_interactionKernel b v ht, ← ofReal_interactionKernel b v ht,
    ← ENNReal.ofReal_mul (interactionKernel_nonneg b v t q.1)]
  rfl

set_option maxHeartbeats 650000 in
/-- Integrating any nonnegative endpoint observable under the FK measure
gives its integral against the open-root spatial kernel. -/
theorem lintegral_fixedOpenRootPathMeasure_endpoints
    (b : Box) (v : Interaction) {t : ℝ} (ht : 0 < t) (root : Fin b.particles)
    (σ : Equiv.Perm (Fin b.particles)) {F : Torus b.side × Torus b.side → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F p.1.2 ∂fixedOpenRootPathMeasure b v t root σ) =
      ∫⁻ p, openRootDensity b v t root σ p.1 p.2 * F p
        ∂(volume : Measure (Torus b.side × Torus b.side)) := by
  let μ := (volume : Measure (Torus b.side × Torus b.side))
  let ν := (volume : Measure (Configuration b × BathConfiguration b root))
  let W := openRootPathWeight b v t root σ
  let P (p : OpenRootEndpoints b root) :=
    ENNReal.ofReal (openRootPair b v t root σ p.1.1 p.1.2 p.2.1 p.2.2)
  have hP : Measurable P := (measurable_openRootPair_endpointData b v t root σ).ennreal_ofReal
  have hW : Measurable W := measurable_openRootPathWeight b v t root σ
  have hProj : Measurable (fun p : OpenRootPathSample b root ↦ p.1.2) := measurable_fst.snd
  have hObs := hF.comp hProj
  have hFW : Measurable (fun p : OpenRootPathSample b root ↦ W p * F p.1.2) := hW.mul hObs
  have hWith : (∫⁻ p, F p.1.2 ∂fixedOpenRootPathMeasure b v t root σ) =
      ∫⁻ p, W p * F p.1.2 ∂openRootPathReference b root :=
    lintegral_withDensity_eq_lintegral_mul _ hW hObs
  rw [hWith]
  rw [lintegral_prod _ hFW.aemeasurable]
  calc
    _ = ∫⁻ p : OpenRootEndpoints b root, P p * F p.2 ∂ν.prod μ := by
      apply lintegral_congr
      intro p
      have hM : Measurable (fun r : LoopBranch b × LoopBranch b ↦ W (p, r)) :=
        hW.comp (measurable_prodMk_left : Measurable (Prod.mk p))
      change (∫⁻ r, W (p, r) * F p.2 ∂(loopBranchReference b).prod (loopBranchReference b)) = P p * F p.2
      rw [lintegral_mul_const (F p.2) hM]
      exact congrArg (fun u : ℝ≥0∞ ↦ u * F p.2) (lintegral_openRootPathWeight_branches b v ht root σ p)
    _ = ∫⁻ p, ∫⁻ q, P (q, p) * F p ∂ν ∂μ :=
      lintegral_prod_symm' _ (hP.mul (hF.comp measurable_snd))
    _ = _ := by
      apply lintegral_congr
      intro p
      have hM : Measurable (fun q : Configuration b × BathConfiguration b root ↦ P (q, p)) :=
        hP.comp measurable_prodMk_right
      rw [lintegral_mul_const (F p) hM]
      exact congrArg (fun u : ℝ≥0∞ ↦ u * F p) (lintegral_prod _ hM.aemeasurable)

/-- The endpoint marginal of the fixed-permutation FK law has the
unnormalized open-root kernel as its density. -/
theorem map_fixedOpenRootPathMeasure_endpoints
    (b : Box) (v : Interaction) {t : ℝ} (ht : 0 < t) (root : Fin b.particles)
    (σ : Equiv.Perm (Fin b.particles)) :
    (fixedOpenRootPathMeasure b v t root σ).map (fun p ↦ p.1.2) =
      (volume : Measure (Torus b.side × Torus b.side)).withDensity
        (fun p ↦ openRootDensity b v t root σ p.1 p.2) := by
  apply Measure.ext
  intro S hS
  let F := S.indicator (fun _ ↦ (1 : ℝ≥0∞))
  have hF : Measurable F := measurable_const.indicator hS
  have hProj : Measurable (fun p : OpenRootPathSample b root ↦ p.1.2) := measurable_fst.snd
  have hH : (∫⁻ p, F p.1.2 ∂fixedOpenRootPathMeasure b v t root σ) =
      fixedOpenRootPathMeasure b v t root σ ((fun p ↦ p.1.2) ⁻¹' S) := by
    change (∫⁻ p, ((fun p : OpenRootPathSample b root ↦ p.1.2) ⁻¹' S).indicator (fun _ ↦ 1) p
      ∂fixedOpenRootPathMeasure b v t root σ) = _
    rw [lintegral_indicator_const (hProj hS), one_mul]
  rw [Measure.map_apply hProj hS, ← hH, lintegral_fixedOpenRootPathMeasure_endpoints b v ht root σ hF,
    withDensity_apply _ hS, ← lintegral_indicator hS]
  apply lintegral_congr
  intro p
  by_cases hp : p ∈ S
  · rw [Set.indicator_of_mem hp, show F p = 1 from Set.indicator_of_mem hp _, mul_one]
  · rw [Set.indicator_of_notMem hp, show F p = 0 from Set.indicator_of_notMem hp _, mul_zero]

end
end BoseEinstein
