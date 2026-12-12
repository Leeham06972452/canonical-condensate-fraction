import BoseEinstein.LongProbeReroot
import BoseEinstein.ZeroWindingCyclePath

/-!
# Local mass estimates at fixed probe anchors
-/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

/-- Local integral over a root and its two pinned arms, with a test that
can include the interaction, external field, and any root filter. -/
def probeLocalMass (b : Box) (s t : ℝ) (Y Z : Configuration (b.withParticles 1))
    (F : Configuration (b.withParticles 1) →
      LoopBranch (b.withParticles 1) × LoopBranch (b.withParticles 1) → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ X : Configuration (b.withParticles 1), ∫⁻ r, probeArmPairWeight b s t Y Z X r * F X r
    ∂(loopBranchReference (b.withParticles 1)).prod (loopBranchReference (b.withParticles 1))

set_option maxHeartbeats 700000 in
/-- The integral over the marked root and its incident bridges is the
heat kernel between the anchors at the total duration. -/
theorem lintegral_probeArmPairWeight_eq_anchorHeat (b : Box) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (Y Z : Configuration (b.withParticles 1)) :
    (∫⁻ X : Configuration (b.withParticles 1), ∫⁻ r :
          LoopBranch (b.withParticles 1) × LoopBranch (b.withParticles 1),
        probeArmPairWeight b s t Y Z X r
        ∂(loopBranchReference (b.withParticles 1)).prod (loopBranchReference (b.withParticles 1))
        ∂(volume : Measure (Configuration (b.withParticles 1)))) =
      freeTorusHeatKernel b.side (s + t) (Y 0) (Z 0) := by
  let L := b.side
  let left (x : Torus L) := (Y 0, x)
  let right (x : Torus L) := (x, Z 0)
  let K₁ (p : Torus L × Torus L) := freeTorusHeatKernel L s p.1 p.2
  let K₂ (p : Torus L × Torus L) := freeTorusHeatKernel L t p.1 p.2
  have hLeft : Measurable left := measurable_const.prodMk measurable_id
  have hRight : Measurable right := measurable_id.prodMk measurable_const
  have h₁ : Measurable K₁ := measurable_freeTorusHeatKernel L s
  have h₂ : Measurable K₂ := measurable_freeTorusHeatKernel L t
  let f := (K₁ ∘ left) * (K₂ ∘ right)
  have hf : Measurable f := (h₁.comp hLeft).mul (h₂.comp hRight)
  have hSymm (X : Configuration (b.withParticles 1)) :
      (∫⁻ r, probeArmPairWeight b s t Y Z X r
          ∂(loopBranchReference (b.withParticles 1)).prod (loopBranchReference (b.withParticles 1))) =
        f (X 0) := by
    calc
      _ = freeTorusHeatKernel L s (X 0) (Y 0) * freeTorusHeatKernel L t (X 0) (Z 0) :=
        lintegral_probeArmPairWeight b s t Y Z X
      _ = _ := by
        change _ = freeTorusHeatKernel L s (Y 0) (X 0) * freeTorusHeatKernel L t (X 0) (Z 0)
        rw [freeTorusHeatKernel_symm L s (X 0) (Y 0)]
  calc
    _ = ∫⁻ X : Configuration (b.withParticles 1), f (X 0) := lintegral_congr hSymm
    _ = ∫⁻ x : Torus L, f x := (measurePreserving_singletonConfiguration_apply b).lintegral_comp hf
    _ = _ := lintegral_freeTorusHeatKernel_convolution L hs ht (Y 0) (Z 0)


/-- Dropping the root filter and all local interactions gives the full
free heat density between the exterior anchors. -/
theorem probeLocalMass_le_anchorHeat (b : Box) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (Y Z : Configuration (b.withParticles 1))
    (F : Configuration (b.withParticles 1) →
      LoopBranch (b.withParticles 1) × LoopBranch (b.withParticles 1) → ℝ≥0∞)
    (hF : ∀ X r, F X r ≤ 1) :
    probeLocalMass b s t Y Z F ≤ freeTorusHeatKernel b.side (s + t) (Y 0) (Z 0) := by
  rw [← lintegral_probeArmPairWeight_eq_anchorHeat b hs ht Y Z]
  apply lintegral_mono
  intro X
  exact lintegral_mono (fun r ↦ mul_le_of_le_one_right zero_le (hF X r))

private theorem lintegral_winding_noise_le (b : Box) (n : Direction b → ℤ)
    {F : LoopBranch b → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ β, F (n, β) ∂coordinateBridge b.particles) ≤
      ∫⁻ r, F r ∂loopBranchReference b := by
  rw [lintegral_prod _ hF.aemeasurable, lintegral_count]
  exact ENNReal.le_tsum (f := fun k : Direction b → ℤ ↦
    ∫⁻ β, F (k, β) ∂coordinateBridge b.particles) n

private theorem lintegral_two_windings_noise_le (b : Box) (n₁ n₂ : Direction b → ℤ)
    {F : LoopBranch b × LoopBranch b → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ β₁, ∫⁻ β₂, F ((n₁, β₁), (n₂, β₂)) ∂coordinateBridge b.particles
        ∂coordinateBridge b.particles) ≤
      ∫⁻ r, F r ∂(loopBranchReference b).prod (loopBranchReference b) := by
  let _ : SFinite (loopBranchReference b) := inferInstance
  have hG : Measurable (fun p : LoopBranch b × CoordinatePaths b.particles ↦ F (p.1, (n₂, p.2))) :=
    hF.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have hβ := hG.lintegral_prod_right' (ν := coordinateBridge b.particles)
  rw [lintegral_prod _ hF.aemeasurable]
  exact (lintegral_winding_noise_le b n₁ hβ).trans <| lintegral_mono (fun r ↦
    lintegral_winding_noise_le b n₂ (hF.comp (measurable_const.prodMk measurable_id)))

set_option maxHeartbeats 650000 in
/-- Retaining only the chosen windings bounds the physical local mass
below by their Gaussian densities times the direct bridge-noise integral.
The windings can be chosen from local Euclidean lifts for each probe root. -/
theorem mul_directProbeNoiseMass_le_probeLocalMass (b : Box) (s t : ℝ)
    (Y Z : Configuration (b.withParticles 1)) {D : Set (Configuration (b.withParticles 1))}
    (hD : MeasurableSet D)
    (n₁ n₂ : Configuration (b.withParticles 1) → (Direction (b.withParticles 1) → ℤ))
    {a : ℝ≥0∞} (ha : a ≠ ∞)
    (hGaussian : ∀ X ∈ D,
      a ≤ displacementPDF (b.withParticles 1) s
          (windingDisplacement (b.withParticles 1) (X, Y) (n₁ X)) *
        displacementPDF (b.withParticles 1) t
          (windingDisplacement (b.withParticles 1) (X, Z) (n₂ X)))
    (F : Configuration (b.withParticles 1) →
      LoopBranch (b.withParticles 1) × LoopBranch (b.withParticles 1) → ℝ≥0∞)
    (hF : ∀ X, Measurable (F X)) :
    a * (∫⁻ X in D, ∫⁻ β₁, ∫⁻ β₂,
      F X ((n₁ X, β₁), (n₂ X, β₂)) ∂coordinateBridge 1 ∂coordinateBridge 1) ≤
      probeLocalMass b s t Y Z F := by
  let A := b.withParticles 1
  let ν := coordinateBridge 1
  let μ := (loopBranchReference A).prod (loopBranchReference A)
  let G (X : Configuration A) (r : LoopBranch A × LoopBranch A) :=
    probeArmPairWeight b s t Y Z X r * F X r
  have hG (X : Configuration A) : Measurable (G X) := by
    have h₁ : Measurable (fun r : LoopBranch A × LoopBranch A ↦
        freeLoopBranchWeight A s (X, Y) r.1) :=
      (measurable_freeLoopBranchWeight_fixed A s (X, Y)).comp measurable_fst
    have h₂ : Measurable (fun r : LoopBranch A × LoopBranch A ↦
        freeLoopBranchWeight A t (X, Z) r.2) :=
      (measurable_freeLoopBranchWeight_fixed A t (X, Z)).comp measurable_snd
    exact (h₁.mul h₂).mul (hF X)
  rw [← lintegral_const_mul' _ _ ha, probeLocalMass, ← lintegral_indicator hD]
  apply lintegral_mono
  intro X
  by_cases hX : X ∈ D
  · rw [Set.indicator_of_mem hX]
    let d := displacementPDF A s (windingDisplacement A (X, Y) (n₁ X)) *
      displacementPDF A t (windingDisplacement A (X, Z) (n₂ X))
    have hd : d ≠ ∞ := ENNReal.mul_ne_top
      (ENNReal.prod_ne_top (fun _ _ ↦ ProbabilityTheory.gaussianPDF_ne_top))
      (ENNReal.prod_ne_top (fun _ _ ↦ ProbabilityTheory.gaussianPDF_ne_top))
    change a * (∫⁻ β₁, ∫⁻ β₂, F X ((n₁ X, β₁), (n₂ X, β₂)) ∂ν ∂ν) ≤ ∫⁻ r, G X r ∂μ
    calc
      _ ≤ d * (∫⁻ β₁, ∫⁻ β₂, F X ((n₁ X, β₁), (n₂ X, β₂)) ∂ν ∂ν) :=
        mul_le_mul_of_nonneg_right (hGaussian X hX) zero_le
      _ = ∫⁻ β₁, ∫⁻ β₂, G X ((n₁ X, β₁), (n₂ X, β₂)) ∂ν ∂ν := by
        rw [← lintegral_const_mul' _ _ hd]
        apply lintegral_congr
        intro β₁
        rw [← lintegral_const_mul' _ _ hd]
        rfl
      _ ≤ _ := lintegral_two_windings_noise_le A (n₁ X) (n₂ X) (hG X)
  · rw [Set.indicator_of_notMem hX]
    exact zero_le

/-- Select the winding that represents a specified Euclidean displacement
for each coordinate of a pinned branch. -/
def probeDirectWinding (b : Box) (p : LabelledEndpoints b)
    (d : ConfigurationDisplacement b) : Direction b → ℤ :=
  fun i ↦ windingOfDisp b.side (p.1 i.1 i.2) (p.2 i.1 i.2) (d i)

theorem windingDisplacement_probeDirectWinding (b : Box) (p : LabelledEndpoints b)
    (d : ConfigurationDisplacement b) (hd : displaceConfiguration b p.1 d = p.2) :
    windingDisplacement b p (probeDirectWinding b p d) = d := by
  funext i
  exact windingOfDisp_spec b.side (p.1 i.1 i.2) (p.2 i.1 i.2) (d i)
    (congrFun (congrFun hd i.1) i.2)

set_option maxHeartbeats 650000 in
/-- Compare the old and proposed local integrals at the same anchors.
The proposal's surviving noise mass multiplies the Gaussian lower bound
and the reciprocal of the old heat-kernel upper bound. -/
theorem probeLocalMass_compare_of_direct (b : Box) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (Y Z : Configuration (b.withParticles 1)) {D : Set (Configuration (b.withParticles 1))}
    (hD : MeasurableSet D)
    (n₁ n₂ : Configuration (b.withParticles 1) → (Direction (b.withParticles 1) → ℤ))
    {a C p : ℝ≥0∞} (ha : a ≠ ∞) (hC₀ : C ≠ 0) (hCtop : C ≠ ∞)
    (hHeat : freeTorusHeatKernel b.side (s + t) (Y 0) (Z 0) ≤ C)
    (hGaussian : ∀ X ∈ D,
      a ≤ displacementPDF (b.withParticles 1) s
          (windingDisplacement (b.withParticles 1) (X, Y) (n₁ X)) *
        displacementPDF (b.withParticles 1) t
          (windingDisplacement (b.withParticles 1) (X, Z) (n₂ X)))
    (old new : Configuration (b.withParticles 1) →
      LoopBranch (b.withParticles 1) × LoopBranch (b.withParticles 1) → ℝ≥0∞)
    (hOld : ∀ X r, old X r ≤ 1) (hNew : ∀ X, Measurable (new X))
    (hSurvive : p ≤ ∫⁻ X in D, ∫⁻ β₁, ∫⁻ β₂,
      new X ((n₁ X, β₁), (n₂ X, β₂)) ∂coordinateBridge 1 ∂coordinateBridge 1) :
    (a * p / C) * probeLocalMass b s t Y Z old ≤ probeLocalMass b s t Y Z new := by
  calc
    _ ≤ (a * p / C) * C := mul_le_mul_of_nonneg_left
      ((probeLocalMass_le_anchorHeat b hs ht Y Z old hOld).trans hHeat) zero_le
    _ = a * p := by
      rw [ENNReal.div_eq_inv_mul]
      calc
        _ = (C⁻¹ * C) * (a * p) := by ac_rfl
        _ = _ := by rw [ENNReal.inv_mul_cancel hC₀ hCtop, one_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_left hSurvive zero_le).trans
      (mul_directProbeNoiseMass_le_probeLocalMass b s t Y Z hD n₁ n₂ ha hGaussian new hNew)

/-- The local interacting mass in the canonical loop disintegration, with
any nonnegative path test included. -/
def replantRootLocalMass (b : Box) (v : Interaction) (t : ℝ) {m : ℕ}
    (e : Fin m ⊕ Fin 1 ≃ Fin b.particles) (σ : Equiv.Perm (Fin b.particles))
    (F : LoopPathSample b → ℝ≥0∞) (q : LoopPathSample (b.withParticles m))
    (Y : Configuration (b.withParticles 1)) : ℝ≥0∞ :=
  probeLocalMass b t t Y (replantPermutedMidpoint b e σ q Y).2 (fun X r ↦
    let p := replantLoopRoot b e q Y X r
    replantInteractionWeight b v t σ p * F p)

set_option maxHeartbeats 850000 in
/-- Integrate the local interacting masses against the unchanged exterior
Gaussian density. -/
theorem lintegral_fixedPermutationLoopMeasure_replantRootLocalMass (b : Box) (v : Interaction)
    (t : ℝ) {m : ℕ} (e : Fin m ⊕ Fin 1 ≃ Fin b.particles) (σ : Equiv.Perm (Fin b.particles))
    {F : LoopPathSample b → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F p ∂fixedPermutationLoopMeasure b v t σ) =
      ∫⁻ q, ∫⁻ Y : Configuration (b.withParticles 1),
        replantExteriorFreeWeight b t e σ q Y * replantRootLocalMass b v t e σ F q Y
        ∂volume ∂loopPathReference (b.withParticles m) := by
  rw [lintegral_fixedPermutationLoopMeasure_replantRoot b v t e σ hF]
  apply lintegral_congr
  intro q
  apply lintegral_congr
  intro Y
  have hE : replantExteriorFreeWeight b t e σ q Y ≠ ∞ := by
    unfold replantExteriorFreeWeight freeLoopBranchWeight displacementPDF
    exact ENNReal.mul_ne_top
      (ENNReal.prod_ne_top (fun _ _ ↦ ProbabilityTheory.gaussianPDF_ne_top))
      (ENNReal.prod_ne_top (fun _ _ ↦ ProbabilityTheory.gaussianPDF_ne_top))
  rw [replantRootLocalMass, probeLocalMass, ← lintegral_const_mul' _ _ hE]
  apply lintegral_congr
  intro X
  rw [← lintegral_const_mul' _ _ hE]
  apply lintegral_congr
  intro r
  simp only [mul_assoc]

/-- A uniform comparison against the same exterior data integrates to the
comparison of the two tests under the original fixed-permutation law.
An exterior-dependent survival factor can be included in the old test. -/
theorem mul_lintegral_fixedPermutationLoopMeasure_le_of_replantRootLocalMass (b : Box)
    (v : Interaction) (t : ℝ) {m : ℕ} (e : Fin m ⊕ Fin 1 ≃ Fin b.particles)
    (σ : Equiv.Perm (Fin b.particles)) {old new : LoopPathSample b → ℝ≥0∞}
    (hOld : Measurable old) (hNew : Measurable new) {a : ℝ≥0∞} (ha : a ≠ ∞)
    (hLocal : ∀ q Y,
      a * replantRootLocalMass b v t e σ old q Y ≤ replantRootLocalMass b v t e σ new q Y) :
    a * (∫⁻ p, old p ∂fixedPermutationLoopMeasure b v t σ) ≤
      ∫⁻ p, new p ∂fixedPermutationLoopMeasure b v t σ := by
  rw [lintegral_fixedPermutationLoopMeasure_replantRootLocalMass b v t e σ hOld,
    lintegral_fixedPermutationLoopMeasure_replantRootLocalMass b v t e σ hNew,
    ← lintegral_const_mul' _ _ ha]
  apply lintegral_mono
  intro q
  dsimp only
  rw [← lintegral_const_mul' _ _ ha]
  apply lintegral_mono
  intro Y
  calc
    _ = replantExteriorFreeWeight b t e σ q Y *
        (a * replantRootLocalMass b v t e σ old q Y) := by ac_rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left (hLocal q Y) zero_le

end
end BoseEinstein

