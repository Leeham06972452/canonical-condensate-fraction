import BoseEinstein.SparseFieldPressureMarginal
import BoseEinstein.OpenCyclePositionBath
import BoseEinstein.LongPathLowerBoundCycleDeletion
import BoseEinstein.RootedCycleCoordinates
import BoseEinstein.WeightedEndpointComposition
import BoseEinstein.OpenArmPinnedPathReverse
import BoseEinstein.SoftPathSplit
import Mathlib.Data.Fintype.CardEmbedding

/-! # Removing a contiguous block of whole periods from a long rooted cycle -/

namespace BoseEinstein

open MeasureTheory
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal
open private lintegral_split_pair from BoseEinstein.OpenCycleBathBound
open private measurable_joinedKernel from BoseEinstein.FreeOpenCycleMass
open private openChainWeight_succ measurable_snoc_const from BoseEinstein.OpenChainIntegral

noncomputable section

private theorem integral_staticFieldCoordinate (b : Box) {w : Torus b.side → ℝ}
    (hw : Measurable w) {C : ℝ} (hC : ∀ x, |w x| ≤ C)
    (ω : ConfigurationPath b.particles b.side) (i : Fin b.particles) :
    Integrable (fun u : Time ↦ w (ω u i)) := by
  have hEval : Continuous (fun u : Time ↦ ω u i) := (continuous_pi_iff.mp ω.continuous) i
  exact Integrable.of_bound (hw.comp hEval.measurable).aestronglyMeasurable C
    (Filter.Eventually.of_forall (fun u ↦ by simpa only [Real.norm_eq_abs] using hC (ω u i)))

private theorem staticFieldHalfOccupation_split (b : Box) {m k : ℕ}
    (e : Fin m ⊕ Fin k ≃ Fin b.particles) {w : Torus b.side → ℝ}
    (hw : Measurable w) {C : ℝ} (hC : ∀ x, |w x| ≤ C)
    (ω : ConfigurationPath b.particles b.side) :
    staticFieldHalfOccupation b w ω =
      staticFieldHalfOccupation (b.withParticles m) w
          (restrictConfigurationPath b (fun i ↦ e (.inl i)) ω) +
        staticFieldHalfOccupation (b.withParticles k) w
          (restrictConfigurationPath b (fun i ↦ e (.inr i)) ω) := by
  unfold staticFieldHalfOccupation
  have h (u : Time) : (∑ i : Fin b.particles, w (ω u i)) =
      (∑ i : Fin m, w (ω u (e (.inl i)))) + ∑ i : Fin k, w (ω u (e (.inr i))) := by
    rw [← Equiv.sum_comp e (fun i ↦ w (ω u i)), Fintype.sum_sum_type]
  simp_rw [h]
  exact integral_add (integrable_finsetSum _ (fun i _ ↦ integral_staticFieldCoordinate b hw hC ω _))
    (integrable_finsetSum _ (fun i _ ↦ integral_staticFieldCoordinate b hw hC ω _))

/-- The one-body Boltzmann weight for a half path of duration `t`. -/
abbrev wholePeriodFieldWeight (b : Box) (t : ℝ) (w : Torus b.side → ℝ) :=
  staticFieldHalfWeight b w (-t)

private theorem measurable_wholePeriodFieldWeight (b : Box) (t : ℝ) {w : Torus b.side → ℝ}
    (hw : Measurable w) : Measurable (wholePeriodFieldWeight b t w) :=
  measurable_staticFieldHalfWeight b hw (-t)

private theorem wholePeriodFieldWeight_split (b : Box) {m k : ℕ}
    (e : Fin m ⊕ Fin k ≃ Fin b.particles) (t : ℝ) {w : Torus b.side → ℝ}
    (hw : Measurable w) {C : ℝ} (hC : ∀ x, |w x| ≤ C)
    (ω : ConfigurationPath b.particles b.side) :
    wholePeriodFieldWeight b t w ω =
      wholePeriodFieldWeight (b.withParticles m) t w
          (restrictConfigurationPath b (fun i ↦ e (.inl i)) ω) *
        wholePeriodFieldWeight (b.withParticles k) t w
          (restrictConfigurationPath b (fun i ↦ e (.inr i)) ω) := by
  simp only [wholePeriodFieldWeight, staticFieldHalfWeight]
  rw [staticFieldHalfOccupation_split b e hw hC, mul_add, Real.exp_add,
    ENNReal.ofReal_mul (Real.exp_pos _).le]

/-- After deleting incident interactions, the remaining path still carries
every bath interaction. The field on the removed path factors out exactly,
also for signed fields. -/
theorem wholePeriod_interactionFieldWeight_le_split (b : Box) (v : Interaction)
    {t : ℝ} (ht : 0 ≤ t) {m k : ℕ} (e : Fin m ⊕ Fin k ≃ Fin b.particles)
    {w : Torus b.side → ℝ} (hw : Measurable w) {C : ℝ} (hC : ∀ x, |w x| ≤ C)
    (ω : ConfigurationPath b.particles b.side) :
    let bath := restrictConfigurationPath b (fun i ↦ e (.inl i)) ω
    let arc := restrictConfigurationPath b (fun i ↦ e (.inr i)) ω
    interactionPathWeight b v t ω * wholePeriodFieldWeight b t w ω ≤
      (interactionPathWeight (b.withParticles m) v t bath *
        wholePeriodFieldWeight (b.withParticles m) t w bath) *
          wholePeriodFieldWeight (b.withParticles k) t w arc := by
  intro bath arc
  let I : Fin m ↪ Fin b.particles :=
    ⟨fun i ↦ e (.inl i), fun _ _ h ↦ Sum.inl.inj (e.injective h)⟩
  rw [wholePeriodFieldWeight_split b e t hw hC, mul_assoc]
  exact mul_le_mul' (interactionPathWeight_le_restrict b v ht I ω) le_rfl

/-- Physical interacting half kernel with the static field on all legs. -/
abbrev wholePeriodInteractingFieldKernel (b : Box) (v : Interaction) (t : ℝ)
    (w : Torus b.side → ℝ) := staticFieldEndpointKernel b v t w (-t)

/-- Independent field-weighted bridges with unnormalized heat-kernel mass. -/
def wholePeriodFreeFieldKernel (b : Box) (t : ℝ)
    (w : Torus b.side → ℝ) (p : LabelledEndpoints b) : ℝ≥0∞ :=
  bridgeEndpointKernel b t (wholePeriodFieldWeight b t w) p

/-- The bath and the removed legs can be evaluated on their own endpoint
arrays after the pair interactions incident to the removed legs are dropped. -/
theorem wholePeriod_interactingFieldKernel_le_split (b : Box) (v : Interaction)
    {t : ℝ} (ht : 0 ≤ t) {m k : ℕ} (e : Fin m ⊕ Fin k ≃ Fin b.particles)
    {w : Torus b.side → ℝ} (hw : Measurable w) {C : ℝ} (hC : ∀ x, |w x| ≤ C)
    (p : LabelledEndpoints b) :
    wholePeriodInteractingFieldKernel b v t w p ≤
      wholePeriodInteractingFieldKernel (b.withParticles m) v t w (splitLoopEndpoints b e p).1 *
        wholePeriodFreeFieldKernel (b.withParticles k) t w (splitLoopEndpoints b e p).2 := by
  have hBath : Measurable (fun ω ↦ interactionPathWeight (b.withParticles m) v t ω *
      wholePeriodFieldWeight (b.withParticles m) t w ω) :=
    (measurable_interactionPathWeight (b.withParticles m) v t).mul
      (measurable_wholePeriodFieldWeight (b.withParticles m) t hw)
  have hArc := measurable_wholePeriodFieldWeight (b.withParticles k) t hw
  unfold wholePeriodInteractingFieldKernel staticFieldEndpointKernel wholePeriodFreeFieldKernel
  rw [splitLoopEndpoints_fst, splitLoopEndpoints_snd, ← bridgeEndpointKernel_split b e t p hBath hArc]
  exact bridgeEndpointKernel_mono_weight b t p (wholePeriod_interactionFieldWeight_le_split b v ht e hw hC)

/-- Insert the ordered removed legs just before the bath root. Swapping the
two destinations sends the last removed leg into the retained cycle and
sends the bath predecessor into the first removed leg. -/
def wholePeriodSplicePermutation {N m k : ℕ} (e : Fin m ⊕ Fin (k + 1) ≃ Fin N)
    (τ : Equiv.Perm (Fin m)) (root : Fin m) : Equiv.Perm (Fin N) :=
  Equiv.swap (e (.inl root)) (e (.inr 0)) * loopPermutationOfBlocks e τ (finRotate (k + 1))

private theorem wholePeriodSplicePermutation_inl {N m k : ℕ}
    (e : Fin m ⊕ Fin (k + 1) ≃ Fin N) (τ : Equiv.Perm (Fin m)) (root i : Fin m) :
    wholePeriodSplicePermutation e τ root (e (.inl i)) =
      if τ i = root then e (.inr 0) else e (.inl (τ i)) := by
  classical
  rw [wholePeriodSplicePermutation, Equiv.Perm.mul_apply, loopPermutationOfBlocks_apply_inl]
  split_ifs with h
  · rw [h, Equiv.swap_apply_left]
  · exact Equiv.swap_apply_of_ne_of_ne (fun he ↦ h (Sum.inl.inj (e.injective he)))
      (fun he ↦ by cases e.injective he)

private theorem wholePeriodSplicePermutation_inr {N m k : ℕ}
    (e : Fin m ⊕ Fin (k + 1) ≃ Fin N) (τ : Equiv.Perm (Fin m)) (root : Fin m) (i : Fin (k + 1)) :
    wholePeriodSplicePermutation e τ root (e (.inr i)) =
      if finRotate (k + 1) i = 0 then e (.inl root) else e (.inr (finRotate (k + 1) i)) := by
  classical
  rw [wholePeriodSplicePermutation, Equiv.Perm.mul_apply, loopPermutationOfBlocks_apply_inr]
  split_ifs with h
  · rw [h, Equiv.swap_apply_right]
  · exact Equiv.swap_apply_of_ne_of_ne (fun he ↦ by cases e.injective he)
      (fun he ↦ h (Sum.inr.inj (e.injective he)))

/-- A block of consecutive legs that ends in the retained labels has a
bath permutation obtained by closing its one missing link. -/
theorem exists_wholePeriodSplicePermutation_of_consecutive {N m k : ℕ}
    (e : Fin m ⊕ Fin (k + 1) ≃ Fin N) (σ : Equiv.Perm (Fin N)) (root : Fin m)
    (hNext : ∀ i : Fin k, σ (e (.inr i.castSucc)) = e (.inr i.succ))
    (hLast : σ (e (.inr (Fin.last k))) = e (.inl root)) :
    ∃ τ : Equiv.Perm (Fin m), σ = wholePeriodSplicePermutation e τ root := by
  let swap := Equiv.swap (e (.inl root)) (e (.inr 0))
  let π := swap * σ
  have hArc (j : Fin (k + 1)) : π (e (.inr j)) = e (.inr (finRotate (k + 1) j)) := by
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [π, Equiv.Perm.mul_apply, hLast, finRotate_last, swap, Equiv.swap_apply_left]
    · have hRotate : finRotate (k + 1) i.castSucc = i.succ := by
        apply Fin.ext
        exact congrArg Fin.val (finRotate_of_lt i.isLt)
      have hL : e (.inr i.succ) ≠ e (.inl root) := by
        intro h
        cases e.injective h
      have hR : e (.inr i.succ) ≠ e (.inr 0) :=
        fun h ↦ i.succ_ne_zero (Sum.inr.inj (e.injective h))
      simp only [π, Equiv.Perm.mul_apply, hNext, hRotate, swap, Equiv.swap_apply_of_ne_of_ne hL hR]
  have hBath (i : Fin m) : ∃ j : Fin m, π (e (.inl i)) = e (.inl j) := by
    generalize he : e.symm (π (e (.inl i))) = a
    have ha : π (e (.inl i)) = e a := (e.apply_symm_apply _).symm.trans (congrArg e he)
    cases a with
    | inl j => exact ⟨j, ha⟩
    | inr j =>
      let j' := (finRotate (k + 1)).symm j
      have h' : π (e (.inr j')) = e (.inr j) := by
        rw [hArc, Equiv.apply_symm_apply]
      have h := e.injective (π.injective (ha.trans h'.symm))
      cases h
  let f (i : Fin m) := (hBath i).choose
  have hf (i : Fin m) : π (e (.inl i)) = e (.inl (f i)) := (hBath i).choose_spec
  have hInjective : Function.Injective f := by
    intro i j hij
    exact Sum.inl.inj (e.injective (π.injective (by rw [hf, hf, hij])))
  let τ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hInjective)
  have hπ : π = loopPermutationOfBlocks e τ (finRotate (k + 1)) := by
    ext x
    obtain ⟨a, rfl⟩ := e.surjective x
    cases a with
    | inl i => rw [hf, loopPermutationOfBlocks_apply_inl]; rfl
    | inr j => rw [hArc, loopPermutationOfBlocks_apply_inr]
  refine ⟨τ, ?_⟩
  rw [wholePeriodSplicePermutation, ← hπ]
  ext i
  simp [π, swap]

private theorem wholePeriod_restrict_relabel_splice_inl (b : Box) {m k : ℕ}
    (e : Fin m ⊕ Fin (k + 1) ≃ Fin b.particles) (τ : Equiv.Perm (Fin m)) (root : Fin m)
    (Y : Configuration b) :
    restrictConfiguration b (fun i ↦ e (.inl i))
        (relabelConfiguration b (wholePeriodSplicePermutation e τ root) Y) =
      relabelConfiguration (b.withParticles m) τ
        (Function.update (restrictConfiguration b (fun i ↦ e (.inl i)) Y) root (Y (e (.inr 0)))) := by
  ext i : 1
  simp only [restrictConfiguration, Function.comp_apply, relabelConfiguration_apply,
    wholePeriodSplicePermutation_inl]
  by_cases h : τ i = root <;> simp [h, Function.update]

private theorem wholePeriod_restrict_relabel_splice_inr (b : Box) {m k : ℕ}
    (e : Fin m ⊕ Fin (k + 1) ≃ Fin b.particles) (τ : Equiv.Perm (Fin m)) (root : Fin m)
    (Y : Configuration b) :
    restrictConfiguration b (fun i ↦ e (.inr i))
        (relabelConfiguration b (wholePeriodSplicePermutation e τ root) Y) =
      relabelConfiguration (b.withParticles (k + 1)) (finRotate (k + 1))
        (Function.update (restrictConfiguration b (fun i ↦ e (.inr i)) Y) 0 (Y (e (.inl root)))) := by
  ext i : 1
  simp only [restrictConfiguration, Function.comp_apply, relabelConfiguration_apply,
    wholePeriodSplicePermutation_inr]
  by_cases h : finRotate (k + 1) i = 0
  · rw [ite_eq_left h, h, Function.update_self]
  · rw [ite_eq_right h, Function.update_of_ne h]
    rfl

/-- On a spliced permutation branch, discarding incident interactions
gives two open endpoint pairs. The ordered arc runs from its first vertex
to the bath root, and the retained interacting bath runs in the other
direction. Both retain the original static field. -/
theorem wholePeriod_interactingFieldPair_le_openBath_mul_arc (b : Box) (v : Interaction)
    {t : ℝ} (ht : 0 ≤ t) {m k : ℕ} (e : Fin m ⊕ Fin (k + 1) ≃ Fin b.particles)
    (τ : Equiv.Perm (Fin m)) (root : Fin m)
    {w : Torus b.side → ℝ} (hw : Measurable w) {C : ℝ} (hC : ∀ x, |w x| ≤ C)
    (X Y : Configuration b) :
    let σ := wholePeriodSplicePermutation e τ root
    let bath := (splitLoopEndpoints b e (X, Y)).1
    let arc := (splitLoopEndpoints b e (X, Y)).2
    let y := arc.2 0
    let z := bath.2 root
    let K := wholePeriodInteractingFieldKernel (b.withParticles m) v t w
    let F := wholePeriodFreeFieldKernel (b.withParticles (k + 1)) t w
    wholePeriodInteractingFieldKernel b v t w (X, Y) *
        wholePeriodInteractingFieldKernel b v t w (X, relabelConfiguration b σ Y) ≤
      (K bath * K (bath.1, relabelConfiguration (b.withParticles m) τ
          (Function.update bath.2 root y))) *
        (F arc * F (arc.1, relabelConfiguration (b.withParticles (k + 1)) (finRotate (k + 1))
          (Function.update arc.2 0 z))) := by
  intro σ bath arc y z K F
  have h₁ := wholePeriod_interactingFieldKernel_le_split b v ht e hw hC (X, Y)
  have h₂ := wholePeriod_interactingFieldKernel_le_split b v ht e hw hC
    (X, relabelConfiguration b σ Y)
  have hBath : (splitLoopEndpoints b e (X, relabelConfiguration b σ Y)).1 =
      (bath.1, relabelConfiguration (b.withParticles m) τ (Function.update bath.2 root y)) := by
    simp only [bath, y, arc, splitLoopEndpoints_fst, splitLoopEndpoints_snd, restrictEndpoints]
    exact Prod.ext rfl (wholePeriod_restrict_relabel_splice_inl b e τ root Y)
  have hArc : (splitLoopEndpoints b e (X, relabelConfiguration b σ Y)).2 =
      (arc.1, relabelConfiguration (b.withParticles (k + 1)) (finRotate (k + 1))
        (Function.update arc.2 0 z)) := by
    simp only [bath, z, arc, splitLoopEndpoints_fst, splitLoopEndpoints_snd, restrictEndpoints]
    exact Prod.ext rfl (wholePeriod_restrict_relabel_splice_inr b e τ root Y)
  rw [hBath, hArc] at h₂
  exact (mul_le_mul' h₁ h₂).trans_eq (mul_mul_mul_comm _ _ _ _)

/-- Write a pair of half-period kernels with their root opened at `x` and
`y`, sharing all other cut coordinates. -/
def wholePeriodPinnedEndpointPair (b : Box) (K : LabelledEndpoints b → ℝ≥0∞)
    (σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles) (x y : Torus b.side)
    (p : Configuration b × BathConfiguration b root) : ℝ≥0∞ :=
  K (p.1, (splitRootConfiguration b root).symm (x, p.2)) *
    K (p.1, relabelConfiguration b σ ((splitRootConfiguration b root).symm (y, p.2)))

private theorem measurable_wholePeriodPinnedEndpointPair (b : Box)
    {K : LabelledEndpoints b → ℝ≥0∞} (hK : Measurable K)
    (σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles) (x y : Torus b.side) :
    Measurable (wholePeriodPinnedEndpointPair b K σ root x y) := by
  have hRoot (r : Torus b.side) : Measurable (fun p : Configuration b × BathConfiguration b root ↦
      (splitRootConfiguration b root).symm (r, p.2)) :=
    (splitRootConfiguration b root).symm.measurable.comp (measurable_const.prodMk measurable_snd)
  exact (hK.comp (measurable_fst.prodMk (hRoot x))).mul
    (hK.comp (measurable_fst.prodMk ((relabelConfiguration b σ).measurable.comp (hRoot y))))

private theorem update_mergeRoot (b : Box) (root : Fin b.particles) (x y : Torus b.side)
    (p : BathConfiguration b root) :
    Function.update ((splitRootConfiguration b root).symm (x, p)) root y =
      (splitRootConfiguration b root).symm (y, p) := by
  funext i
  by_cases h : i = root
  · subst i
    rw [Function.update_self, mergeRootConfiguration_root]
  · rw [Function.update_of_ne h, mergeRootConfiguration_bath b root x p ⟨i, h⟩,
      mergeRootConfiguration_bath b root y p ⟨i, h⟩]

/-- Condition on the two cut positions of the inserted segment. The rooted
bath integral factors from the entire field-weighted arc integral. A test
on the arc may localize an interior phase-zero vertex at the observation
point. This is a fixed-permutation bound before summing label choices. -/
theorem wholePeriod_lintegral_pinnedSplice_le_openBath_mul_arc (b : Box) (v : Interaction)
    {t : ℝ} (ht : 0 ≤ t) {m k : ℕ} (e : Fin m ⊕ Fin (k + 1) ≃ Fin b.particles)
    (τ : Equiv.Perm (Fin m)) (root : Fin m)
    {w : Torus b.side → ℝ} (hw : Measurable w) {C : ℝ} (hC : ∀ x, |w x| ≤ C)
    (y z : Torus b.side)
    {g : Configuration (b.withParticles (k + 1)) × BathConfiguration (b.withParticles (k + 1)) 0 → ℝ≥0∞}
    (hg : Measurable g) :
    let B := b.withParticles m
    let A := b.withParticles (k + 1)
    let σ := wholePeriodSplicePermutation e τ root
    let E := splitCycleConfiguration b e
    let phase (p : BathConfiguration B root × BathConfiguration A 0) :=
      E.symm ((splitRootConfiguration B root).symm (z, p.1), (splitRootConfiguration A 0).symm (y, p.2))
    let K := wholePeriodInteractingFieldKernel b v t w
    let bath := wholePeriodPinnedEndpointPair B (wholePeriodInteractingFieldKernel B v t w) τ root z y
    let arc := wholePeriodPinnedEndpointPair A (wholePeriodFreeFieldKernel A t w) (finRotate (k + 1)) 0 y z
    (∫⁻ X : Configuration b, ∫⁻ p : BathConfiguration B root × BathConfiguration A 0,
      K (X, phase p) * K (X, relabelConfiguration b σ (phase p)) * g ((E X).2, p.2)
        ∂(volume.prod volume)) ≤
      (∫⁻ p, bath p ∂(volume.prod volume)) * ∫⁻ p, arc p * g p ∂(volume.prod volume) := by
  intro B A σ E phase K bath arc
  have hK : Measurable (wholePeriodInteractingFieldKernel B v t w) :=
    measurable_bridgeEndpointKernel B t ((measurable_interactionPathWeight B v t).mul
      (measurable_wholePeriodFieldWeight B t hw))
  have hF : Measurable (wholePeriodFreeFieldKernel A t w) :=
    measurable_bridgeEndpointKernel A t (measurable_wholePeriodFieldWeight A t hw)
  have hBath : Measurable bath := measurable_wholePeriodPinnedEndpointPair B hK τ root z y
  have hArc : Measurable arc := measurable_wholePeriodPinnedEndpointPair A hF (finRotate (k + 1)) 0 y z
  have hDom (X : Configuration b) (p : BathConfiguration B root × BathConfiguration A 0) :
      K (X, phase p) * K (X, relabelConfiguration b σ (phase p)) ≤
        bath ((E X).1, p.1) * arc ((E X).2, p.2) := by
    have h := wholePeriod_interactingFieldPair_le_openBath_mul_arc b v ht e τ root hw hC X (phase p)
    have hp : E (phase p) = ((splitRootConfiguration B root).symm (z, p.1),
        (splitRootConfiguration A 0).symm (y, p.2)) := E.apply_symm_apply _
    have hBathE : (splitLoopEndpoints b e (X, phase p)).1 =
        ((E X).1, (splitRootConfiguration B root).symm (z, p.1)) := by
      change ((E X).1, (E (phase p)).1) = _
      rw [hp]
    have hArcE : (splitLoopEndpoints b e (X, phase p)).2 =
        ((E X).2, (splitRootConfiguration A 0).symm (y, p.2)) := by
      change ((E X).2, (E (phase p)).2) = _
      rw [hp]
    simp only [hBathE, hArcE, mergeRootConfiguration_root] at h
    rw [update_mergeRoot B root z y p.1, update_mergeRoot A 0 y z p.2] at h
    exact h
  calc
    _ ≤ ∫⁻ X : Configuration b, ∫⁻ p : BathConfiguration B root × BathConfiguration A 0,
        bath ((E X).1, p.1) * (arc ((E X).2, p.2) * g ((E X).2, p.2)) ∂(volume.prod volume) := by
      refine lintegral_mono (fun X ↦ lintegral_mono fun p ↦ ?_)
      rw [← mul_assoc]
      exact mul_le_mul' (hDom X p) le_rfl
    _ = ∫⁻ X : Configuration B × Configuration A, ∫⁻ p : BathConfiguration B root × BathConfiguration A 0,
        bath (X.1, p.1) * (arc (X.2, p.2) * g (X.2, p.2)) ∂(volume.prod volume) ∂(volume.prod volume) :=
      (measurePreserving_splitCycleConfiguration b e).lintegral_comp_emb E.measurableEmbedding
        (fun X : Configuration B × Configuration A ↦
          ∫⁻ p : BathConfiguration B root × BathConfiguration A 0,
            bath (X.1, p.1) * (arc (X.2, p.2) * g (X.2, p.2)) ∂(volume.prod volume))
    _ = _ := lintegral_split_pair volume volume volume volume hBath (hArc.mul hg)

/-- Complete an ordered choice of removed labels with the complementary
bath coordinates. The completion depends only on the ordered choice. -/
def wholePeriodLabels {N m k : ℕ} (hN : m + k = N) (a : Fin k ↪ Fin N) :
    Fin m ⊕ Fin k ≃ Fin N := by
  classical
  let R := Set.range a
  let A : Fin k ≃ R := Equiv.ofInjective a a.injective
  have hR : Fintype.card R = k := (Fintype.card_congr A).symm.trans (Fintype.card_fin k)
  have hB : Fintype.card (Rᶜ : Set (Fin N)) = m := by
    rw [Fintype.card_compl_set, Fintype.card_fin, hR, ← hN, Nat.add_sub_cancel]
  exact ((Fintype.equivFinOfCardEq hB).symm.sumCongr A).trans
    ((Equiv.sumComm _ _).trans (Equiv.Set.sumCompl R))

@[simp] theorem wholePeriodLabels_inr {N m k : ℕ} (hN : m + k = N)
    (a : Fin k ↪ Fin N) (i : Fin k) : wholePeriodLabels hN a (.inr i) = a i := rfl

private theorem wholePeriodSplicePermutation_power_inr {N m k : ℕ}
    (e : Fin m ⊕ Fin (k + 1) ≃ Fin N) (τ : Equiv.Perm (Fin m)) (root : Fin m) (j : Fin (k + 1)) :
    ((wholePeriodSplicePermutation e τ root) ^ j.val) (e (.inr 0)) = e (.inr j) := by
  induction j using Fin.induction with
  | zero => rfl
  | succ i ih =>
    have hRotate : finRotate (k + 1) i.castSucc = i.succ := by
      apply Fin.ext
      exact congrArg Fin.val (finRotate_of_lt i.isLt)
    rw [Fin.val_succ, pow_succ', Equiv.Perm.mul_apply, ← Fin.val_castSucc i, ih,
      wholePeriodSplicePermutation_inr, hRotate, ite_eq_right i.succ_ne_zero]

private theorem wholePeriodSplicePermutation_power_end {N m k : ℕ}
    (e : Fin m ⊕ Fin (k + 1) ≃ Fin N) (τ : Equiv.Perm (Fin m)) (root : Fin m) :
    ((wholePeriodSplicePermutation e τ root) ^ (k + 1)) (e (.inr 0)) = e (.inl root) := by
  have h := wholePeriodSplicePermutation_power_inr e τ root (Fin.last k)
  rw [Fin.val_last] at h
  rw [pow_succ', Equiv.Perm.mul_apply, h, wholePeriodSplicePermutation_inr, finRotate_last, ite_eq_left rfl]

private theorem wholePeriodSplicePermutation_prefix_injective {N m k : ℕ}
    (e : Fin m ⊕ Fin (k + 1) ≃ Fin N) (τ : Equiv.Perm (Fin m)) (root : Fin m) :
    Function.Injective (fun j : Fin (k + 2) ↦
      ((wholePeriodSplicePermutation e τ root) ^ j.val) (e (.inr 0))) := by
  intro i j h
  revert h
  refine Fin.lastCases ?_ (fun i ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j ↦ ?_) j
  · intro _
    rfl
  · simp only [Fin.val_last, Fin.val_castSucc, wholePeriodSplicePermutation_power_inr,
      wholePeriodSplicePermutation_power_end]
    intro h
    cases e.injective h
  · simp only [Fin.val_last, Fin.val_castSucc, wholePeriodSplicePermutation_power_inr,
      wholePeriodSplicePermutation_power_end]
    intro h
    cases e.injective h
  · simp only [Fin.val_castSucc, wholePeriodSplicePermutation_power_inr, e.injective.eq_iff,
      Sum.inr.injEq, Fin.castSucc_inj]
    exact id

private theorem wholePeriod_longCycle_iff_prefix_injective {N : ℕ}
    (σ : Equiv.Perm (Fin N)) (root : Fin N) (k : ℕ) :
    k + 1 < rootedCycleLength σ root ↔
      Function.Injective (fun j : Fin (k + 2) ↦ (σ ^ j.val) root) := by
  classical
  constructor
  · intro h i j hij
    have hNonfixed : σ root ≠ root := by
      intro hf
      have hOne : rootedCycleLength σ root = 1 := by simp [rootedCycleLength, rootedCycleWord, hf]
      omega
    have hLen : (σ.toList root).length = rootedCycleLength σ root := by
      simp [rootedCycleLength, rootedCycleWord, hNonfixed]
    have hi : i.val < (σ.toList root).length := by have := i.isLt; omega
    have hj : j.val < (σ.toList root).length := by have := j.isLt; omega
    have hEq : (σ.toList root)[i.val] = (σ.toList root)[j.val] := by
      rwa [Equiv.Perm.getElem_toList, Equiv.Perm.getElem_toList]
    exact Fin.ext ((σ.nodup_toList root).getElem_inj.mp hEq)
  · intro h
    by_contra! hLen
    have hPos := rootedCycleLength_pos σ root
    have hReturn : (σ ^ rootedCycleLength σ root) root = root := by
      by_cases hf : σ root = root
      · simpa only [rootedCycleLength, rootedCycleWord, ite_eq_left hf, List.length_singleton,
          pow_one] using hf
      · change (σ ^ (rootedCycleWord σ root).length) root = root
        rw [rootedCycleWord, ite_eq_right hf, Equiv.Perm.length_toList,
          ← (Equiv.Perm.isCycle_cycleOf σ hf).orderOf, ← Equiv.Perm.cycleOf_pow_apply_self,
          pow_orderOf_eq_one, Equiv.Perm.one_apply]
    let i : Fin (k + 2) := ⟨rootedCycleLength σ root, by omega⟩
    have hi : i = 0 := h (show (σ ^ i.val) root = (σ ^ (0 : Fin (k + 2)).val) root by
      simpa only [i, Fin.val_zero, pow_zero, Equiv.Perm.one_apply] using hReturn)
    exact hPos.ne' (congrArg Fin.val hi)

/-- The ordered removed labels, marked retained root, and bath permutation
enumerate each long-cycle permutation with its first removed label exactly
once. An interior observation vertex is obtained by advancing the first
removed label along the cycle. -/
def wholePeriodSpliceEquiv {N m k : ℕ} (hN : m + (k + 1) = N) :
    ((Fin (k + 1) ↪ Fin N) × (Fin m × Equiv.Perm (Fin m))) ≃
      {p : Fin N × Equiv.Perm (Fin N) // k + 1 < rootedCycleLength p.2 p.1} := by
  let F (p : (Fin (k + 1) ↪ Fin N) × (Fin m × Equiv.Perm (Fin m))) :
      {p : Fin N × Equiv.Perm (Fin N) // k + 1 < rootedCycleLength p.2 p.1} :=
    ⟨(p.1 0, wholePeriodSplicePermutation (wholePeriodLabels hN p.1) p.2.2 p.2.1),
      (wholePeriod_longCycle_iff_prefix_injective _ _ k).mpr
        (wholePeriodSplicePermutation_prefix_injective (wholePeriodLabels hN p.1) p.2.2 p.2.1)⟩
  refine Equiv.ofBijective F ⟨?_, ?_⟩
  · rintro ⟨a, root, τ⟩ ⟨a', root', τ'⟩ h
    have hStart : a 0 = a' 0 := congrArg (fun p ↦ p.val.1) h
    have hPerm : wholePeriodSplicePermutation (wholePeriodLabels hN a) τ root =
        wholePeriodSplicePermutation (wholePeriodLabels hN a') τ' root' :=
      congrArg (fun p ↦ p.val.2) h
    have hLabels : a = a' := by
      apply Function.Embedding.ext
      intro j
      have h₁ := wholePeriodSplicePermutation_power_inr (wholePeriodLabels hN a) τ root j
      have h₂ := wholePeriodSplicePermutation_power_inr (wholePeriodLabels hN a') τ' root' j
      simp only [wholePeriodLabels_inr] at h₁ h₂
      rw [hPerm, hStart] at h₁
      exact h₁.symm.trans h₂
    subst a'
    let e := wholePeriodLabels hN a
    have hRoot : root = root' := by
      have h₁ := wholePeriodSplicePermutation_power_end e τ root
      have h₂ := wholePeriodSplicePermutation_power_end e τ' root'
      change wholePeriodSplicePermutation e τ root = wholePeriodSplicePermutation e τ' root' at hPerm
      rw [hPerm] at h₁
      exact Sum.inl.inj (e.injective (h₁.symm.trans h₂))
    subst root'
    have hBath : τ = τ' := by
      unfold wholePeriodSplicePermutation at hPerm
      have hBlocks := mul_left_cancel hPerm
      change loopPermutationOfBlocks e τ (finRotate (k + 1)) =
        loopPermutationOfBlocks e τ' (finRotate (k + 1)) at hBlocks
      apply Equiv.ext
      intro i
      have hi := congrArg (fun p : Equiv.Perm (Fin N) ↦ p (e (.inl i))) hBlocks
      change loopPermutationOfBlocks e τ (finRotate (k + 1)) (e (.inl i)) =
        loopPermutationOfBlocks e τ' (finRotate (k + 1)) (e (.inl i)) at hi
      rw [loopPermutationOfBlocks_apply_inl, loopPermutationOfBlocks_apply_inl] at hi
      exact Sum.inl.inj (e.injective hi)
    subst τ'
    rfl
  · rintro ⟨⟨start, σ⟩, hLong⟩
    have hPrefix := (wholePeriod_longCycle_iff_prefix_injective σ start k).mp hLong
    let a : Fin (k + 1) ↪ Fin N :=
      ⟨fun i ↦ (σ ^ i.val) start, fun i j hij ↦ Fin.castSucc_inj.mp
        (hPrefix (show (σ ^ i.castSucc.val) start = (σ ^ j.castSucc.val) start from hij))⟩
    let e := wholePeriodLabels hN a
    have hNext (i : Fin k) : σ (e (.inr i.castSucc)) = e (.inr i.succ) := by
      change σ ((σ ^ i.val) start) = (σ ^ (i.val + 1)) start
      rw [pow_succ', Equiv.Perm.mul_apply]
    obtain ⟨r, hr⟩ := e.surjective ((σ ^ (k + 1)) start)
    cases r with
    | inl root =>
      have hLast : σ (e (.inr (Fin.last k))) = e (.inl root) := by
        rw [hr]
        change σ ((σ ^ k) start) = (σ ^ (k + 1)) start
        rw [pow_succ', Equiv.Perm.mul_apply]
      obtain ⟨τ, hτ⟩ := exists_wholePeriodSplicePermutation_of_consecutive e σ root hNext hLast
      refine ⟨(a, root, τ), Subtype.ext (Prod.ext ?_ hτ.symm)⟩
      change (σ ^ (0 : ℕ)) start = start
      simp
    | inr i =>
      have hi : i.castSucc = Fin.last (k + 1) := hPrefix
        (show (σ ^ i.castSucc.val) start = (σ ^ (Fin.last (k + 1)).val) start from hr)
      have hv := congrArg Fin.val hi
      have := i.isLt
      simp only [Fin.val_castSucc, Fin.val_last] at hv
      omega

private theorem wholePeriod_rootedCycleLength_eq_of_sameCycle {N : ℕ}
    (σ : Equiv.Perm (Fin N)) {x y : Fin N} (h : σ.SameCycle x y) :
    rootedCycleLength σ x = rootedCycleLength σ y := by
  classical
  have hSet : rootedCycleSet σ x = rootedCycleSet σ y := by
    ext j
    change j ∈ rootedCycleWord σ x ↔ j ∈ rootedCycleWord σ y
    rw [mem_rootedCycleWord_iff, mem_rootedCycleWord_iff]
    exact ⟨h.symm.trans, h.trans⟩
  have hCard (j : Fin N) : Fintype.card (rootedCycleSet σ j) = rootedCycleLength σ j :=
    (Fintype.card_congr (rootedCycleIndexEquiv σ j)).symm.trans (Fintype.card_fin _)
  rw [← hCard x, ← hCard y]
  exact Fintype.card_congr (Equiv.subtypeEquivRight (fun _ ↦ by rw [hSet]))

private def wholePeriodAdvanceRoot {N : ℕ} (k steps : ℕ) :
    {p : Fin N × Equiv.Perm (Fin N) // k + 1 < rootedCycleLength p.2 p.1} ≃
      {p : Fin N × Equiv.Perm (Fin N) // k + 1 < rootedCycleLength p.2 p.1} where
  toFun p := ⟨((p.val.2 ^ steps) p.val.1, p.val.2), by
    have h : p.val.2.SameCycle p.val.1 ((p.val.2 ^ steps) p.val.1) :=
      Equiv.Perm.sameCycle_pow_right.mpr (Equiv.Perm.SameCycle.refl _ _)
    change k + 1 < rootedCycleLength p.val.2 ((p.val.2 ^ steps) p.val.1)
    rw [← wholePeriod_rootedCycleLength_eq_of_sameCycle _ h]
    exact p.property⟩
  invFun p := ⟨((p.val.2 ^ steps).symm p.val.1, p.val.2), by
    let q := (p.val.2 ^ steps).symm p.val.1
    have h : p.val.2.SameCycle q ((p.val.2 ^ steps) q) :=
      Equiv.Perm.sameCycle_pow_right.mpr (Equiv.Perm.SameCycle.refl _ _)
    rw [Equiv.apply_symm_apply] at h
    change k + 1 < rootedCycleLength p.val.2 q
    rw [wholePeriod_rootedCycleLength_eq_of_sameCycle _ h]
    exact p.property⟩
  left_inv p := Subtype.ext (Prod.ext ((p.val.2 ^ steps).symm_apply_apply p.val.1) rfl)
  right_inv p := Subtype.ext (Prod.ext ((p.val.2 ^ steps).apply_symm_apply p.val.1) rfl)

/-- The same splice enumeration when the observed vertex is a specified
vertex of the removed arc. For two equal halves this is their shared cut. -/
def wholePeriodSpliceEquivAt {N m k : ℕ} (hN : m + (k + 1) = N) (i : Fin (k + 1)) :
    ((Fin (k + 1) ↪ Fin N) × (Fin m × Equiv.Perm (Fin m))) ≃
      {p : Fin N × Equiv.Perm (Fin N) // k + 1 < rootedCycleLength p.2 p.1} :=
  (wholePeriodSpliceEquiv hN).trans (wholePeriodAdvanceRoot k i.val)

@[simp] theorem wholePeriodSpliceEquivAt_apply {N m k : ℕ} (hN : m + (k + 1) = N)
    (i : Fin (k + 1)) (a : Fin (k + 1) ↪ Fin N) (root : Fin m) (τ : Equiv.Perm (Fin m)) :
    (wholePeriodSpliceEquivAt hN i (a, root, τ)).val =
      (a i, wholePeriodSplicePermutation (wholePeriodLabels hN a) τ root) := by
  change (((wholePeriodSplicePermutation (wholePeriodLabels hN a) τ root) ^ i.val) (a 0),
    wholePeriodSplicePermutation (wholePeriodLabels hN a) τ root) = _
  exact Prod.ext (wholePeriodSplicePermutation_power_inr (wholePeriodLabels hN a) τ root i) rfl

/-- Summing over the ordered deleted labels cancels their falling factorial
against the original canonical factorial. The residual canonical weight is
the reciprocal of the retained sector's factorial. -/
theorem wholePeriod_sum_longBranches_le {N m k : ℕ} (hN : m + (k + 1) = N) (i : Fin (k + 1))
    (F : {p : Fin N × Equiv.Perm (Fin N) // k + 1 < rootedCycleLength p.2 p.1} → ℝ≥0∞)
    (G : Fin m × Equiv.Perm (Fin m) → ℝ≥0∞)
    (h : ∀ a p, F (wholePeriodSpliceEquivAt hN i (a, p)) ≤ G p) :
    (N.factorial : ℝ≥0∞)⁻¹ * (∑ p, F p) ≤ (m.factorial : ℝ≥0∞)⁻¹ * ∑ p, G p := by
  classical
  let A := Fin (k + 1) ↪ Fin N
  let M : ℝ≥0∞ := m.factorial
  let J : ℝ≥0∞ := N.factorial
  let C : ℝ≥0∞ := Fintype.card A
  let V := ∑ p, G p
  have hCount : C * M = J := by
    have hk : k + 1 ≤ N := by omega
    have hm : N - (k + 1) = m := by omega
    have hc : Fintype.card A * m.factorial = N.factorial := by
      rw [show Fintype.card A = N.descFactorial (k + 1) by simp [A], Nat.mul_comm,
        ← hm, Nat.factorial_mul_descFactorial hk]
    simpa only [C, M, J, Nat.cast_mul] using congrArg (fun n : ℕ ↦ (n : ℝ≥0∞)) hc
  have hM : M ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hJ : J ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hMTop : M ≠ ∞ := ENNReal.natCast_ne_top _
  have hJTop : J ≠ ∞ := ENNReal.natCast_ne_top _
  have hSum : (∑ p, F p) ≤ C * V := by
    rw [← Equiv.sum_comp (wholePeriodSpliceEquivAt hN i) F, Fintype.sum_prod_type]
    calc
      _ ≤ ∑ _a : A, V := Finset.sum_le_sum (fun a _ ↦ Finset.sum_le_sum (fun p _ ↦ h a p))
      _ = _ := by simp [C, nsmul_eq_mul]
  calc
    _ ≤ J⁻¹ * (C * V) := mul_le_mul' le_rfl hSum
    _ = J⁻¹ * (C * (M * (M⁻¹ * V))) := by rw [← mul_assoc M, ENNReal.mul_inv_cancel hM hMTop, one_mul]
    _ = M⁻¹ * V := by rw [← mul_assoc C, hCount, ← mul_assoc J⁻¹, ENNReal.inv_mul_cancel hJ hJTop, one_mul]

/-- The unnormalized physical open bath kernel in one permutation branch. -/
def wholePeriodOpenBathWeight (b : Box) (v : Interaction) (t : ℝ) (w : Torus b.side → ℝ)
    (root : Fin b.particles) (σ : Equiv.Perm (Fin b.particles)) (z y : Torus b.side) : ℝ≥0∞ :=
  ∫⁻ p, wholePeriodPinnedEndpointPair b (wholePeriodInteractingFieldKernel b v t w) σ root z y p
    ∂(volume.prod volume)

/-- Mass of the open field-weighted arc with an observation at the
prescribed interior vertex. Each leg has duration `2 * t`. -/
def wholePeriodArcWeight (L : SideLength) (k : ℕ) (t : ℝ) (w : Torus L → ℝ)
    (mark : Fin (k + 1)) (f : Torus L → ℝ≥0∞) (y z : Torus L) : ℝ≥0∞ :=
  let A : Box := ⟨k + 1, L⟩
  ∫⁻ p : Configuration A × BathConfiguration A 0,
    wholePeriodPinnedEndpointPair A (wholePeriodFreeFieldKernel A t w) (finRotate (k + 1)) 0 y z p *
      f ((splitRootConfiguration A 0).symm (y, p.2) mark) ∂(volume.prod volume)

/-- Test the phase-zero position on one closed permutation branch of the
static-field cut law. -/
def wholePeriodClosedFieldBranch (b : Box) (v : Interaction) (t : ℝ) (w : Torus b.side → ℝ)
    (root : Fin b.particles) (σ : Equiv.Perm (Fin b.particles)) (f : Torus b.side → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ (X : Configuration b) (Y : Configuration b), wholePeriodInteractingFieldKernel b v t w (X, Y) *
    wholePeriodInteractingFieldKernel b v t w (X, relabelConfiguration b σ Y) * f (Y root)

private theorem lintegral_split_phase {X Y Q D : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Q] [MeasurableSpace D]
    (ξ : Measure X) (η : Measure Y) (μ : Measure Q) (ν : Measure D)
    [SFinite ξ] [SFinite μ] [SFinite ν] (R : Y ≃ᵐ Q × D)
    (hR : MeasurePreserving R η (μ.prod ν))
    {H : X × Y → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ x, ∫⁻ y, H (x, y) ∂η ∂ξ) = ∫⁻ q, ∫⁻ x, ∫⁻ p, H (x, R.symm (q, p)) ∂ν ∂ξ ∂μ := by
  let G (x : X) (q : Q) (p : D) := H (x, R.symm (q, p))
  have hG : Measurable (fun p : X × (Q × D) ↦ G p.1 p.2.1 p.2.2) :=
    hH.comp (measurable_fst.prodMk (R.symm.measurable.comp measurable_snd))
  have hSwap : Measurable (fun p : X × Q ↦ ∫⁻ d, G p.1 p.2 d ∂ν) :=
    (hG.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))).lintegral_prod_right'
  calc
    _ = ∫⁻ x, ∫⁻ q, ∫⁻ p, G x q p ∂ν ∂μ ∂ξ := by
      apply lintegral_congr
      intro x
      have hG' : Measurable (fun p : Q × D ↦ G x p.1 p.2) := hG.comp measurable_prodMk_left
      exact ((hR.symm R).lintegral_comp_emb R.symm.measurableEmbedding (fun y ↦ H (x, y))).symm.trans
        (lintegral_prod _ hG'.aemeasurable)
    _ = _ := lintegral_lintegral_swap hSwap.aemeasurable

private def wholePeriodPhaseEquiv (b : Box) {m k : ℕ}
    (e : Fin m ⊕ Fin (k + 1) ≃ Fin b.particles) (root : Fin m) :
    Configuration b ≃ᵐ (Torus b.side × Torus b.side) ×
      (BathConfiguration (b.withParticles m) root × BathConfiguration (b.withParticles (k + 1)) 0) :=
  (splitCycleConfiguration b e).trans
    (((splitRootConfiguration (b.withParticles m) root).prodCongr
      (splitRootConfiguration (b.withParticles (k + 1)) 0)).trans interleaveProducts)

private theorem measurePreserving_wholePeriodPhaseEquiv (b : Box) {m k : ℕ}
    (e : Fin m ⊕ Fin (k + 1) ≃ Fin b.particles) (root : Fin m) :
    MeasurePreserving (wholePeriodPhaseEquiv b e root) volume
      (((volume : Measure (Torus b.side)).prod volume).prod
        ((volume : Measure (BathConfiguration (b.withParticles m) root)).prod
          (volume : Measure (BathConfiguration (b.withParticles (k + 1)) 0)))) := by
  have h₀ := measurePreserving_splitCycleConfiguration b e
  have h₁ := (measurePreserving_splitRootConfiguration (b.withParticles m) root).prod
    (measurePreserving_splitRootConfiguration (b.withParticles (k + 1)) 0)
  exact ((measurePreserving_interleaveProducts
    (volume : Measure (Torus b.side)) (volume : Measure (BathConfiguration (b.withParticles m) root))
    (volume : Measure (Torus b.side)) (volume : Measure (BathConfiguration (b.withParticles (k + 1)) 0))).comp
      h₁).comp h₀

set_option maxHeartbeats 650000 in
/-- Integrating the conditional cut bound recovers the closed branch on the
left and the paired open bath and open arc on the right. -/
theorem wholePeriod_closedFieldBranch_le_openPairing (b : Box) (v : Interaction)
    {t : ℝ} (ht : 0 ≤ t) {m k : ℕ} (e : Fin m ⊕ Fin (k + 1) ≃ Fin b.particles)
    (τ : Equiv.Perm (Fin m)) (root : Fin m) (mark : Fin (k + 1))
    {w : Torus b.side → ℝ} (hw : Measurable w) {C : ℝ} (hC : ∀ x, |w x| ≤ C)
    {f : Torus b.side → ℝ≥0∞} (hf : Measurable f) :
    wholePeriodClosedFieldBranch b v t w (e (.inr mark)) (wholePeriodSplicePermutation e τ root) f ≤
      ∫⁻ q : Torus b.side × Torus b.side,
        wholePeriodOpenBathWeight (b.withParticles m) v t w root τ q.1 q.2 *
          wholePeriodArcWeight b.side k t w mark f q.2 q.1 ∂(volume.prod volume) := by
  let B := b.withParticles m
  let A := b.withParticles (k + 1)
  let Q := Torus b.side × Torus b.side
  let D := BathConfiguration B root × BathConfiguration A 0
  let μ : Measure Q := (volume : Measure (Torus b.side)).prod volume
  let ν : Measure D := (volume : Measure (BathConfiguration B root)).prod volume
  let R := wholePeriodPhaseEquiv b e root
  let σ := wholePeriodSplicePermutation e τ root
  let K := wholePeriodInteractingFieldKernel b v t w
  let H (X : Configuration b) (Y : Configuration b) :=
    K (X, Y) * K (X, relabelConfiguration b σ Y) * f (Y (e (.inr mark)))
  have hK : Measurable K := measurable_bridgeEndpointKernel b t
    ((measurable_interactionPathWeight b v t).mul (measurable_wholePeriodFieldWeight b t hw))
  have hH : Measurable (Function.uncurry H) :=
    (hK.mul (hK.comp (measurable_fst.prodMk ((relabelConfiguration b σ).measurable.comp measurable_snd)))).mul
      (hf.comp ((measurable_pi_apply _).comp measurable_snd))
  calc
    _ = ∫⁻ q : Q, ∫⁻ X : Configuration b, ∫⁻ p : D, H X (R.symm (q, p)) ∂ν ∂volume ∂μ :=
      lintegral_split_phase volume volume μ ν R (measurePreserving_wholePeriodPhaseEquiv b e root) hH
    _ ≤ _ := by
      apply lintegral_mono
      intro q
      let g (p : Configuration A × BathConfiguration A 0) :=
        f ((splitRootConfiguration A 0).symm (q.2, p.2) mark)
      have hg : Measurable g := hf.comp ((measurable_pi_apply mark).comp
        ((splitRootConfiguration A 0).symm.measurable.comp (measurable_const.prodMk measurable_snd)))
      have h := wholePeriod_lintegral_pinnedSplice_le_openBath_mul_arc b v ht e τ root hw hC q.2 q.1 hg
      refine le_trans (le_of_eq ?_) h
      apply lintegral_congr
      intro X
      apply lintegral_congr
      intro p
      have hRinv : R.symm (q, p) = (splitCycleConfiguration b e).symm
          ((splitRootConfiguration B root).symm (q.1, p.1),
            (splitRootConfiguration A 0).symm (q.2, p.2)) := rfl
      have hPos : R.symm (q, p) (e (.inr mark)) = (splitRootConfiguration A 0).symm (q.2, p.2) mark := by
        rw [← show (splitCycleConfiguration b e (R.symm (q, p))).2 mark =
          R.symm (q, p) (e (.inr mark)) by rw [splitCycleConfiguration_snd]; rfl,
          hRinv, MeasurableEquiv.apply_symm_apply]
      simp only [H, g]
      rw [hPos, hRinv]

/-- The upper bound on the long-cycle part of the static-field density
tested at a single phase-zero observation. The retained-sector factorial
normalizes its open bath weights. -/
theorem wholePeriod_longFieldBranches_le_openPairing (b : Box) (v : Interaction)
    {t : ℝ} (ht : 0 ≤ t) {m k : ℕ} (hN : m + (k + 1) = b.particles) (mark : Fin (k + 1))
    {w : Torus b.side → ℝ} (hw : Measurable w) {C : ℝ} (hC : ∀ x, |w x| ≤ C)
    {f : Torus b.side → ℝ≥0∞} (hf : Measurable f) :
    (b.particles.factorial : ℝ≥0∞)⁻¹ *
        (∑ p : {p : Fin b.particles × Equiv.Perm (Fin b.particles) // k + 1 < rootedCycleLength p.2 p.1},
          wholePeriodClosedFieldBranch b v t w p.val.1 p.val.2 f) ≤
      (m.factorial : ℝ≥0∞)⁻¹ *
        ∑ p : Fin m × Equiv.Perm (Fin m), ∫⁻ q : Torus b.side × Torus b.side,
          wholePeriodOpenBathWeight (b.withParticles m) v t w p.1 p.2 q.1 q.2 *
            wholePeriodArcWeight b.side k t w mark f q.2 q.1 ∂(volume.prod volume) := by
  refine wholePeriod_sum_longBranches_le hN mark _ _ (fun a p ↦ ?_)
  rw [wholePeriodSpliceEquivAt_apply]
  simpa only [wholePeriodLabels_inr] using wholePeriod_closedFieldBranch_le_openPairing b v ht
    (wholePeriodLabels hN a) p.2 p.1 mark hw hC hf

/-- Static field weights multiply at any cut of a positive-duration path. -/
theorem wholePeriodFieldWeight_splitTime (b : Box) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) {w : Torus b.side → ℝ} (hw : Measurable w)
    {C : ℝ} (hC : ∀ x, |w x| ≤ C) :
    let u := splitTime s t hs ht
    wholePeriodFieldWeight b (s + t) w = fun ω ↦
      wholePeriodFieldWeight b s w (configurationPrefix b.particles b.side u ω) *
        wholePeriodFieldWeight b t w (configurationSuffix b.particles b.side u ω) := by
  intro u
  funext ω
  let f (x : Time) := ∑ i : Fin b.particles, w (ω x i)
  have hf : Measurable f := Finset.measurable_fun_sum _ fun i _ ↦ hw.comp
    ((continuous_pi_iff.mp ω.continuous) i).measurable
  have hBound (x : Time) : ‖f x‖ ≤ b.particles * C := by
    calc
      _ ≤ ∑ i : Fin b.particles, ‖w (ω x i)‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin b.particles, C := Finset.sum_le_sum (fun i _ ↦ by
        simpa only [Real.norm_eq_abs] using hC (ω x i))
      _ = _ := by simp
  have hSplit := integral_time_split f hf hBound u
  have hsu : (s + t) * (u : ℝ) = s := by
    change (s + t) * (s / (s + t)) = s
    field_simp
  have htu : (s + t) * (1 - (u : ℝ)) = t := by
    rw [mul_sub, mul_one, hsu]
    ring
  simp only [wholePeriodFieldWeight, staticFieldHalfWeight, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add]
  apply congrArg (fun v : ℝ ↦ ENNReal.ofReal (Real.exp v))
  change -(s + t) * (∫ x : Time, f x) =
    -s * (∫ x : Time, f (prefixTime u x)) + -t * (∫ x : Time, f (suffixTime u x))
  rw [← hSplit]
  calc
    _ = -((s + t) * (u : ℝ)) * (∫ x : Time, f (prefixTime u x)) +
        -((s + t) * (1 - (u : ℝ))) * (∫ x : Time, f (suffixTime u x)) := by ring
    _ = _ := by rw [hsu, htu]

/-- The signed static-field kernel composes with respect to physical
volume. The bridge composition theorem gives the identity almost everywhere
in the two outer endpoints. -/
theorem wholePeriodFreeFieldKernel_add_ae (b : Box) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) {w : Torus b.side → ℝ} (hw : Measurable w)
    {C : ℝ} (hC : ∀ x, |w x| ≤ C) :
    wholePeriodFreeFieldKernel b (s + t) w =ᵐ[EndpointVolume b] fun p ↦
      ∫⁻ Y, wholePeriodFreeFieldKernel b s w (p.1, Y) * wholePeriodFreeFieldKernel b t w (Y, p.2) := by
  have h := bridgeEndpointKernel_splitTime_ae b hs ht
    (measurable_wholePeriodFieldWeight b s hw) (measurable_wholePeriodFieldWeight b t hw)
  unfold wholePeriodFreeFieldKernel
  rw [wholePeriodFieldWeight_splitTime b hs ht hw hC]
  exact h

/-- Reversing a field-weighted bridge preserves its unnormalized mass. -/
theorem wholePeriodFreeFieldKernel_symm (b : Box) (t : ℝ) {w : Torus b.side → ℝ}
    (hw : Measurable w) (p : LabelledEndpoints b) :
    wholePeriodFreeFieldKernel b t w p = wholePeriodFreeFieldKernel b t w p.swap := by
  have h : wholePeriodFieldWeight b t w ∘ reverseConfigurationPath b.particles b.side =
      wholePeriodFieldWeight b t w := by
    funext ω
    apply congrArg (fun A : ℝ ↦ ENNReal.ofReal (Real.exp (-t * A)))
    exact unitInterval.measurePreserving_symm.integral_comp unitInterval.symmMeasurableEquiv.measurableEmbedding
      (fun s ↦ ∑ i : Fin b.particles, w (ω s i))
  have hK := bridgeEndpointKernel_comp_reverse b t p (measurable_wholePeriodFieldWeight b t hw)
  rw [h] at hK
  exact hK

/-- The physical one-particle field-weighted free bridge kernel. -/
def wholePeriodOneParticleFieldKernel (L : SideLength) (t : ℝ) (w : Torus L → ℝ)
    (p : Torus L × Torus L) : ℝ≥0∞ :=
  wholePeriodFreeFieldKernel ⟨1, L⟩ t w (fun _ ↦ p.1, fun _ ↦ p.2)

/-- Identify the one-particle weight with the signed action along its
unnormalized bridge, in the form used by the Kato bound. -/
theorem wholePeriodOneParticleFieldKernel_eq_action (L : SideLength) (t : ℝ) (w : Torus L → ℝ)
    (p : Torus L × Torus L) :
    wholePeriodOneParticleFieldKernel L t w p = bridgeEndpointKernel ⟨1, L⟩ t
      (fun ω ↦ ENNReal.ofReal (Real.exp (-(t * ∫ u : Time, w (ω u 0))))) (fun _ ↦ p.1, fun _ ↦ p.2) := by
  unfold wholePeriodOneParticleFieldKernel wholePeriodFreeFieldKernel
  congr 1
  funext ω
  simp [wholePeriodFieldWeight, staticFieldHalfWeight, staticFieldHalfOccupation]

private theorem measurable_wholePeriodOneParticleFieldKernel (L : SideLength) (t : ℝ)
    {w : Torus L → ℝ} (hw : Measurable w) : Measurable (wholePeriodOneParticleFieldKernel L t w) :=
  (measurable_bridgeEndpointKernel ⟨1, L⟩ t (measurable_wholePeriodFieldWeight ⟨1, L⟩ t hw)).comp
    ((measurable_pi_iff.mpr (fun _ ↦ measurable_fst)).prodMk
      (measurable_pi_iff.mpr (fun _ ↦ measurable_snd)))

private theorem wholePeriod_freeFieldKernel_eq_split (b : Box) {m k : ℕ}
    (e : Fin m ⊕ Fin k ≃ Fin b.particles) (t : ℝ) {w : Torus b.side → ℝ}
    (hw : Measurable w) {C : ℝ} (hC : ∀ x, |w x| ≤ C) (p : LabelledEndpoints b) :
    wholePeriodFreeFieldKernel b t w p =
      wholePeriodFreeFieldKernel (b.withParticles m) t w (restrictEndpoints b (fun i ↦ e (.inl i)) p) *
        wholePeriodFreeFieldKernel (b.withParticles k) t w (restrictEndpoints b (fun i ↦ e (.inr i)) p) := by
  unfold wholePeriodFreeFieldKernel
  rw [show wholePeriodFieldWeight b t w = _ from funext (wholePeriodFieldWeight_split b e t hw hC)]
  exact bridgeEndpointKernel_split b e t p (measurable_wholePeriodFieldWeight (b.withParticles m) t hw)
    (measurable_wholePeriodFieldWeight (b.withParticles k) t hw)

/-- Dropping the pair interactions leaves independent unnormalized
one-particle bridges, each with the field kept along the whole leg. -/
theorem wholePeriod_freeFieldKernel_eq_prod (L : SideLength) (t : ℝ)
    {w : Torus L → ℝ} (hw : Measurable w) {C : ℝ} (hC : ∀ x, |w x| ≤ C)
    (n : ℕ) (p : LabelledEndpoints ⟨n, L⟩) :
    wholePeriodFreeFieldKernel ⟨n, L⟩ t w p =
      ∏ i : Fin n, wholePeriodOneParticleFieldKernel L t w (p.1 i, p.2 i) := by
  induction n with
  | zero =>
    have h : wholePeriodFieldWeight ⟨0, L⟩ t w = fun _ ↦ 1 := by
      funext ω
      simp [wholePeriodFieldWeight, staticFieldHalfWeight, staticFieldHalfOccupation]
    rw [wholePeriodFreeFieldKernel, h, bridgeEndpointKernel_const_one_eq_prod]
    simp
  | succ n ih =>
    let e : Fin n ⊕ Fin 1 ≃ Fin (n + 1) := finSumFinEquiv
    have hSingle (q : LabelledEndpoints ⟨1, L⟩) :
        wholePeriodFreeFieldKernel ⟨1, L⟩ t w q =
          wholePeriodOneParticleFieldKernel L t w (q.1 0, q.2 0) := by
      congr 1
      exact Prod.ext (funext fun i ↦ congrArg q.1 (Subsingleton.elim i 0))
        (funext fun i ↦ congrArg q.2 (Subsingleton.elim i 0))
    rw [wholePeriod_freeFieldKernel_eq_split ⟨n + 1, L⟩ e t hw hC]
    change wholePeriodFreeFieldKernel ⟨n, L⟩ t w (restrictEndpoints ⟨n + 1, L⟩ (fun i ↦ e (.inl i)) p) *
      wholePeriodFreeFieldKernel ⟨1, L⟩ t w (restrictEndpoints ⟨n + 1, L⟩ (fun i ↦ e (.inr i)) p) = _
    rw [ih, hSingle,
      ← Equiv.prod_comp e (fun i ↦ wholePeriodOneParticleFieldKernel L t w (p.1 i, p.2 i)),
      Fintype.prod_sum_type, Fin.prod_univ_one]
    rfl

/-- Endpoint composition specialized to the physical one-particle torus
volume, with its almost-everywhere endpoint convention. -/
theorem wholePeriodOneParticleFieldKernel_add_ae (L : SideLength) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) {w : Torus L → ℝ} (hw : Measurable w)
    {C : ℝ} (hC : ∀ x, |w x| ≤ C) :
    wholePeriodOneParticleFieldKernel L (s + t) w =ᵐ[
        (volume : Measure (Torus L)).prod volume] fun p ↦
      ∫⁻ z, wholePeriodOneParticleFieldKernel L s w (p.1, z) *
        wholePeriodOneParticleFieldKernel L t w (z, p.2) := by
  let B : Box := ⟨1, L⟩
  let E := MeasurableEquiv.funUnique (Fin 1) (Torus L)
  have hE := (volume_preserving_funUnique (Fin 1) (Torus L)).symm E
  have hEq := (hE.prod hE).quasiMeasurePreserving.ae (wholePeriodFreeFieldKernel_add_ae B hs ht hw hC)
  filter_upwards [hEq] with p hp
  let H (Y : Configuration B) := wholePeriodFreeFieldKernel B s w (E.symm p.1, Y) *
    wholePeriodFreeFieldKernel B t w (Y, E.symm p.2)
  change wholePeriodOneParticleFieldKernel L (s + t) w p = ∫⁻ Y, H Y at hp
  exact hp.trans (hE.lintegral_comp_emb E.symm.measurableEmbedding H).symm

private def wholePeriodArcTailEquiv (L : SideLength) (k : ℕ) :
    BathConfiguration ⟨k + 1, L⟩ 0 ≃ᵐ (Fin k → Torus L) :=
  let e : Fin k ≃ {i : Fin (k + 1) // i ≠ 0} :=
    Equiv.ofBijective (fun i ↦ ⟨i.succ, i.succ_ne_zero⟩)
      ⟨fun _ _ h ↦ Fin.succ_inj.mp (congrArg Subtype.val h), fun j ↦ by
        obtain ⟨i, hi⟩ := Fin.eq_succ_of_ne_zero j.property
        exact ⟨i, Subtype.ext hi.symm⟩⟩
  MeasurableEquiv.piCongrLeft (fun _ ↦ Torus L) e.symm

private theorem measurePreserving_wholePeriodArcTailEquiv (L : SideLength) (k : ℕ) :
    MeasurePreserving (wholePeriodArcTailEquiv L k) volume volume := by
  unfold wholePeriodArcTailEquiv
  exact measurePreserving_piCongrLeft (fun _ : Fin k ↦ (volume : Measure (Torus L))) _

private theorem wholePeriodArcTailEquiv_merge (L : SideLength) (k : ℕ) (y : Torus L)
    (Y : BathConfiguration ⟨k + 1, L⟩ 0) :
    (splitRootConfiguration ⟨k + 1, L⟩ 0).symm (y, Y) =
      Fin.cons (α := fun _ : Fin (k + 1) ↦ Torus L) y (wholePeriodArcTailEquiv L k Y) := by
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · exact mergeRootConfiguration_root ⟨k + 1, L⟩ 0 y Y
  · rw [Fin.cons_succ, mergeRootConfiguration_bath ⟨k + 1, L⟩ 0 y Y ⟨j.succ, j.succ_ne_zero⟩]
    simp [wholePeriodArcTailEquiv, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
    congr 1

private theorem lintegral_wholePeriodArc_midpoints {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] {K : X × X → ℝ≥0∞} (hK : Measurable K)
    (k : ℕ) (y z : X) (F : (Fin k → X) → ℝ≥0∞) :
    (∫⁻ Y : Fin k → X, ∫⁻ M : Fin (k + 1) → X,
      (∏ i : Fin (k + 1), K (M i, Fin.cons (α := fun _ ↦ X) y Y i) *
        K (M i, Fin.cons (α := fun _ ↦ X) z Y (finRotate (k + 1) i))) * F Y
        ∂Measure.pi (fun _ ↦ μ) ∂Measure.pi (fun _ ↦ μ)) =
      ∫⁻ Y : Fin k → X, openChainWeight (joinedKernel μ K) y
        (Fin.snoc (α := fun _ ↦ X) Y z) * F Y ∂Measure.pi (fun _ ↦ μ) := by
  refine lintegral_congr (fun Y ↦ ?_)
  let J (M : Fin (k + 1) → X) := ∏ i : Fin (k + 1), K (M i, Fin.cons (α := fun _ ↦ X) y Y i) *
    K (M i, Fin.cons (α := fun _ ↦ X) z Y (finRotate (k + 1) i))
  have hJ : Measurable J := Finset.measurable_fun_prod _ (fun i _ ↦
    (hK.comp ((measurable_pi_apply i).prodMk measurable_const)).mul
      (hK.comp ((measurable_pi_apply i).prodMk measurable_const)))
  change (∫⁻ M, J M * F Y ∂Measure.pi (fun _ ↦ μ)) = _
  rw [lintegral_mul_const _ hJ]
  exact congrArg (fun u ↦ u * F Y) (lintegral_openCycle_midpoints μ hK k y Y z)

set_option maxHeartbeats 650000 in
/-- The removed arc becomes a scalar chain after integrating independent
midpoint bridges. The test still observes its prescribed phase-zero vertex. -/
theorem wholePeriodArcWeight_eq_scalarChain (L : SideLength) (k : ℕ) (t : ℝ)
    {w : Torus L → ℝ} (hw : Measurable w) {C : ℝ} (hC : ∀ x, |w x| ≤ C)
    (mark : Fin (k + 1)) {f : Torus L → ℝ≥0∞} (hf : Measurable f) (y z : Torus L) :
    let K := wholePeriodOneParticleFieldKernel L t w
    wholePeriodArcWeight L k t w mark f y z = ∫⁻ Y : Fin k → Torus L,
      openChainWeight (joinedKernel volume K) y (Fin.snoc (α := fun _ ↦ Torus L) Y z) *
        f (Fin.cons (α := fun _ ↦ Torus L) y Y mark) := by
  intro K
  let A : Box := ⟨k + 1, L⟩
  let E := wholePeriodArcTailEquiv L k
  let J (M : Configuration A) (Y : Fin k → Torus L) :=
    ∏ i : Fin (k + 1), K (M i, Fin.cons (α := fun _ ↦ Torus L) y Y i) *
      K (M i, Fin.cons (α := fun _ ↦ Torus L) z Y (finRotate (k + 1) i))
  let F (Y : Fin k → Torus L) := f (Fin.cons (α := fun _ ↦ Torus L) y Y mark)
  have hK : Measurable K := measurable_wholePeriodOneParticleFieldKernel L t hw
  have hF : Measurable F := by
    unfold F
    cases mark using Fin.cases with
    | zero => simpa only [Fin.cons_zero] using
        (measurable_const : Measurable (fun _ : Fin k → Torus L ↦ f y))
    | succ i => simpa only [Fin.cons_succ, Function.comp_def] using hf.comp (measurable_pi_apply i)
  have hVertex (x : Torus L) (i : Fin (k + 1)) :
      Measurable (fun p : Configuration A × (Fin k → Torus L) ↦
        Fin.cons (α := fun _ ↦ Torus L) x p.2 i) := by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simpa only [Fin.cons_zero] using
        (measurable_const : Measurable (fun _ : Configuration A × (Fin k → Torus L) ↦ x))
    · simpa only [Fin.cons_succ, Function.comp_def] using
        ((measurable_pi_apply j).comp (measurable_snd :
          Measurable (Prod.snd : Configuration A × (Fin k → Torus L) → (Fin k → Torus L))))
  have hJ : Measurable (fun p : Configuration A × (Fin k → Torus L) ↦ J p.1 p.2) := by
    unfold J
    apply Finset.measurable_fun_prod
    intro i _
    have hMid : Measurable (fun p : Configuration A × (Fin k → Torus L) ↦ p.1 i) :=
      (measurable_pi_apply i).comp measurable_fst
    exact (hK.comp (hMid.prodMk (hVertex y i))).mul
      (hK.comp (hMid.prodMk (hVertex z (finRotate (k + 1) i))))
  have hP (p : Configuration A × BathConfiguration A 0) :
      wholePeriodPinnedEndpointPair A (wholePeriodFreeFieldKernel A t w) (finRotate (k + 1)) 0 y z p =
        J p.1 (E p.2) := by
    unfold wholePeriodPinnedEndpointPair J
    simp only [wholePeriodArcTailEquiv_merge, A, E, wholePeriod_freeFieldKernel_eq_prod L t hw hC,
      ← Finset.prod_mul_distrib, relabelConfiguration_apply]
    rfl
  change (∫⁻ p : Configuration A × BathConfiguration A 0,
    wholePeriodPinnedEndpointPair A (wholePeriodFreeFieldKernel A t w) (finRotate (k + 1)) 0 y z p *
      f ((splitRootConfiguration A 0).symm (y, p.2) mark) ∂(volume.prod volume)) = _
  simp only [hP]
  let G (p : Configuration A × BathConfiguration A 0) := J p.1 (E p.2) * F (E p.2)
  have hG : Measurable G := by
    have hE : Measurable (fun p : Configuration A × BathConfiguration A 0 ↦ E p.2) :=
      E.measurable.comp measurable_snd
    have hMap : Measurable (fun p : Configuration A × BathConfiguration A 0 ↦ (p.1, E p.2)) :=
      measurable_fst.prodMk hE
    exact (hJ.comp hMap).mul (hF.comp hE)
  calc
    _ = ∫⁻ p : Configuration A × BathConfiguration A 0, G p ∂(volume.prod volume) := by
      apply lintegral_congr
      intro p
      exact congrArg (fun x ↦ J p.1 (E p.2) * f x)
        (congrFun (wholePeriodArcTailEquiv_merge L k y p.2) mark)
    _ = ∫⁻ Y : BathConfiguration A 0, ∫⁻ M : Configuration A, G (M, Y) :=
      lintegral_prod_symm G hG.aemeasurable
    _ = ∫⁻ Y : Fin k → Torus L, ∫⁻ M : Configuration A, J M Y * F Y :=
      (measurePreserving_wholePeriodArcTailEquiv L k).lintegral_comp_emb E.measurableEmbedding
        (fun Y : Fin k → Torus L ↦ ∫⁻ M : Configuration A, J M Y * F Y)
    _ = _ := lintegral_wholePeriodArc_midpoints (volume : Measure (Torus L)) hK k y z F

private def wholePeriodConvolve {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (K H : X × X → ℝ≥0∞) (p : X × X) : ℝ≥0∞ := ∫⁻ a, K (p.1, a) * H (a, p.2) ∂μ

private theorem measurable_wholePeriodConvolve {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    {K H : X × X → ℝ≥0∞} (hK : Measurable K) (hH : Measurable H) :
    Measurable (wholePeriodConvolve μ K H) :=
  ((hK.comp (measurable_fst.fst.prodMk measurable_snd)).mul
    (hH.comp (measurable_snd.prodMk measurable_fst.snd))).lintegral_prod_right'

private def wholePeriodChainKernel {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (K : X × X → ℝ≥0∞) : ℕ → X × X → ℝ≥0∞
  | 0 => K
  | n + 1 => wholePeriodConvolve μ K (wholePeriodChainKernel μ K n)

private theorem measurable_wholePeriodChainKernel {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] {K : X × X → ℝ≥0∞} (hK : Measurable K) (n : ℕ) :
    Measurable (wholePeriodChainKernel μ K n) := by
  induction n with
  | zero => exact hK
  | succ n ih => exact measurable_wholePeriodConvolve μ hK ih

private theorem lintegral_openChainWeight_snoc_peel {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] {K : X × X → ℝ≥0∞} (hK : Measurable K) (n : ℕ) (y z : X)
    {f : (Fin (n + 1) → X) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ Y : Fin (n + 1) → X, openChainWeight K y (Fin.snoc (α := fun _ ↦ X) Y z) * f Y
        ∂Measure.pi (fun _ ↦ μ)) =
      ∫⁻ a, K (y, a) * ∫⁻ Y : Fin n → X, openChainWeight K a (Fin.snoc (α := fun _ ↦ X) Y z) *
        f (Fin.cons (α := fun _ ↦ X) a Y) ∂Measure.pi (fun _ ↦ μ) ∂μ := by
  let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ X) 0
  have hE := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) 0).symm E
  let ν := Measure.pi (fun _ : Fin n ↦ μ)
  let H (p : X × (Fin n → X)) := openChainWeight K p.1 (Fin.snoc (α := fun _ ↦ X) p.2 z) * f (E.symm p)
  have hH : Measurable H := ((measurable_openChainWeight hK (n + 1)).comp
    (measurable_fst.prodMk ((measurable_snoc_const n z).comp measurable_snd))).mul (hf.comp E.symm.measurable)
  have hCons (p : X × (Fin n → X)) : E.symm p = Fin.cons (α := fun _ ↦ X) p.1 p.2 := by
    simp only [E, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Equiv.coe_fn_mk, Fin.insertNth_zero, cast_eq]
  have hTail (p : X × (Fin n → X)) :
      (fun j : Fin (n + 1) ↦ Fin.snoc (α := fun _ : Fin (n + 2) ↦ X) (E.symm p) z j.succ) =
        Fin.snoc (α := fun _ ↦ X) p.2 z := by
    funext j
    rw [hCons]
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_last]
    · rw [← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.cons_succ, Fin.snoc_castSucc]
  calc
    _ = ∫⁻ p : X × (Fin n → X), openChainWeight K y (Fin.snoc (α := fun _ ↦ X) (E.symm p) z) *
          f (E.symm p) ∂μ.prod ν :=
      (hE.lintegral_comp_emb E.symm.measurableEmbedding
        (fun Y ↦ openChainWeight K y (Fin.snoc (α := fun _ ↦ X) Y z) * f Y)).symm
    _ = ∫⁻ p : X × (Fin n → X), K (y, p.1) * H p ∂μ.prod ν := by
      apply lintegral_congr
      intro p
      rw [openChainWeight_succ, hTail, ← mul_assoc]
      rw [Fin.snoc_apply_zero, hCons, Fin.cons_zero]
    _ = ∫⁻ a, ∫⁻ Y, K (y, a) * H (a, Y) ∂ν ∂μ := lintegral_prod _
      (((hK.comp (measurable_const.prodMk measurable_fst)).mul hH).aemeasurable)
    _ = _ := by
      apply lintegral_congr
      intro a
      have hA : Measurable (fun Y ↦ H (a, Y)) := hH.comp measurable_prodMk_left
      rw [lintegral_const_mul _ hA]
      simp only [H, hCons, ν]

private theorem lintegral_openChainWeight_eq_chainKernel {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] {K : X × X → ℝ≥0∞} (hK : Measurable K) (n : ℕ) (y z : X) :
    (∫⁻ Y : Fin n → X, openChainWeight K y (Fin.snoc (α := fun _ ↦ X) Y z) ∂Measure.pi (fun _ ↦ μ)) =
      wholePeriodChainKernel μ K n (y, z) := by
  induction n generalizing y with
  | zero => simp [wholePeriodChainKernel, openChainWeight, Fin.snoc_zero, Measure.pi_empty_univ]
  | succ n ih =>
    have h := lintegral_openChainWeight_snoc_peel μ hK n y z
      (f := fun _ ↦ 1) measurable_const
    simp only [mul_one, ih] at h
    exact h

private theorem lintegral_openChainWeight_test_eq_pairing {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] {K : X × X → ℝ≥0∞} (hK : Measurable K)
    {f : X → ℝ≥0∞} (hf : Measurable f) (n : ℕ) (mark : Fin (n + 1)) (y z : X) :
    (∫⁻ Y : Fin (n + 1) → X, openChainWeight K y (Fin.snoc (α := fun _ ↦ X) Y z) * f (Y mark)
        ∂Measure.pi (fun _ ↦ μ)) =
      ∫⁻ x, wholePeriodChainKernel μ K mark.val (y, x) *
        (wholePeriodChainKernel μ K (n - mark.val) (x, z) * f x) ∂μ := by
  have hFirst (n : ℕ) (y : X) :
      (∫⁻ Y : Fin (n + 1) → X, openChainWeight K y (Fin.snoc (α := fun _ ↦ X) Y z) * f (Y 0)
        ∂Measure.pi (fun _ ↦ μ)) =
        ∫⁻ x, K (y, x) * (wholePeriodChainKernel μ K n (x, z) * f x) ∂μ := by
    have hTest : Measurable (fun Y : Fin (n + 1) → X ↦ f (Y 0)) := hf.comp (measurable_pi_apply 0)
    rw [lintegral_openChainWeight_snoc_peel μ hK n y z hTest]
    simp only [Fin.cons_zero]
    apply lintegral_congr
    intro x
    have h : Measurable (fun Y : Fin n → X ↦ openChainWeight K x (Fin.snoc (α := fun _ ↦ X) Y z)) :=
      (measurable_openChainWeight hK (n + 1)).comp
      (measurable_const.prodMk (measurable_snoc_const n z))
    rw [lintegral_mul_const _ h, lintegral_openChainWeight_eq_chainKernel μ hK]
  induction n generalizing y with
  | zero =>
    have hMark : mark = 0 := Fin.ext (by have := mark.isLt; simp only [Fin.val_zero]; omega)
    subst mark
    exact hFirst 0 y
  | succ n ih =>
    refine Fin.cases (hFirst (n + 1) y) (fun j ↦ ?_) mark
    have hTest : Measurable (fun Y : Fin (n + 2) → X ↦ f (Y j.succ)) := hf.comp (measurable_pi_apply j.succ)
    rw [lintegral_openChainWeight_snoc_peel μ hK (n + 1) y z hTest]
    simp only [Fin.cons_succ, ih j, Fin.val_succ, Nat.add_sub_add_right]
    let K₁ := wholePeriodChainKernel μ K j.val
    let K₂ := wholePeriodChainKernel μ K (n - j.val)
    let R (x : X) := K₂ (x, z) * f x
    have h₁ := measurable_wholePeriodChainKernel μ hK j.val
    have h₂ := measurable_wholePeriodChainKernel μ hK (n - j.val)
    have hR : Measurable R := (h₂.comp (measurable_id.prodMk measurable_const)).mul hf
    calc
      _ = ∫⁻ a, ∫⁻ x, K (y, a) * (K₁ (a, x) * R x) ∂μ ∂μ := by
        apply lintegral_congr
        intro a
        exact (lintegral_const_mul _ ((h₁.comp (measurable_const.prodMk measurable_id)).mul hR)).symm
      _ = ∫⁻ x, ∫⁻ a, (K (y, a) * K₁ (a, x)) * R x ∂μ ∂μ := by
        have h : Measurable (fun p : X × X ↦ K (y, p.1) * (K₁ p * R p.2)) :=
          (hK.comp (measurable_const.prodMk measurable_fst)).mul (h₁.mul (hR.comp measurable_snd))
        rw [lintegral_lintegral_swap h.aemeasurable]
        simp_rw [mul_assoc]
      _ = _ := by
        apply lintegral_congr
        intro x
        have hP : Measurable (fun a ↦ K (y, a) * K₁ (a, x)) :=
          (hK.comp (measurable_const.prodMk measurable_id)).mul
            (h₁.comp (measurable_id.prodMk measurable_const))
        rw [lintegral_mul_const _ hP]
        rfl

private theorem wholePeriodConvolve_test_congr_ae {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] {K K' H H' : X × X → ℝ≥0∞}
    (hK : K =ᵐ[μ.prod μ] K') (hH : H =ᵐ[μ.prod μ] H') (f : X → ℝ≥0∞) :
    (fun p : X × X ↦ ∫⁻ a, K (p.1, a) * (H (a, p.2) * f a) ∂μ) =ᵐ[μ.prod μ]
      fun p ↦ ∫⁻ a, K' (p.1, a) * (H' (a, p.2) * f a) ∂μ := by
  have h₁ := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae (Measure.ae_ae_of_ae_prod hK)
  have h₂ := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae (Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae hH))
  filter_upwards [h₁, h₂] with p hp hp'
  apply lintegral_congr_ae
  filter_upwards [hp, hp'] with x hx hx'
  change H (x, p.2) = H' (x, p.2) at hx'
  rw [hx, hx']

private theorem wholePeriodChainKernel_field_eq_ae (L : SideLength) {t : ℝ} (ht : 0 < t)
    {w : Torus L → ℝ} (hw : Measurable w) {C : ℝ} (hC : ∀ x, |w x| ≤ C) (n : ℕ) :
    let μ := (volume : Measure (Torus L))
    let K := wholePeriodOneParticleFieldKernel L t w
    wholePeriodChainKernel μ (joinedKernel μ K) n =ᵐ[μ.prod μ]
      wholePeriodOneParticleFieldKernel L ((n + 1 : ℕ) * (2 * t)) w := by
  intro μ K
  have hBase : joinedKernel μ K =ᵐ[μ.prod μ] wholePeriodOneParticleFieldKernel L (2 * t) w := by
    have h := (wholePeriodOneParticleFieldKernel_add_ae L ht ht hw hC).symm
    rw [← two_mul] at h
    filter_upwards [h] with p hp
    refine Eq.trans (lintegral_congr fun u ↦ ?_) hp
    have hSymm : K (u, p.1) = K (p.1, u) := wholePeriodFreeFieldKernel_symm ⟨1, L⟩ t hw
      (fun _ ↦ u, fun _ ↦ p.1)
    rw [hSymm]
  induction n with
  | zero => simpa only [wholePeriodChainKernel, Nat.zero_add, Nat.cast_one, one_mul] using hBase
  | succ n ih =>
    have hComp := wholePeriodConvolve_test_congr_ae μ hBase ih (fun _ ↦ 1)
    simp only [mul_one] at hComp
    have hPos : 0 < 2 * t := by positivity
    have hNext : 0 < ((n + 1 : ℕ) : ℝ) * (2 * t) := mul_pos (by positivity) hPos
    have hAdd := (wholePeriodOneParticleFieldKernel_add_ae L hPos hNext hw hC).symm
    have hTime : 2 * t + ((n + 1 : ℕ) : ℝ) * (2 * t) = ((n + 1 + 1 : ℕ) : ℝ) * (2 * t) := by
      push_cast
      ring
    rw [hTime] at hAdd
    exact hComp.trans hAdd

/-- Integrating the internal vertices of the removed arc leaves the two
physical field-weighted bridge kernels meeting at the observation vertex.
The two durations are the numbers of complete periods on either side. -/
theorem wholePeriodArcWeight_eq_twoBridges_ae (L : SideLength) (k : ℕ) {t : ℝ}
    (ht : 0 < t) {w : Torus L → ℝ} (hw : Measurable w) {C : ℝ} (hC : ∀ x, |w x| ≤ C)
    (mark : Fin (k + 1)) (hMark : mark ≠ 0) {f : Torus L → ℝ≥0∞} (hf : Measurable f) :
    let μ := (volume : Measure (Torus L))
    let ℓ := (mark.val : ℝ) * (2 * t)
    let r := ((k + 1 - mark.val : ℕ) : ℝ) * (2 * t)
    (fun q : Torus L × Torus L ↦ wholePeriodArcWeight L k t w mark f q.1 q.2) =ᵐ[μ.prod μ]
      fun q ↦ ∫⁻ x, wholePeriodOneParticleFieldKernel L ℓ w (q.1, x) *
        (wholePeriodOneParticleFieldKernel L r w (x, q.2) * f x) := by
  intro μ ℓ r
  obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero hMark
  cases k with
  | zero => exact j.elim0
  | succ n =>
    let W := joinedKernel μ (wholePeriodOneParticleFieldKernel L t w)
    have hW : Measurable W := measurable_joinedKernel μ (measurable_wholePeriodOneParticleFieldKernel L t hw)
    have hLeft := wholePeriodChainKernel_field_eq_ae L ht hw hC j.val
    have hRight := wholePeriodChainKernel_field_eq_ae L ht hw hC (n - j.val)
    have hComp := wholePeriodConvolve_test_congr_ae μ hLeft hRight f
    filter_upwards [hComp] with q hq
    rw [wholePeriodArcWeight_eq_scalarChain L (n + 1) t hw hC j.succ hf q.1 q.2]
    simp only [Fin.cons_succ]
    refine (lintegral_openChainWeight_test_eq_pairing μ hW hf n j q.1 q.2).trans ?_
    have hr : n + 1 + 1 - j.succ.val = n - j.val + 1 := by
      have := j.isLt
      simp only [Fin.val_succ]
      omega
    have hr' : r = ((n - j.val + 1 : ℕ) : ℝ) * (2 * t) := by
      change ((n + 1 + 1 - j.succ.val : ℕ) : ℝ) * (2 * t) = _
      rw [hr]
    simpa only [ℓ, Fin.val_succ, hr'] using hq

set_option maxHeartbeats 650000 in
/-- Whole-period removal in the form used for Gaussian smoothing. It
pairs the two field-weighted bridges with the open interacting bath and
retains the bath factorial in the open-sector sum. -/
theorem wholePeriod_longFieldBranches_le_twoBridges (b : Box) (v : Interaction)
    {t : ℝ} (ht : 0 < t) {m k : ℕ} (hN : m + (k + 1) = b.particles)
    (mark : Fin (k + 1)) (hMark : mark ≠ 0)
    {w : Torus b.side → ℝ} (hw : Measurable w) {C : ℝ} (hC : ∀ x, |w x| ≤ C)
    {f : Torus b.side → ℝ≥0∞} (hf : Measurable f) :
    let ℓ := (mark.val : ℝ) * (2 * t)
    let r := ((k + 1 - mark.val : ℕ) : ℝ) * (2 * t)
    (b.particles.factorial : ℝ≥0∞)⁻¹ *
        (∑ p : {p : Fin b.particles × Equiv.Perm (Fin b.particles) // k + 1 < rootedCycleLength p.2 p.1},
          wholePeriodClosedFieldBranch b v t w p.val.1 p.val.2 f) ≤
      (m.factorial : ℝ≥0∞)⁻¹ *
        ∑ p : Fin m × Equiv.Perm (Fin m), ∫⁻ q : Torus b.side × Torus b.side,
          wholePeriodOpenBathWeight (b.withParticles m) v t w p.1 p.2 q.1 q.2 *
            (∫⁻ x, wholePeriodOneParticleFieldKernel b.side ℓ w (q.2, x) *
              (wholePeriodOneParticleFieldKernel b.side r w (x, q.1) * f x)) ∂(volume.prod volume) := by
  intro ℓ r
  refine (wholePeriod_longFieldBranches_le_openPairing b v ht.le hN mark hw hC hf).trans_eq ?_
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  apply lintegral_congr_ae
  let μ := (volume : Measure (Torus b.side))
  have h := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae
    (wholePeriodArcWeight_eq_twoBridges_ae b.side k ht hw hC mark hMark hf)
  filter_upwards [h] with q hq
  exact congrArg (fun z ↦ wholePeriodOpenBathWeight (b.withParticles m) v t w p.1 p.2 q.1 q.2 * z) hq

end
end BoseEinstein
