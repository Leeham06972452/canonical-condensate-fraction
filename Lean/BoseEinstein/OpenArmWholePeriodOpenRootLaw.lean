import BoseEinstein.OpenArmWholePeriodStitchedLaw
import BoseEinstein.OpenArmSubperiodDiagonalLaw

/-! The fixed-root open kernel in chronological whole-period coordinates. -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

open private elementaryKernel elementaryKernel_isFinite from BoseEinstein.OpenArmWholePeriodStitchedLaw
open private assembleWholePeriodPaths measurable_assembleWholePeriodPaths map_assembleWholePeriodPaths
  map_wholePeriodElementaryPinnedMeasure_reverse wholePeriodChronologicalInteraction_comp
  from BoseEinstein.OpenArmWholePeriodElementaryLaw

noncomputable section

/-- The common midpoint positions and every phase-zero position except
the two separately prescribed ends of the distinguished name. -/
abbrev WholePeriodOpenRootData (b : Box) (root : Fin b.particles) :=
  Configuration b × BathConfiguration b root

/-- The two cut permutations may use different positions for the same
root name. Each branch uses the original bath names for all other pins. -/
def wholePeriodOpenRootSlotEndpoints (b : Box) (root : Fin b.particles)
    (τ σ : Equiv.Perm (Fin b.particles)) (x y : Torus b.side)
    (z : WholePeriodOpenRootData b root) (q : Bool × Fin b.particles) : LabelledEndpoints ⟨1, b.side⟩ :=
  if q.1 then (openArmSingletonEndpoints b (subperiodOpenRootPins b root τ x z) q.2).swap
  else openArmSingletonEndpoints b (subperiodOpenRootPins b root σ y z) q.2

theorem measurable_wholePeriodOpenRootSlotEndpoints (b : Box) (root : Fin b.particles)
    (τ σ : Equiv.Perm (Fin b.particles)) (x y : Torus b.side) (q : Bool × Fin b.particles) :
    Measurable (fun z ↦ wholePeriodOpenRootSlotEndpoints b root τ σ x y z q) := by
  have h (π : Equiv.Perm (Fin b.particles)) (u : Torus b.side) :
      Measurable (fun z ↦ openArmSingletonEndpoints b (subperiodOpenRootPins b root π u z) q.2) :=
    ((measurable_pi_iff.mpr fun _ ↦ (measurable_pi_apply q.2).comp measurable_fst).prodMk
      (measurable_pi_iff.mpr fun _ ↦ (measurable_pi_apply q.2).comp measurable_snd)).comp
        (measurable_subperiodOpenRootPins b root π u)
  unfold wholePeriodOpenRootSlotEndpoints
  split
  · exact measurable_swap.comp (h τ x)
  · exact h σ y

/-- The entire chronological free reference, including heat factors at
both fixed root ends. -/
def wholePeriodOpenRootSlotKernel (b : Box) (d : {t : ℝ // 0 < t}) (root : Fin b.particles)
    (τ σ : Equiv.Perm (Fin b.particles)) (x y : Torus b.side) :
    Kernel (WholePeriodOpenRootData b root) (WholePeriodPathArray b) :=
  let _ := elementaryKernel_isFinite ⟨1, b.side⟩ d
  openArmFiniteProductKernel (fun q ↦ (elementaryKernel ⟨1, b.side⟩ d).comap
    (fun z ↦ wholePeriodOpenRootSlotEndpoints b root τ σ x y z q)
    (measurable_wholePeriodOpenRootSlotEndpoints b root τ σ x y q))

instance wholePeriodOpenRootSlotKernel_isFinite (b : Box) (d : {t : ℝ // 0 < t})
    (root : Fin b.particles) (τ σ : Equiv.Perm (Fin b.particles)) (x y : Torus b.side) :
    IsFiniteKernel (wholePeriodOpenRootSlotKernel b d root τ σ x y) := by
  unfold wholePeriodOpenRootSlotKernel
  let _ := elementaryKernel_isFinite ⟨1, b.side⟩ d
  infer_instance

theorem wholePeriodOpenRootSlotKernel_apply (b : Box) (d : {t : ℝ // 0 < t})
    (root : Fin b.particles) (τ σ : Equiv.Perm (Fin b.particles)) (x y : Torus b.side)
    (z : WholePeriodOpenRootData b root) :
    wholePeriodOpenRootSlotKernel b d root τ σ x y z = Measure.pi (fun q ↦
      wholePeriodElementaryPinnedMeasure ⟨1, b.side⟩ d (wholePeriodOpenRootSlotEndpoints b root τ σ x y z q)) := rfl

/-- The unnormalized whole-period open-root law. It retains all original
chronological half-period paths and the common bath coordinates. -/
def wholePeriodOpenRootChronologicalLaw (b : Box) (v : Interaction) (d : {t : ℝ // 0 < t})
    (root : Fin b.particles) (τ σ : Equiv.Perm (Fin b.particles)) (x y : Torus b.side) :
    Measure (WholePeriodOpenRootData b root × WholePeriodPathArray b) :=
  (((volume : Measure (Configuration b)).prod (volume : Measure (BathConfiguration b root))) ⊗ₘ
    wholePeriodOpenRootSlotKernel b d root τ σ x y).withDensity
      (fun p ↦ wholePeriodChronologicalInteraction b v d.val p.2)

private theorem map_wholePeriodChronologicalPaths_of_independentPins (b : Box)
    (d : {t : ℝ // 0 < t}) (e₁ e₂ : LabelledEndpoints b) :
    ((openArmBranchChainArrayMeasure b d [] e₁).prod (openArmBranchChainArrayMeasure b d [] e₂)).map
      (wholePeriodChronologicalPaths b) = Measure.pi (fun q : Bool × Fin b.particles ↦
      wholePeriodElementaryPinnedMeasure ⟨1, b.side⟩ d (if q.1 then
        (openArmSingletonEndpoints b e₁ q.2).swap else openArmSingletonEndpoints b e₂ q.2)) := by
  let m (e : LabelledEndpoints b) (i : Fin b.particles) :=
    wholePeriodElementaryPinnedMeasure ⟨1, b.side⟩ d (openArmSingletonEndpoints b e i)
  let m' (i : Fin b.particles) := wholePeriodElementaryPinnedMeasure ⟨1, b.side⟩ d
    (openArmSingletonEndpoints b e₁ i).swap
  let R := reverseConfigurationPath 1 b.side
  let A (p : Fin b.particles → ConfigurationPath 1 b.side) (i : Fin b.particles) := R (p i)
  have hR : Measurable R := (reverseConfigurationPath_continuous 1 b.side).measurable
  have hA : Measurable A := measurable_pi_iff.mpr fun i ↦ hR.comp (measurable_pi_apply i)
  let _ (e : LabelledEndpoints b) (i : Fin b.particles) : IsFiniteMeasure (m e i) :=
    wholePeriodElementaryPinnedMeasure_isFinite ⟨1, b.side⟩ d _
  let _ (i : Fin b.particles) : IsFiniteMeasure (m' i) :=
    wholePeriodElementaryPinnedMeasure_isFinite ⟨1, b.side⟩ d _
  have hM (i : Fin b.particles) : (m e₁ i).map R = m' i :=
    map_wholePeriodElementaryPinnedMeasure_reverse ⟨1, b.side⟩ d _
  let _ (i : Fin b.particles) : SigmaFinite ((m e₁ i).map R) := by rw [hM i]; infer_instance
  have hArray : (Measure.pi (m e₁)).map A = Measure.pi m' := by
    change (Measure.pi (m e₁)).map (fun p i ↦ R (p i)) = _
    rw [Measure.pi_map_pi (fun _ ↦ hR.aemeasurable)]
    exact congrArg Measure.pi (funext hM)
  simp only [openArmBranchChainArrayMeasure, openArmCutPinnedMeasure_nil]
  change ((Measure.pi (m e₁)).prod (Measure.pi (m e₂))).map
    (assembleWholePeriodPaths b ∘ Prod.map A id) = _
  rw [← Measure.map_map (measurable_assembleWholePeriodPaths b) (hA.prodMap measurable_id),
    ← Measure.map_prod_map _ _ hA measurable_id, Measure.map_id, hArray, map_assembleWholePeriodPaths]
  congr 1
  funext q
  rcases q with ⟨c, i⟩
  cases c <;> rfl

private theorem lintegral_openArmChainArrayWeight_nil (b : Box) (v : Interaction)
    (d : {t : ℝ // 0 < t}) (e : LabelledEndpoints b) :
    (∫⁻ p, openArmChainArrayWeight b v d [] p ∂openArmBranchChainArrayMeasure b d [] e) =
      ENNReal.ofReal (interactionKernel b v d.val e) := by
  have h := map_interactionPinnedBranchMeasure_chainArray b v d [] e
  change (bridgeEndpointKernel b d.val (fun _ ↦ 1) e • interactionPinnedBranchMeasure b v d.val e).map _ = _ at h
  rw [ofReal_interactionKernel b v d.property e, ← lintegral_loopBranchWeight b v d.val e]
  calc
    _ = ((openArmBranchChainArrayMeasure b d [] e).withDensity (openArmChainArrayWeight b v d [])) univ := by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    _ = (bridgeEndpointKernel b d.val (fun _ ↦ 1) e • interactionPinnedBranchMeasure b v d.val e) univ := by
      rw [← h, Measure.map_apply (measurable_openArmSingletonChainCut b d []) MeasurableSet.univ, preimage_univ]
    _ = _ := by
      rw [← map_loopBranchWeight_eq_pinnedBranchMeasure b v d.property e,
        Measure.map_apply (measurable_loopBranchPath_fixedEndpoints b d.val e) MeasurableSet.univ, preimage_univ,
        withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]

/-- Integrating all path records recovers the exact physical fixed-root
open density, with the root ends pinned independently. -/
theorem wholePeriodOpenRootChronologicalLaw_univ (b : Box) (v : Interaction) (d : {t : ℝ // 0 < t})
    (root : Fin b.particles) (τ σ : Equiv.Perm (Fin b.particles)) (x y : Torus b.side) :
    wholePeriodOpenRootChronologicalLaw b v d root τ σ x y univ =
      openRootDensityTwoCuts b v d.val root τ σ x y := by
  let K := wholePeriodOpenRootSlotKernel b d root τ σ x y
  let W := wholePeriodChronologicalInteraction b v d.val
  have hW : Measurable W := measurable_wholePeriodChronologicalInteraction b v d.val
  unfold wholePeriodOpenRootChronologicalLaw openRootDensityTwoCuts
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  change (∫⁻ p, (W ∘ Prod.snd) p ∂((volume : Measure (Configuration b)).prod
    (volume : Measure (BathConfiguration b root))) ⊗ₘ K) = _
  rw [Measure.lintegral_compProd (hW.comp measurable_snd)]
  simp only [Function.comp_apply]
  rw [lintegral_prod _ (hW.lintegral_kernel (κ := K)).aemeasurable]
  apply lintegral_congr
  intro M
  apply lintegral_congr
  intro U
  let e₁ := subperiodOpenRootPins b root τ x (M, U)
  let e₂ := subperiodOpenRootPins b root σ y (M, U)
  let μ : Measure ((Fin b.particles → ConfigurationPath 1 b.side) ×
      (Fin b.particles → ConfigurationPath 1 b.side)) :=
    (openArmBranchChainArrayMeasure b d [] e₁).prod (openArmBranchChainArrayMeasure b d [] e₂)
  have hK : K (M, U) = μ.map (wholePeriodChronologicalPaths b) := by
    change wholePeriodOpenRootSlotKernel b d root τ σ x y (M, U) = _
    rw [wholePeriodOpenRootSlotKernel_apply]
    exact (map_wholePeriodChronologicalPaths_of_independentPins b d e₁ e₂).symm
  change (∫⁻ p, W p ∂K (M, U)) = ENNReal.ofReal (interactionKernel b v d.val e₁ * interactionKernel b v d.val e₂)
  rw [hK]
  refine (lintegral_map hW (measurable_wholePeriodChronologicalPaths b)).trans ?_
  simp_rw [W, wholePeriodChronologicalInteraction_comp]
  let _ : IsFiniteMeasure (openArmBranchChainArrayMeasure b d [] e₂) := by
    unfold openArmBranchChainArrayMeasure
    refine ⟨?_⟩
    rw [Measure.pi_univ]
    exact ENNReal.prod_lt_top (fun _ _ ↦ measure_lt_top _ _)
  change (∫⁻ (p : OpenArmSingletonChainArray b [].length × OpenArmSingletonChainArray b [].length),
    openArmChainArrayWeight b v d [] p.1 * openArmChainArrayWeight b v d [] p.2
    ∂(openArmBranchChainArrayMeasure b d [] e₁).prod (openArmBranchChainArrayMeasure b d [] e₂)) = _
  rw [lintegral_prod_mul (measurable_openArmChainArrayWeight b v d []).aemeasurable
    (measurable_openArmChainArrayWeight b v d []).aemeasurable,
    lintegral_openArmChainArrayWeight_nil, lintegral_openArmChainArrayWeight_nil,
    ENNReal.ofReal_mul (interactionKernel_nonneg _ _ _ _)]

/-- The two prescribed pins occur at the outgoing and incoming ends of
the same physical cut name. -/
theorem wholePeriodOpenRootSlotEndpoints_root (b : Box) (root : Fin b.particles)
    (τ σ : Equiv.Perm (Fin b.particles)) (x y : Torus b.side)
    (z : WholePeriodOpenRootData b root) :
    (wholePeriodOpenRootSlotEndpoints b root τ σ x y z (true, τ.symm root)).1 0 = x ∧
      (wholePeriodOpenRootSlotEndpoints b root τ σ x y z (false, σ.symm root)).2 0 = y := by
  constructor <;> simp [wholePeriodOpenRootSlotEndpoints, openArmSingletonEndpoints, subperiodOpenRootPins,
    mergeRootConfiguration_root]

/-- Changing either root pin leaves all other original elementary
endpoint pairs unaffected. -/
theorem wholePeriodOpenRootSlotEndpoints_eq_of_not_root (b : Box) (root : Fin b.particles)
    (τ σ : Equiv.Perm (Fin b.particles)) (x y x' y' : Torus b.side)
    (z : WholePeriodOpenRootData b root) (q : Bool × Fin b.particles)
    (h : if q.1 then τ q.2 ≠ root else σ q.2 ≠ root) :
    wholePeriodOpenRootSlotEndpoints b root τ σ x y z q =
      wholePeriodOpenRootSlotEndpoints b root τ σ x' y' z q := by
  rcases q with ⟨c, i⟩
  cases c
  · have hi : σ i ≠ root := h
    unfold wholePeriodOpenRootSlotEndpoints
    change openArmSingletonEndpoints b (subperiodOpenRootPins b root σ y z) i =
      openArmSingletonEndpoints b (subperiodOpenRootPins b root σ y' z) i
    apply Prod.ext
    · rfl
    funext j
    simp only [openArmSingletonEndpoints, subperiodOpenRootPins, relabelConfiguration_apply]
    exact (mergeRootConfiguration_bath b root y z.2 ⟨σ i, hi⟩).trans
      (mergeRootConfiguration_bath b root y' z.2 ⟨σ i, hi⟩).symm
  · have hi : τ i ≠ root := h
    unfold wholePeriodOpenRootSlotEndpoints
    change (openArmSingletonEndpoints b (subperiodOpenRootPins b root τ x z) i).swap =
      (openArmSingletonEndpoints b (subperiodOpenRootPins b root τ x' z) i).swap
    apply Prod.ext
    · funext j
      simp only [openArmSingletonEndpoints, subperiodOpenRootPins, relabelConfiguration_apply, Prod.fst_swap]
      exact (mergeRootConfiguration_bath b root x z.2 ⟨τ i, hi⟩).trans
        (mergeRootConfiguration_bath b root x' z.2 ⟨τ i, hi⟩).symm
    · rfl

/-- The partition function, the two permutation factorials and the forced
mark factor reconstruct the physical kernel from the open path laws. -/
theorem canonicalOpenCycleKernel_eq_marked_wholePeriodRootLaws (b : Box) (v : Interaction) (T : Temperature)
    {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1) (x y : Torus b.side) :
    let d : {t : ℝ // 0 < t} := ⟨T.val⁻¹ / 2, div_pos (inv_pos.mpr T.property) (by norm_num)⟩
    let P := Equiv.Perm (Fin b.particles)
    let Z := ENNReal.ofReal (interactionPartitionFunction b v T)
    let Nf := (b.particles.factorial : ℝ≥0∞)
    canonicalOpenCycleKernel b v T x y =
      Z⁻¹ * Nf⁻¹ * Nf⁻¹ * ∑ root : Fin b.particles, ∑ τ : P, ∑ σ : P,
        ∑ marks : Fin b.particles → Bool, (ENNReal.ofReal α)⁻¹ *
          ENNReal.ofReal (if marks root then cuttingLabelProbability (fun _ ↦ α) marks else 0) *
          wholePeriodOpenRootChronologicalLaw b v d root τ σ x y univ := by
  intro d P Z Nf
  simp_rw [wholePeriodOpenRootChronologicalLaw_univ]
  exact canonicalOpenCycleKernel_eq_marked_twoCuts b v T hα hα₁ x y

theorem wholePeriodOpenRootSlotEndpoints_diag (b : Box) (root : Fin b.particles)
    (τ σ : Equiv.Perm (Fin b.particles)) (x : Torus b.side)
    (z : WholePeriodOpenRootData b root) (q : Bool × Fin b.particles) :
    wholePeriodOpenRootSlotEndpoints b root τ σ x x z q =
      wholePeriodSlotEndpoints b τ σ ((subperiodDiagonalEndpointEquiv b root).symm (x, z)) q := by
  rcases q with ⟨c, i⟩
  cases c
  · rw [wholePeriodSlotEndpoints_false]
    rfl
  · rw [wholePeriodSlotEndpoints_true]
    rfl

/-- The distinguished coordinate in the closed chronological law may be
integrated as the diagonal of the fixed open-root law. -/
theorem lintegral_fixedTwoCutLoopMeasure_wholePeriodDiagonal (b : Box) (v : Interaction)
    (d : {t : ℝ // 0 < t}) (root : Fin b.particles) (τ σ : Equiv.Perm (Fin b.particles))
    {f : Torus b.side × (WholePeriodOpenRootData b root × WholePeriodPathArray b) → ℝ≥0∞}
    (hf : Measurable f) :
    let e := subperiodDiagonalEndpointEquiv b root
    let P := fixedTwoCutChronologicalPaths b d τ σ
    (∫⁻ p, f ((e (P p).1).1, ((e (P p).1).2, (P p).2)) ∂fixedTwoCutLoopMeasure b v d.val τ σ) =
      ∫⁻ x, ∫⁻ p, f (x, p) ∂wholePeriodOpenRootChronologicalLaw b v d root τ σ x x := by
  intro e P
  let W := wholePeriodChronologicalInteraction b v d.val
  let ν := (volume : Measure (Configuration b)).prod (volume : Measure (BathConfiguration b root))
  let test (p : LabelledEndpoints b × WholePeriodPathArray b) := f ((e p.1).1, ((e p.1).2, p.2))
  have hTest : Measurable test := by
    let h := e.measurable.comp (measurable_fst : Measurable (Prod.fst : LabelledEndpoints b × WholePeriodPathArray b → _))
    exact hf.comp (h.fst.prodMk (h.snd.prodMk measurable_snd))
  have hW : Measurable W := measurable_wholePeriodChronologicalInteraction b v d.val
  have hPins (q : Bool × Fin b.particles) : Measurable (fun z : LabelledEndpoints b ↦ wholePeriodSlotEndpoints b τ σ z q) := by
    rcases q with ⟨c, i⟩
    have hm (π : Equiv.Perm (Fin b.particles)) : Measurable (fun z : LabelledEndpoints b ↦
        openArmSingletonEndpoints b (z.1, relabelConfiguration b π z.2) i) :=
      (measurable_pi_iff.mpr fun _ ↦ (measurable_pi_apply i).comp measurable_fst).prodMk
        (measurable_pi_iff.mpr fun _ ↦ (measurable_pi_apply i).comp
          ((relabelConfiguration b π).measurable.comp measurable_snd))
    cases c
    · simpa only [wholePeriodSlotEndpoints_false] using hm σ
    · rw [show (fun z ↦ wholePeriodSlotEndpoints b τ σ z (true, i)) =
        Prod.swap ∘ (fun z ↦ openArmSingletonEndpoints b (z.1, relabelConfiguration b τ z.2) i) from
          funext (fun z ↦ wholePeriodSlotEndpoints_true b τ σ z i)]
      exact measurable_swap.comp (hm τ)
  let _ := elementaryKernel_isFinite ⟨1, b.side⟩ d
  let K := openArmFiniteProductKernel (fun q ↦ (elementaryKernel ⟨1, b.side⟩ d).comap _ (hPins q))
  let H (z : LabelledEndpoints b) := ∫⁻ a, W a * test (z, a) ∂K z
  have hH : Measurable H := ((hW.comp measurable_snd).mul hTest).lintegral_kernel_prod_right'
  have hE := measurePreserving_subperiodDiagonalEndpointEquiv b root
  calc
    _ = ∫⁻ z, H z ∂EndpointVolume b :=
      lintegral_fixedTwoCutLoopMeasure_chronologicalPaths b v d τ σ hTest
    _ = ∫⁻ z, (H ∘ e.symm) z ∂(volume : Measure (Torus b.side)).prod ν :=
      MeasurePreserving.lintegral_map_equiv H e.symm (hE.symm e)
    _ = ∫⁻ x, ∫⁻ z, H (e.symm (x, z)) ∂ν :=
      lintegral_prod (H ∘ e.symm) (hH.comp e.symm.measurable).aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro x
      let Kx := wholePeriodOpenRootSlotKernel b d root τ σ x x
      let g (p : WholePeriodOpenRootData b root × WholePeriodPathArray b) := f (x, p)
      have hg : Measurable g := hf.comp measurable_prodMk_left
      change _ = ∫⁻ p, g p ∂(ν ⊗ₘ Kx).withDensity (W ∘ Prod.snd)
      rw [lintegral_withDensity_eq_lintegral_mul _ (hW.comp measurable_snd) hg,
        Measure.lintegral_compProd ((hW.comp measurable_snd).mul hg)]
      apply lintegral_congr
      intro z
      have hKx : K (e.symm (x, z)) = Kx z := by
        change Measure.pi _ = Measure.pi _
        congr 1
        funext q
        exact congrArg (wholePeriodElementaryPinnedMeasure ⟨1, b.side⟩ d)
          (wholePeriodOpenRootSlotEndpoints_diag b root τ σ x z q).symm
      change (∫⁻ a, W a * f ((e (e.symm (x, z))).1, ((e (e.symm (x, z))).2, a)) ∂K (e.symm (x, z))) = _
      rw [hKx, e.apply_symm_apply]
      rfl

end
end BoseEinstein
