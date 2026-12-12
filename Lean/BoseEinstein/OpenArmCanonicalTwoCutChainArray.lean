import BoseEinstein.OpenArmPinnedChainArray
import BoseEinstein.CanonicalClosedTwoCutLaw
import BoseEinstein.CanonicalPinnedBranches
import BoseEinstein.SoftPathSplit

/-! # The two-cut canonical law on arrays of pinned chains -/

namespace BoseEinstein

open MeasureTheory
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

abbrev OpenArmSingletonChainArray (b : Box) (n : ℕ) :=
  Fin b.particles → OpenArmChainSample ⟨1, b.side⟩ n

/-- At each internal time and on each path piece, restore the original
configuration indexing from all its singleton coordinates. -/
def openArmJoinChainArray (b : Box) : (n : ℕ) → OpenArmSingletonChainArray b n → OpenArmChainSample b n
  | 0, a => (openArmSingletonPathEquiv b).symm a
  | n + 1, a =>
    (fun i ↦ (a i).1 0, ((openArmSingletonPathEquiv b).symm (fun i ↦ (a i).2.1),
      openArmJoinChainArray b n (fun i ↦ (a i).2.2)))

theorem measurable_openArmJoinChainArray (b : Box) (n : ℕ) : Measurable (openArmJoinChainArray b n) := by
  induction n with
  | zero => exact (openArmSingletonPathEquiv b).symm.measurable
  | succ n ih =>
      have hFirst : Measurable (fun a : OpenArmSingletonChainArray b (n + 1) ↦ fun i ↦ (a i).1 0) :=
        measurable_pi_iff.mpr (fun i ↦ (measurable_pi_apply 0).comp (measurable_pi_apply i).fst)
      have hPath : Measurable (fun a : OpenArmSingletonChainArray b (n + 1) ↦ fun i ↦ (a i).2.1) :=
        measurable_pi_iff.mpr (fun i ↦ (measurable_pi_apply i).snd.fst)
      have hTail : Measurable (fun a : OpenArmSingletonChainArray b (n + 1) ↦ fun i ↦ (a i).2.2) :=
        measurable_pi_iff.mpr (fun i ↦ (measurable_pi_apply i).snd.snd)
      exact hFirst.prodMk (((openArmSingletonPathEquiv b).symm.measurable.comp hPath).prodMk (ih.comp hTail))

/-- Cut each singleton path at the same physical times. -/
def openArmSingletonChainCut (b : Box) (last : {t : ℝ // 0 < t}) (lengths : List {t : ℝ // 0 < t})
    (ω : ConfigurationPath b.particles b.side) : OpenArmSingletonChainArray b lengths.length :=
  fun i ↦ openArmChainCut ⟨1, b.side⟩ last lengths (openArmSingletonPathEquiv b ω i)

theorem measurable_openArmSingletonChainCut (b : Box) (last : {t : ℝ // 0 < t})
    (lengths : List {t : ℝ // 0 < t}) : Measurable (openArmSingletonChainCut b last lengths) :=
  measurable_pi_iff.mpr fun i ↦ (measurable_openArmChainCut ⟨1, b.side⟩ last lengths).comp
    ((measurable_pi_apply i).comp (openArmSingletonPathEquiv b).measurable)

theorem openArmJoinChainArray_cut (b : Box) (last : {t : ℝ // 0 < t})
    (lengths : List {t : ℝ // 0 < t}) (ω : ConfigurationPath b.particles b.side) :
    openArmJoinChainArray b lengths.length (openArmSingletonChainCut b last lengths ω) =
      openArmChainCut b last lengths ω := by
  induction lengths generalizing ω with
  | nil => exact (openArmSingletonPathEquiv b).symm_apply_apply ω
  | cons first tail ih =>
      let r := openArmChainDuration last tail
      let u := subperiodCutTime first.val r.val first.property r.property
      change (ω u, ((openArmSingletonPathEquiv b).symm
        (openArmSingletonPathEquiv b (ω.comp (prefixTime u))),
        openArmJoinChainArray b tail.length
          (openArmSingletonChainCut b last tail (ω.comp (suffixTime u))))) =
        (ω u, (ω.comp (prefixTime u), openArmChainCut b last tail (ω.comp (suffixTime u))))
      rw [(openArmSingletonPathEquiv b).symm_apply_apply, ih]

private theorem interactionPathWeight_subperiodCut (b : Box) (v : Interaction)
    {l r : ℝ} (hl : 0 < l) (hr : 0 < r) (ω : ConfigurationPath b.particles b.side) :
    let u := subperiodCutTime l r hl hr
    interactionPathWeight b v (l + r) ω =
      interactionPathWeight b v l (ω.comp (prefixTime u)) *
        interactionPathWeight b v r (ω.comp (suffixTime u)) := by
  intro u
  cases v with
  | bounded w =>
      change ENNReal.ofReal (softPathWeight b w (l + r) ω) =
        ENNReal.ofReal (softPathWeight b w l (ω.comp (prefixTime u))) *
          ENNReal.ofReal (softPathWeight b w r (ω.comp (suffixTime u)))
      rw [← ENNReal.ofReal_mul (softPathWeight_pos b w l _).le]
      exact congrArg ENNReal.ofReal (softPathWeight_split b w l r hl hr ω)
  | hardSphere a =>
      let A := staysAllowed b.particles b.side a.val
      let p := ω.comp (prefixTime u)
      let q := ω.comp (suffixTime u)
      have h : ω ∈ A ↔ p ∈ A ∧ q ∈ A :=
        staysAllowed_split b.particles b.side a.val u (subperiodCutTime_pos hl hr)
          (subperiodCutTime_lt_one hl hr) ω
      change A.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω = A.indicator (fun _ ↦ 1) p * A.indicator (fun _ ↦ 1) q
      by_cases hp : p ∈ A <;> by_cases hq : q ∈ A <;> simp [h, hp, hq]

/-- The interaction weight of consecutive physical pieces, using the
duration of each reconstructed configuration path. -/
def openArmChainInteractionWeight (b : Box) (v : Interaction) (last : {t : ℝ // 0 < t}) :
    (lengths : List {t : ℝ // 0 < t}) → OpenArmChainSample b lengths.length → ℝ≥0∞
  | [], p => interactionPathWeight b v last.val p
  | first :: tail, p => interactionPathWeight b v first.val p.2.1 *
      openArmChainInteractionWeight b v last tail p.2.2

theorem measurable_openArmChainInteractionWeight (b : Box) (v : Interaction)
    (last : {t : ℝ // 0 < t}) (lengths : List {t : ℝ // 0 < t}) :
    Measurable (openArmChainInteractionWeight b v last lengths) := by
  induction lengths with
  | nil => exact measurable_interactionPathWeight b v last.val
  | cons first _ ih =>
      exact ((measurable_interactionPathWeight b v first.val).comp measurable_snd.fst).mul
        (ih.comp measurable_snd.snd)

theorem interactionPathWeight_eq_openArmChainInteractionWeight (b : Box) (v : Interaction)
    (last : {t : ℝ // 0 < t}) (lengths : List {t : ℝ // 0 < t})
    (ω : ConfigurationPath b.particles b.side) :
    interactionPathWeight b v (openArmChainDuration last lengths).val ω =
      openArmChainInteractionWeight b v last lengths (openArmChainCut b last lengths ω) := by
  induction lengths generalizing ω with
  | nil => rfl
  | cons first tail ih =>
      let r := openArmChainDuration last tail
      let u := subperiodCutTime first.val r.val first.property r.property
      change interactionPathWeight b v (first.val + r.val) ω =
        interactionPathWeight b v first.val (ω.comp (prefixTime u)) *
          openArmChainInteractionWeight b v last tail
            (openArmChainCut b last tail (ω.comp (suffixTime u)))
      rw [interactionPathWeight_subperiodCut b v first.property r.property, ih]

/-- Canonical interaction after the singleton cut records have been retained. -/
def openArmChainArrayWeight (b : Box) (v : Interaction) (last : {t : ℝ // 0 < t})
    (lengths : List {t : ℝ // 0 < t}) : OpenArmSingletonChainArray b lengths.length → ℝ≥0∞ :=
  openArmChainInteractionWeight b v last lengths ∘ openArmJoinChainArray b lengths.length

theorem measurable_openArmChainArrayWeight (b : Box) (v : Interaction) (last : {t : ℝ // 0 < t})
    (lengths : List {t : ℝ // 0 < t}) : Measurable (openArmChainArrayWeight b v last lengths) :=
  (measurable_openArmChainInteractionWeight b v last lengths).comp
    (measurable_openArmJoinChainArray b lengths.length)

/-- Heat-scaled free array measure for a single branch at fixed outer endpoints. -/
def openArmBranchChainArrayMeasure (b : Box) (last : {t : ℝ // 0 < t})
    (lengths : List {t : ℝ // 0 < t}) (e : LabelledEndpoints b) :
    Measure (OpenArmSingletonChainArray b lengths.length) :=
  Measure.pi (fun i ↦ openArmCutPinnedMeasure ⟨1, b.side⟩ last lengths (openArmSingletonEndpoints b e i))

/-- The entire interacting pinned branch pushes to the heat-scaled
singleton chain law with exactly the reconstructed physical weight. -/
theorem map_interactionPinnedBranchMeasure_chainArray (b : Box) (v : Interaction)
    (last : {t : ℝ // 0 < t}) (lengths : List {t : ℝ // 0 < t}) (e : LabelledEndpoints b) :
    let t := (openArmChainDuration last lengths).val
    (bridgeEndpointKernel b t (fun _ ↦ 1) e • interactionPinnedBranchMeasure b v t e).map
      (openArmSingletonChainCut b last lengths) =
    (openArmBranchChainArrayMeasure b last lengths e).withDensity (openArmChainArrayWeight b v last lengths) := by
  intro t
  let C := openArmSingletonChainCut b last lengths
  let w := openArmChainArrayWeight b v last lengths
  have hC : MeasurePreserving C (bridgeEndpointKernel b t (fun _ ↦ 1) e • freePinnedPathLaw b t e)
      (openArmBranchChainArrayMeasure b last lengths e) :=
    ⟨measurable_openArmSingletonChainCut b last lengths, map_openArmSingletonChains b last lengths e⟩
  have hW : interactionPathWeight b v t = w ∘ C := by
    funext ω
    change interactionPathWeight b v t ω = openArmChainInteractionWeight b v last lengths
      (openArmJoinChainArray b lengths.length (openArmSingletonChainCut b last lengths ω))
    rw [openArmJoinChainArray_cut]
    exact interactionPathWeight_eq_openArmChainInteractionWeight b v last lengths ω
  rw [interactionPinnedBranchMeasure, ← withDensity_smul_measure, hW]
  exact map_withDensity_comp_of_preserving hC (measurable_openArmChainArrayWeight b v last lengths)

/-- The actual two branches with both original cut permutations retained,
and with the common midpoint as their starting position. -/
def fixedTwoCutBranchPaths (b : Box) (t : ℝ) (τ σ : Equiv.Perm (Fin b.particles))
    (p : LoopPathSample b) : ConfigurationPath b.particles b.side × ConfigurationPath b.particles b.side :=
  singletonBathBranches b t (τ.symm * σ, loopSampleRelabelSecondCut b τ p)

theorem fixedTwoCutBranchPaths_eq (b : Box) (t : ℝ) (τ σ : Equiv.Perm (Fin b.particles))
    (p : LoopPathSample b) :
    fixedTwoCutBranchPaths b t τ σ p =
      (loopBranchPath b t (p.1.1, relabelConfiguration b τ p.1.2) p.2.1,
        loopBranchPath b t (p.1.1, relabelConfiguration b σ p.1.2) p.2.2) := by
  have hRel : relabelConfiguration b (τ.symm * σ) (relabelConfiguration b τ p.1.2) =
      relabelConfiguration b σ p.1.2 := by
    funext i
    simp only [relabelConfiguration_apply, Equiv.Perm.mul_apply, Equiv.apply_symm_apply]
  change (loopBranchPath b t (p.1.1, relabelConfiguration b τ p.1.2) p.2.1,
    loopBranchPath b t (p.1.1, relabelConfiguration b (τ.symm * σ)
      (relabelConfiguration b τ p.1.2)) p.2.2) = _
  rw [hRel]

theorem measurable_fixedTwoCutBranchPaths (b : Box) (t : ℝ)
    (τ σ : Equiv.Perm (Fin b.particles)) : Measurable (fixedTwoCutBranchPaths b t τ σ) :=
  (measurable_singletonBathBranches b t).comp
    (measurable_const.prodMk (loopSampleRelabelSecondCut b τ).measurable)

/-- Both original cut configurations and the arrays of cut-path records
of the two physical midpoint-oriented branches. -/
def fixedTwoCutChainArrays (b : Box) (last : {t : ℝ // 0 < t}) (lengths : List {t : ℝ // 0 < t})
    (τ σ : Equiv.Perm (Fin b.particles)) (p : LoopPathSample b) :
    LabelledEndpoints b × (OpenArmSingletonChainArray b lengths.length × OpenArmSingletonChainArray b lengths.length) :=
  (p.1, Prod.map (openArmSingletonChainCut b last lengths) (openArmSingletonChainCut b last lengths)
    (fixedTwoCutBranchPaths b (openArmChainDuration last lengths).val τ σ p))

theorem measurable_fixedTwoCutChainArrays (b : Box) (last : {t : ℝ // 0 < t})
    (lengths : List {t : ℝ // 0 < t}) (τ σ : Equiv.Perm (Fin b.particles)) :
    Measurable (fixedTwoCutChainArrays b last lengths τ σ) :=
  measurable_fst.prodMk (((measurable_openArmSingletonChainCut b last lengths).prodMap
    (measurable_openArmSingletonChainCut b last lengths)).comp (measurable_fixedTwoCutBranchPaths b _ τ σ))

set_option maxHeartbeats 420000 in
/-- Exact law of both cut-path arrays under the fixed two-cut canonical
measure. At each pair of original endpoint configurations, all internal
singleton joints and paths are integrated by the two products of
heat-scaled pinned chains, tilted by the physical branch interactions. -/
theorem lintegral_fixedTwoCutLoopMeasure_chainArrays (b : Box) (v : Interaction)
    (last : {t : ℝ // 0 < t}) (lengths : List {t : ℝ // 0 < t}) (τ σ : Equiv.Perm (Fin b.particles))
    {f : LabelledEndpoints b ×
      (OpenArmSingletonChainArray b lengths.length × OpenArmSingletonChainArray b lengths.length) → ℝ≥0∞}
    (hf : Measurable f) :
    let t := (openArmChainDuration last lengths).val
    (∫⁻ p, f (fixedTwoCutChainArrays b last lengths τ σ p) ∂fixedTwoCutLoopMeasure b v t τ σ) =
      ∫⁻ e : LabelledEndpoints b, ∫⁻ a,
        (openArmChainArrayWeight b v last lengths a.1 * openArmChainArrayWeight b v last lengths a.2) * f (e, a)
        ∂(openArmBranchChainArrayMeasure b last lengths (e.1, relabelConfiguration b τ e.2)).prod
          (openArmBranchChainArrayMeasure b last lengths (e.1, relabelConfiguration b σ e.2))
        ∂EndpointVolume b := by
  intro t
  let μ := (loopBranchReference b).prod (loopBranchReference b)
  let C := openArmSingletonChainCut b last lengths
  let W := openArmChainArrayWeight b v last lengths
  let G := fun p ↦ f (fixedTwoCutChainArrays b last lengths τ σ p)
  let e₁ (e : LabelledEndpoints b) : LabelledEndpoints b := (e.1, relabelConfiguration b τ e.2)
  let e₂ (e : LabelledEndpoints b) : LabelledEndpoints b := (e.1, relabelConfiguration b σ e.2)
  let d (p : LoopPathSample b) := loopBranchWeight b v t (e₁ p.1) p.2.1 *
    loopBranchWeight b v t (e₂ p.1) p.2.2
  have hRel (u : Configuration b) : relabelConfiguration b (τ.symm * σ) (relabelConfiguration b τ u) =
      relabelConfiguration b σ u := by
    funext i
    simp only [relabelConfiguration_apply, Equiv.Perm.mul_apply, Equiv.apply_symm_apply]
  have hD : Measurable d := by
    have hPull : d = loopSampleWeight b v t (τ.symm * σ) ∘ loopSampleRelabelSecondCut b τ := by
      funext p
      change loopBranchWeight b v t (e₁ p.1) p.2.1 * loopBranchWeight b v t (e₂ p.1) p.2.2 =
        loopBranchWeight b v t (e₁ p.1) p.2.1 *
          loopBranchWeight b v t (p.1.1, relabelConfiguration b (τ.symm * σ)
            (relabelConfiguration b τ p.1.2)) p.2.2
      rw [hRel]
    rw [hPull]
    exact (measurable_loopSampleWeight b v t (τ.symm * σ)).comp (loopSampleRelabelSecondCut b τ).measurable
  have hG : Measurable G := hf.comp (measurable_fixedTwoCutChainArrays b last lengths τ σ)
  change (∫⁻ p, G p ∂((EndpointVolume b).prod μ).withDensity d) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ hD hG, lintegral_prod _ (hD.mul hG).aemeasurable]
  apply lintegral_congr
  intro e
  let A := Prod.map (loopBranchPath b t (e₁ e)) (loopBranchPath b t (e₂ e))
  let H (p : LoopBranch b × LoopBranch b) := d (e, p)
  let g (p : ConfigurationPath b.particles b.side × ConfigurationPath b.particles b.side) :=
    f (e, (C p.1, C p.2))
  let ν₁ := bridgeEndpointKernel b t (fun _ ↦ 1) (e₁ e) • interactionPinnedBranchMeasure b v t (e₁ e)
  let ν₂ := bridgeEndpointKernel b t (fun _ ↦ 1) (e₂ e) • interactionPinnedBranchMeasure b v t (e₂ e)
  let ρ₁ := openArmBranchChainArrayMeasure b last lengths (e₁ e)
  let ρ₂ := openArmBranchChainArrayMeasure b last lengths (e₂ e)
  have hA : Measurable A := (measurable_loopBranchPath_fixedEndpoints b t (e₁ e)).prodMap
    (measurable_loopBranchPath_fixedEndpoints b t (e₂ e))
  have hC : Measurable C := measurable_openArmSingletonChainCut b last lengths
  have hH : Measurable H := hD.comp measurable_prodMk_left
  have hf₀ : Measurable (fun a ↦ f (e, a)) := hf.comp measurable_prodMk_left
  have hg : Measurable g := hf₀.comp (hC.prodMap hC)
  have hObs (p : LoopBranch b × LoopBranch b) : G (e, p) = g (A p) := by
    unfold G fixedTwoCutChainArrays
    rw [fixedTwoCutBranchPaths_eq]
    rfl
  have hMap₁ : ν₁.map C = ρ₁.withDensity W :=
    map_interactionPinnedBranchMeasure_chainArray b v last lengths (e₁ e)
  have hMap₂ : ν₂.map C = ρ₂.withDensity W :=
    map_interactionPinnedBranchMeasure_chainArray b v last lengths (e₂ e)
  have hFinite (z : LabelledEndpoints b) : IsFiniteMeasure (interactionPinnedBranchMeasure b v t z) := by
    have := isProbabilityMeasure_freePinnedPathLaw b (openArmChainDuration last lengths).property z
    apply isFiniteMeasure_of_le (freePinnedPathLaw b t z)
    calc
      _ ≤ (freePinnedPathLaw b t z).withDensity (fun _ ↦ 1) :=
        withDensity_mono (Filter.Eventually.of_forall
          (interactionPathWeight_le_one b v (openArmChainDuration last lengths).property.le))
      _ = _ := by rw [withDensity_const, one_smul]
  have hScaledFinite (z : LabelledEndpoints b) : IsFiniteMeasure
      (bridgeEndpointKernel b t (fun _ ↦ 1) z • interactionPinnedBranchMeasure b v t z) := by
    constructor
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top
      (freeEndpointKernel_pos_ne_top b (openArmChainDuration last lengths).property z).2.lt_top
      (measure_lt_top _ _)
  have hν₁ : IsFiniteMeasure ν₁ := hScaledFinite (e₁ e)
  have hν₂ : IsFiniteMeasure ν₂ := hScaledFinite (e₂ e)
  calc
    _ = ∫⁻ p, (H * (g ∘ A)) p ∂μ :=
      lintegral_congr (fun p ↦ congrArg (fun z ↦ H p * z) (hObs p))
    _ = ∫⁻ a, g a ∂(μ.withDensity H).map A := by
      rw [lintegral_map hg hA]
      exact (lintegral_withDensity_eq_lintegral_mul μ hH (hg.comp hA)).symm
    _ = ∫⁻ a, g a ∂ν₁.prod ν₂ := by
      congr 1
      have hMap := map_loopBranchPairWeight_eq_pinnedBranchMeasures b v
        (openArmChainDuration last lengths).property (e₁ e) (e₂ e)
      change _ = ν₁.prod ν₂
      rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
      exact hMap
    _ = ∫⁻ a, f (e, a) ∂(ν₁.map C).prod (ν₂.map C) := by
      rw [Measure.map_prod_map _ _ hC hC, lintegral_map hf₀ (hC.prodMap hC)]
      rfl
    _ = _ := by
      have hρ₂ : SFinite ρ₂ := by unfold ρ₂ openArmBranchChainArrayMeasure; infer_instance
      have hW := measurable_openArmChainArrayWeight b v last lengths
      have hw : Measurable (fun a : OpenArmSingletonChainArray b lengths.length ×
          OpenArmSingletonChainArray b lengths.length ↦ W a.1 * W a.2) :=
        (hW.comp measurable_fst).mul (hW.comp measurable_snd)
      rw [hMap₁, hMap₂, prod_withDensity hW hW]
      exact lintegral_withDensity_eq_lintegral_mul (ρ₁.prod ρ₂) hw hf₀

end
end BoseEinstein
