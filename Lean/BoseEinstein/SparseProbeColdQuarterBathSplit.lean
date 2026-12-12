import BoseEinstein.SparseProbeColdQuarterCenteredPaths
import BoseEinstein.SparseProbeWarmBathSplitMeasurable

/-! Split the exact cold centered bath rejection into one prefix and small bins per arm. -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set GoodSiteRouting MarkedSegment OAI.HardSphere OAI.HardSphere.Bridge OAI.HardSphere.Wiener
open OpenArmFreezeContext
open scoped Classical ENNReal

open private sparseProbeColdQuarterCenteredPath_direct from BoseEinstein.SparseProbeColdQuarterCenteredPaths
open private measurable_staticProbeRootDirectSample_at_root from BoseEinstein.StaticProbeRootSurvivalLoss
open private exists_prefixTime_of_le from BoseEinstein.PathCovering
open private sparseWarmDirectNoise from BoseEinstein.SparseProbeWarmSelfContactUnion
open private measurePreserving_sparseWarmDirectNoise from BoseEinstein.SparseProbeWarmDirectBathUnion

noncomputable section

local notation "Frozen" root => (Finset.univ.erase root)

def sparseProbeColdBathTrim (L : SideLength) {n : ℕ} (j : Fin n)
    (p : ConfigurationPath 1 L) : ConfigurationPath 1 L :=
  p.comp (sparseProbeBridgeBinTime (sparseProbePhaseMeshTime n j.castSucc)
    (sparseProbePhaseMeshTime n j.succ) (sparseProbePhaseMeshTime_le j))

theorem measurable_sparseProbeColdBathTrim (L : SideLength) {n : ℕ} (j : Fin n) :
    Measurable (sparseProbeColdBathTrim L j) := by
  apply Continuous.measurable
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_eval.comp (continuous_fst.prodMk
    ((sparseProbeBridgeBinTime _ _ (sparseProbePhaseMeshTime_le j)).continuous.comp continuous_snd))

/-- The prefix uses a single probability even if it hits several old paths. -/
def sparseProbeColdBathPrefixCost {J : Type*} [Fintype J] (L : SideLength) (R : ℝ) (cutoff : Time)
    (new : ConfigurationPath 1 L) (bath : J → ConfigurationPath 1 L) : ℝ≥0∞ :=
  sparseProbeInitialRetainedBathCost L R (configurationPrefix 1 L cutoff new)
    (fun j ↦ configurationPrefix 1 L cutoff (bath j)) (fun _ ↦ True)

/-- Microscopic bin costs count contacts with the exact frozen bath labels. -/
def sparseProbeColdBathBulkCost {J : Type*} [Fintype J] (L : SideLength) (R t buffer : ℝ) {n : ℕ} (i : Fin n)
    (new : ConfigurationPath 1 L) (bath : J → ConfigurationPath 1 L) : ℝ≥0∞ :=
  if buffer < t * (sparseProbePhaseMeshTime n i.castSucc : ℝ) then
    ∑ j, (sparseProbeBinContact L R).indicator (fun _ ↦ (1 : ℝ≥0∞))
      (sparseProbeColdBathTrim L i new, sparseProbeColdBathTrim L i (bath j))
  else 0

theorem measurable_sparseProbeColdBathPrefixCost {J Ω : Type*} [Fintype J] [MeasurableSpace Ω]
    (L : SideLength) (R : ℝ) (cutoff : Time) (new : Ω → ConfigurationPath 1 L) (hNew : Measurable new)
    (bath : J → Ω → ConfigurationPath 1 L) (hBath : ∀ j, Measurable (bath j)) :
    Measurable (fun p ↦ sparseProbeColdBathPrefixCost L R cutoff (new p) (fun j ↦ bath j p)) :=
  measurable_sparseProbeInitialRetainedBathCost L R _ ((configurationPrefix_continuous 1 L cutoff).measurable.comp hNew)
    _ (fun j ↦ (configurationPrefix_continuous 1 L cutoff).measurable.comp (hBath j)) _

theorem measurable_sparseProbeColdBathBulkCost {J Ω : Type*} [Fintype J] [MeasurableSpace Ω]
    (L : SideLength) (R t buffer : ℝ) {n : ℕ} (i : Fin n) (new : Ω → ConfigurationPath 1 L) (hNew : Measurable new)
    (bath : J → Ω → ConfigurationPath 1 L) (hBath : ∀ j, Measurable (bath j)) :
    Measurable (fun p ↦ sparseProbeColdBathBulkCost L R t buffer i (new p) (fun j ↦ bath j p)) := by
  unfold sparseProbeColdBathBulkCost
  split
  · exact Finset.measurable_fun_sum _ fun j _ ↦
      (measurable_const.indicator (measurableSet_sparseProbeBinContact L R)).comp
        (((measurable_sparseProbeColdBathTrim L i).comp hNew).prodMk ((measurable_sparseProbeColdBathTrim L i).comp (hBath j)))
  · exact measurable_const

private theorem sparseProbeColdBath_cover {n : ℕ} (hn : 0 < n) {t buffer : ℝ} (ht : 0 < t)
    (cutoff : Time) (hCover : buffer + t / (n : ℝ) ≤ t * (cutoff : ℝ)) (q : Time) :
    q ≤ cutoff ∨ ∃ i : Fin n, ∃ z : Time, buffer < t * (sparseProbePhaseMeshTime n i.castSucc : ℝ) ∧
      sparseProbeBridgeBinTime (sparseProbePhaseMeshTime n i.castSucc) (sparseProbePhaseMeshTime n i.succ)
        (sparseProbePhaseMeshTime_le i) z = q := by
  obtain ⟨i, z, hz⟩ := exists_sparseProbePhaseMeshTime_bin hn q
  by_cases hb : buffer < t * (sparseProbePhaseMeshTime n i.castSucc : ℝ)
  · exact Or.inr ⟨i, z, hb, hz⟩
  · left
    have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hBound : (q : ℝ) ≤ ((i.val : ℝ) + 1) / (n : ℝ) := by
      rw [← hz]
      change (1 - (z : ℝ)) * ((i.val : ℝ) / n) + (z : ℝ) * (((i.val + 1 : ℕ) : ℝ) / n) ≤ _
      push_cast
      have ha : (i.val : ℝ) / n ≤ ((i.val : ℝ) + 1) / n := by gcongr; linarith
      nlinarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr z.property.2)]
    apply le_of_mul_le_mul_left _ ht
    change t * (q : ℝ) ≤ t * (cutoff : ℝ)
    calc
      _ ≤ t * (((i.val : ℝ) + 1) / n) := mul_le_mul_of_nonneg_left hBound ht.le
      _ = t * (sparseProbePhaseMeshTime n i.castSucc : ℝ) + t / n := by
        change t * (((i.val : ℝ) + 1) / n) = t * ((i.val : ℝ) / n) + t / n
        ring
      _ ≤ _ := (add_le_add (le_of_not_gt hb) (le_refl _)).trans hCover

set_option maxHeartbeats 1800000 in
theorem one_le_sparseProbeColdBathCosts_of_contact {J : Type*} [Fintype J]
    (L : SideLength) (R : ℝ) {n : ℕ} (hn : 0 < n) {t buffer : ℝ} (ht : 0 < t)
    (cutoff : Time) (hCutoff : 0 < (cutoff : ℝ)) (hCover : buffer + t / (n : ℝ) ≤ t * (cutoff : ℝ))
    (new : ConfigurationPath 1 L) (bath : J → ConfigurationPath 1 L) (j : J) (q : Time)
    (hHit : torusDistance L (new q 0) (bath j q 0) ≤ R) :
    1 ≤ sparseProbeColdBathPrefixCost L R cutoff new bath + ∑ i : Fin n, sparseProbeColdBathBulkCost L R t buffer i new bath := by
  rcases sparseProbeColdBath_cover hn ht cutoff hCover q with hEarly | ⟨i, z, hLate, hz⟩
  · obtain ⟨s, hs⟩ := exists_prefixTime_of_le cutoff q hCutoff hEarly
    have hContact : (configurationPrefix 1 L cutoff new, configurationPrefix 1 L cutoff (bath j)) ∈
        sparseProbeBinContact L R := by
      refine ⟨s, ?_⟩
      change torusDistance L (new (prefixTime cutoff s) 0) (bath j (prefixTime cutoff s) 0) ≤ R
      rwa [hs]
    unfold sparseProbeColdBathPrefixCost sparseProbeInitialRetainedBathCost
    rw [ite_eq_left ⟨j, trivial, hContact⟩]
    exact le_self_add
  · let C (i : Fin n) := sparseProbeColdBathBulkCost L R t buffer i new bath
    have hContact : (sparseProbeColdBathTrim L i new, sparseProbeColdBathTrim L i (bath j)) ∈
        sparseProbeBinContact L R := ⟨z, by simpa only [sparseProbeColdBathTrim, ContinuousMap.comp_apply, hz] using hHit⟩
    have hOne : (1 : ℝ≥0∞) ≤ C i := by
      unfold C sparseProbeColdBathBulkCost
      rw [ite_eq_left hLate]
      let f (k : J) := (sparseProbeBinContact L R).indicator (fun _ ↦ (1 : ℝ≥0∞))
        (sparseProbeColdBathTrim L i new, sparseProbeColdBathTrim L i (bath k))
      have hf : f j = 1 := indicator_of_mem hContact _
      calc
        1 = f j := hf.symm
        _ ≤ _ := Finset.single_le_sum (f := f) (fun _ _ ↦ zero_le) (Finset.mem_univ j)
    refine hOne.trans ((Finset.single_le_sum (f := C) (fun _ _ ↦ zero_le) (Finset.mem_univ i)).trans ?_)
    exact le_add_self

/-- Expected initial and bulk costs of the two actual independently drawn
replacement arms at a fixed candidate root. -/
def sparseProbeColdQuarterBathCharge (b : Box) (t : ℝ) (τ σ : Equiv.Perm (Fin b.particles))
    (root : Fin b.particles) (e : SubperiodFrozenMarkExterior b (Frozen root))
    (R buffer : ℝ) (n : ℕ) (cutoff : Time) (x : Torus b.side) : ℝ≥0∞ :=
  ∑ d : Fin 2, ∫⁻ β,
    let new := sparseProbeColdQuarterCenteredPath b t τ σ root e d x β
    let bath := sparseProbeColdQuarterFrozenPath b t root e d
    sparseProbeColdBathPrefixCost b.side R cutoff new bath + ∑ i : Fin n,
      sparseProbeColdBathBulkCost b.side R t buffer i new bath ∂Bridge.law

set_option backward.isDefEq.respectTransparency false in
theorem measurable_sparseProbeColdQuarterBathCharge (b : Box) (t : ℝ) (τ σ : Equiv.Perm (Fin b.particles))
    (root : Fin b.particles) (R buffer : ℝ) (n : ℕ) (cutoff : Time) :
    Measurable (fun p : SubperiodFrozenMarkExterior b (Frozen root) × Torus b.side ↦
      sparseProbeColdQuarterBathCharge b t τ σ root p.1 R buffer n cutoff p.2) := by
  let E := SubperiodFrozenMarkExterior b (Frozen root)
  let G (d : Fin 2) (p : (E × Torus b.side) × Bridge.Noise) :=
    let new := sparseProbeColdQuarterCenteredPath b t τ σ root p.1.1 d p.1.2 p.2
    let bath := sparseProbeColdQuarterFrozenPath b t root p.1.1 d
    sparseProbeColdBathPrefixCost b.side R cutoff new bath + ∑ i : Fin n,
      sparseProbeColdBathBulkCost b.side R t buffer i new bath
  have hG (d : Fin 2) : Measurable (G d) := by
    let new (p : (E × Torus b.side) × Bridge.Noise) := sparseProbeColdQuarterCenteredPath b t τ σ root p.1.1 d p.1.2 p.2
    let bath (j : Frozen root) (p : (E × Torus b.side) × Bridge.Noise) := sparseProbeColdQuarterFrozenPath b t root p.1.1 d j
    have hArg : Measurable (fun p : (E × Torus b.side) × Bridge.Noise ↦ (p.1.1, p.1.2, p.2)) :=
      measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
    have hNew : Measurable new := by
      have h := (measurable_sparseProbeColdQuarterCenteredPath b t τ σ root d).comp hArg
      exact h
    have hBath (j : Frozen root) : Measurable (bath j) :=
      (measurable_sparseProbeColdQuarterFrozenPath b t root d j).comp measurable_fst.fst
    exact (measurable_sparseProbeColdBathPrefixCost b.side R cutoff new hNew bath hBath).add
      (Finset.measurable_fun_sum _ fun i _ ↦ measurable_sparseProbeColdBathBulkCost b.side R t buffer i new hNew bath hBath)
  exact Finset.measurable_fun_sum _ fun d _ ↦ (hG d).lintegral_prod_right'

set_option maxHeartbeats 2500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The exact centered bounded loss is charged on the same quarter and
with the same frozen bath. Prefixes are union costs, so an early contact
does not charge the total number of old particles. -/
theorem boundedQuarterCenteredBathLoss_le_coldBathCharge (b : Box) (v : BoundedRepulsion)
    {t : ℝ} (ht : 0 < t) (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles)
    (e : SubperiodFrozenMarkExterior b (Frozen root)) {m n : ℕ} (i : Child m) (hn : 0 < n)
    (buffer : ℝ) (cutoff : Time) (hCutoff : 0 < (cutoff : ℝ))
    (hCover : buffer + t / (n : ℝ) ≤ t * (cutoff : ℝ)) :
    ENNReal.ofReal (boundedQuarterCenteredBathLoss b v t τ σ root i e) ≤
      ∫⁻ x in sparseProbeCell b.side i (1 / 4), sparseProbeColdQuarterBathCharge b t τ σ root e v.range buffer n cutoff x := by
  let D := sparseProbeCell b.side i (1 / 4)
  let ν := Bridge.law.prod Bridge.law
  let μ := staticProbeRootDirectProposal b D
  let P (p : Torus b.side × (Bridge.Noise × Bridge.Noise)) :=
    staticProbeRootDirectSample b τ σ root e (staticProbeRootCenteredEnd b τ σ root e 0 p.1)
      (staticProbeRootCenteredEnd b τ σ root e 1 p.1) p.2
  let rad : {a : ℝ // 0 < a} := ⟨v.range, v.range_pos⟩
  let bad := (staticProbeRootBathClear b rad t τ σ root e.2)ᶜ
  have hP : Measurable P := measurable_staticProbeRootDirectSample_at_root b τ σ root e
    (measurable_staticProbeRootCenteredEnd b τ σ root e 0) (measurable_staticProbeRootCenteredEnd b τ σ root e 1)
  have hBad : MeasurableSet bad := (measurableSet_staticProbeRootBathClear b rad t τ σ root e.2).compl
  have : IsFiniteMeasure μ := by unfold μ staticProbeRootDirectProposal; infer_instance
  have hMass : ENNReal.ofReal (boundedQuarterCenteredBathLoss b v t τ σ root i e) = μ (P ⁻¹' bad) := by
    unfold boundedQuarterCenteredBathLoss staticProbeRootDirectBathContactMass
    change ENNReal.ofReal (μ (P ⁻¹' bad)).toReal = _
    exact ENNReal.ofReal_toReal (measure_ne_top _ _)
  rw [hMass, show μ = ((volume : Measure (Torus b.side)).restrict D).prod ν from rfl,
    Measure.prod_apply (hP hBad)]
  apply lintegral_mono
  intro x
  let Q (d : Fin 2) (β : Bridge.Noise) :=
    let new := sparseProbeColdQuarterCenteredPath b t τ σ root e d x β
    let bath := sparseProbeColdQuarterFrozenPath b t root e d
    sparseProbeColdBathPrefixCost b.side v.range cutoff new bath + ∑ i : Fin n,
      sparseProbeColdBathBulkCost b.side v.range t buffer i new bath
  let A : Set (Bridge.Noise × Bridge.Noise) := {β | P (x, β) ∈ bad}
  have hA : MeasurableSet A := hBad.preimage (hP.comp measurable_prodMk_left)
  have hQ (d : Fin 2) : Measurable (Q d) := by
    let new (β : Bridge.Noise) := sparseProbeColdQuarterCenteredPath b t τ σ root e d x β
    let bath (j : Frozen root) (_ : Bridge.Noise) := sparseProbeColdQuarterFrozenPath b t root e d j
    have hArg : Measurable (fun β : Bridge.Noise ↦ (e, x, β)) :=
      measurable_const.prodMk (measurable_const.prodMk measurable_id)
    have hNew : Measurable new := by
      have h := (measurable_sparseProbeColdQuarterCenteredPath b t τ σ root d).comp hArg
      exact h
    have hBath (j : Frozen root) : Measurable (bath j) := measurable_const
    exact (measurable_sparseProbeColdBathPrefixCost b.side v.range cutoff new hNew bath hBath).add
      (Finset.measurable_fun_sum _ fun j _ ↦ measurable_sparseProbeColdBathBulkCost b.side v.range t buffer j new hNew bath hBath)
  change ν A ≤ ∑ d, ∫⁻ β, Q d β ∂Bridge.law
  rw [← lintegral_indicator_one hA]
  refine (lintegral_mono (g := fun β ↦ ∑ d, Q d (sparseWarmDirectNoise β d)) ?_).trans_eq ?_
  · intro β
    by_cases h : β ∈ A
    · rw [indicator_of_mem h]
      have hUnion := compl_staticProbeRootBathClear_subset_iUnion_contactAt b rad t τ σ root e.2 h
      obtain ⟨j, q, hContact⟩ := mem_iUnion.mp hUnion
      let d := j.val.2
      let old : Frozen root := ⟨j.val.1, j.property⟩
      have hExact : torusDistance b.side
          (sparseProbeColdQuarterCenteredPath b t τ σ root e d x (sparseWarmDirectNoise β d) q 0)
          (sparseProbeColdQuarterFrozenPath b t root e d old q 0) ≤ v.range := by
        change torusDistance b.side
          (openArmPinnedSamplePath b.side t ((P (x, β)) (subperiodRootArmEquiv b root d)).2 q 0)
          (sparseProbeColdQuarterFrozenPath b t root e d old q 0) ≤ rad.val at hContact
        dsimp only [P] at hContact
        rw [sparseProbeColdQuarterCenteredPath_direct b t τ σ root e d x β] at hContact
        exact hContact
      have hOne : 1 ≤ Q d (sparseWarmDirectNoise β d) :=
        one_le_sparseProbeColdBathCosts_of_contact b.side v.range hn ht cutoff hCutoff hCover
          (sparseProbeColdQuarterCenteredPath b t τ σ root e d x (sparseWarmDirectNoise β d))
          (sparseProbeColdQuarterFrozenPath b t root e d) old q hExact
      exact hOne.trans (Finset.single_le_sum (f := fun d ↦ Q d (sparseWarmDirectNoise β d)) (fun _ _ ↦ zero_le) (Finset.mem_univ d))
    · rw [indicator_of_notMem h]
      exact zero_le
  · have hQ' (d : Fin 2) : Measurable (fun β ↦ Q d (sparseWarmDirectNoise β d)) :=
      (hQ d).comp (measurePreserving_sparseWarmDirectNoise d).measurable
    refine (lintegral_finsetSum Finset.univ (fun d _ ↦ hQ' d)).trans ?_
    exact Finset.sum_congr rfl fun d _ ↦ (measurePreserving_sparseWarmDirectNoise d).lintegral_comp (hQ d)

end
end BoseEinstein
