import BoseEinstein.SparseProbeHardSphereColdQuarterOldBath
import BoseEinstein.SparseProbeColdQuarterBulkContact

/-! # Centered quarter-cell replant contact for hard spheres -/

namespace BoseEinstein

open Set MeasureTheory ProbabilityTheory GoodSiteRouting MarkedSegment OAI.HardSphere OAI.HardSphere.Wiener
open OAI.HardSphere.GaussianPacking OpenArmFreezeContext
open scoped ENNReal Classical

open private measurableSet_sparseProbeBathEscapes from BoseEinstein.SparseProbeWarmBathPrefixEscape
open private sparseProbeColdBathPrefixCost_eq_eligible from BoseEinstein.SparseProbeColdQuarterInitialContact
open private measurable_sparseProbeColdQuarterCenteredTrim_noise from BoseEinstein.SparseProbeColdQuarterBulkContact
open private sparseProbeColdQuarterCenteredPath_direct from BoseEinstein.SparseProbeColdQuarterCenteredPaths
open private measurable_staticProbeRootDirectSample_at_root from BoseEinstein.StaticProbeRootSurvivalLoss
open private sparseWarmDirectNoise from BoseEinstein.SparseProbeWarmSelfContactUnion
open private measurePreserving_sparseWarmDirectNoise from BoseEinstein.SparseProbeWarmDirectBathUnion

noncomputable section

local notation "Frozen" root => (Finset.univ.erase root)

/-- Contact rejection of the direct centered hard-sphere proposal into a quarter cell. -/
def hardSphereQuarterCenteredBathLoss (b : Box) (a : SideLength) (t : ℝ)
    (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles) {m : ℕ}
    (i : Child m) (e : SubperiodFrozenMarkExterior b (Frozen root)) : ℝ :=
  staticProbeRootDirectBathContactMass b a t τ σ root e (sparseProbeCell b.side i (1 / 4))
    (staticProbeRootCenteredEnd b τ σ root e 0) (staticProbeRootCenteredEnd b τ σ root e 1)

set_option maxHeartbeats 2500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The exact centered hard-sphere loss is charged on the same quarter and
with the same frozen bath. Prefixes are union costs, so an early contact
does not charge the total number of old particles. -/
theorem hardSphereQuarterCenteredBathLoss_le_coldBathCharge (b : Box) (a : SideLength)
    {t : ℝ} (ht : 0 < t) (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles)
    (e : SubperiodFrozenMarkExterior b (Frozen root)) {m n : ℕ} (i : Child m) (hn : 0 < n)
    (buffer : ℝ) (cutoff : Time) (hCutoff : 0 < (cutoff : ℝ))
    (hCover : buffer + t / (n : ℝ) ≤ t * (cutoff : ℝ)) :
    ENNReal.ofReal (hardSphereQuarterCenteredBathLoss b a t τ σ root i e) ≤
      ∫⁻ x in sparseProbeCell b.side i (1 / 4), sparseProbeColdQuarterBathCharge b t τ σ root e a.val buffer n cutoff x := by
  let D := sparseProbeCell b.side i (1 / 4)
  let ν := Bridge.law.prod Bridge.law
  let μ := staticProbeRootDirectProposal b D
  let P (p : Torus b.side × (Bridge.Noise × Bridge.Noise)) :=
    staticProbeRootDirectSample b τ σ root e (staticProbeRootCenteredEnd b τ σ root e 0 p.1)
      (staticProbeRootCenteredEnd b τ σ root e 1 p.1) p.2
  let rad := a
  let bad := (staticProbeRootBathClear b rad t τ σ root e.2)ᶜ
  have hP : Measurable P := measurable_staticProbeRootDirectSample_at_root b τ σ root e
    (measurable_staticProbeRootCenteredEnd b τ σ root e 0) (measurable_staticProbeRootCenteredEnd b τ σ root e 1)
  have hBad : MeasurableSet bad := (measurableSet_staticProbeRootBathClear b rad t τ σ root e.2).compl
  have : IsFiniteMeasure μ := by unfold μ staticProbeRootDirectProposal; infer_instance
  have hMass : ENNReal.ofReal (hardSphereQuarterCenteredBathLoss b a t τ σ root i e) = μ (P ⁻¹' bad) := by
    unfold hardSphereQuarterCenteredBathLoss staticProbeRootDirectBathContactMass
    change ENNReal.ofReal (μ (P ⁻¹' bad)).toReal = _
    exact ENNReal.ofReal_toReal (measure_ne_top _ _)
  rw [hMass, show μ = ((volume : Measure (Torus b.side)).restrict D).prod ν from rfl,
    Measure.prod_apply (hP hBad)]
  apply lintegral_mono
  intro x
  let Q (d : Fin 2) (β : Bridge.Noise) :=
    let new := sparseProbeColdQuarterCenteredPath b t τ σ root e d x β
    let bath := sparseProbeColdQuarterFrozenPath b t root e d
    sparseProbeColdBathPrefixCost b.side a.val cutoff new bath + ∑ i : Fin n,
      sparseProbeColdBathBulkCost b.side a.val t buffer i new bath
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
    exact (measurable_sparseProbeColdBathPrefixCost b.side a.val cutoff new hNew bath hBath).add
      (Finset.measurable_fun_sum _ fun j _ ↦ measurable_sparseProbeColdBathBulkCost b.side a.val t buffer j new hNew bath hBath)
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
          (sparseProbeColdQuarterFrozenPath b t root e d old q 0) ≤ a.val := by
        change torusDistance b.side
          (openArmPinnedSamplePath b.side t ((P (x, β)) (subperiodRootArmEquiv b root d)).2 q 0)
          (sparseProbeColdQuarterFrozenPath b t root e d old q 0) ≤ rad.val at hContact
        dsimp only [P] at hContact
        rw [sparseProbeColdQuarterCenteredPath_direct b t τ σ root e d x β] at hContact
        exact hContact
      have hOne : 1 ≤ Q d (sparseWarmDirectNoise β d) :=
        one_le_sparseProbeColdBathCosts_of_contact b.side a.val hn ht cutoff hCutoff hCover
          (sparseProbeColdQuarterCenteredPath b t τ σ root e d x (sparseWarmDirectNoise β d))
          (sparseProbeColdQuarterFrozenPath b t root e d) old q hExact
      exact hOne.trans (Finset.single_le_sum (f := fun d ↦ Q d (sparseWarmDirectNoise β d)) (fun _ _ ↦ zero_le) (Finset.mem_univ d))
    · rw [indicator_of_notMem h]
      exact zero_le
  · have hQ' (d : Fin 2) : Measurable (fun β ↦ Q d (sparseWarmDirectNoise β d)) :=
      (hQ d).comp (measurePreserving_sparseWarmDirectNoise d).measurable
    refine (lintegral_finsetSum Finset.univ (fun d _ ↦ hQ' d)).trans ?_
    exact Finset.sum_congr rfl fun d _ ↦ (measurePreserving_sparseWarmDirectNoise d).lintegral_comp (hQ d)

set_option maxHeartbeats 4300000 in
set_option backward.isDefEq.respectTransparency false in
/-- At a fixed quarter target offset and an anchor-cell index, the actual
centered cold initial contact budget vanishes with the physical prefix.
The old selection is evaluated before the independent proposed noise. -/
theorem exists_sparseProbeHardSphereColdQuarter_initialContactBudget {Mμ : ℝ} (hMμ : 0 ≤ Mμ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ K : ℝ≥0∞, K ≠ ∞ ∧
    ∀ {I J : Type*} [Fintype I] [Fintype J] (full : Box) (a : SideLength) (T : Temperature)
      {n m : ℕ} (hm : m + 1 ≤ full.particles) (S : Finset (Child n))
      {ε μ A distance l t H R rStay rClear rVisit : ℝ},
      0 ≤ ε → μ ≤ Mμ → 0 ≤ A → 1 ≤ T.val⁻¹ → 2 ≤ full.side.val ^ 2 →
      0 < interactionPartitionFunction full (.hardSphere a) T →
      0 < interactionPartitionFunction (full.withParticles m) (.hardSphere a) T →
      0 < interactionPartitionFunction (full.withParticles (m + 1)) (.hardSphere a) T →
      ∀ (hl : 0 < l) (ht : 0 < t), l + t = T.val⁻¹ / 2 →
      6 * H < full.side.val → 3 * H ≤ t → 0 < rStay → 0 < rClear → 0 ≤ rVisit →
      ∀ (origin : I → Point) (x center : I → Torus full.side),
      SparseProbeQuarterWideDensityCaps full a T S ε μ distance
        (fun i ↦ localTorusPositionProject full.side (origin i)) A →
      (∀ i, torusDistance full.side (localTorusPositionProject full.side (origin i)) (center i) ≤ distance) →
      (∀ i k, dist (localTorusPositionProject full.side (origin i) k) (x i k) ≤ 3 * H / 2) →
      ∀ (cell : J → Set (Torus full.side)) (home : I → J),
      (∀ i y, y ∈ cell (home i) → torusDistance full.side (center i) y + rStay + R ≤ rVisit) →
      (∀ i y, y ∈ cell (home i) → ∀ k,
        dist (localTorusPositionProject full.side (origin i) k) (y k) ≤ 3 * H / 2) →
      ∀ (M : ℕ) (side : Fin 2) (cutoff : Time), 0 < (cutoff : ℝ) → t * (cutoff : ℝ) ≤ 1 / 4 →
    let b := full.withParticles (m + 1)
    let v := Interaction.hardSphere a
    let w := sparseProbeQuarterField full.side S ε
    let q := ENNReal.ofReal (staticFieldSectorWeight full v T w (-1) μ ⟨m + 1, by omega⟩)
    let partition := canonicalStaticFieldLoopMeasure b v T w (-1) univ
    let c := ENNReal.ofReal ((b.particles.factorial : ℝ)⁻¹)
    ∀ (roots : Equiv.Perm (Fin b.particles) → Equiv.Perm (Fin b.particles) →
      CanonicalSubperiodArmArray b → I → Finset (Fin b.particles)),
    let active τ σ p i := sparseProbeColdQuarterPrefixRoots b τ σ cell (R + rStay + rClear) M p (roots τ σ p i) side (home i)
    q * ((partition⁻¹ * c ^ 2) * ∑ τ : Equiv.Perm (Fin b.particles), ∑ σ : Equiv.Perm (Fin b.particles),
      ∫⁻ p, ∫⁻ β, (∑ i, ∑ root ∈ active τ σ p i,
        let e := (splitTiltedSubperiodArms b (Frozen root) p).1.1
        sparseProbeColdBathPrefixCost b.side R cutoff (sparseProbeColdQuarterCenteredPath b t τ σ root e side (x i) β)
          (sparseProbeColdQuarterFrozenPath b t root e side)) ∂Bridge.law
        ∂staticProbeSubperiodLiftedBranch b v l ht τ σ w) ≤
      ((Fintype.card I : ℝ≥0∞) * (M : ℝ≥0∞)) *
        (ENNReal.ofReal (C * (Real.sqrt (2 * t * (cutoff : ℝ)) / rStay) ^ 3) +
          (ENNReal.ofReal (1 + 2 * A) * ENNReal.ofReal (4 * Real.pi * (1 + rVisit) ^ 3)) *
            (ENNReal.ofReal (Real.sqrt (t * (cutoff : ℝ)) / (rClear / 2)) * K)) := by
  obtain ⟨C, hC, hEscape⟩ := exists_sparseProbeColdQuarterPrefixEscape_le
  obtain ⟨K, hK, hOld⟩ := exists_sparseProbeHardSphereColdQuarter_oldPrefixBudget hMμ
  refine ⟨C, hC, K, hK, ?_⟩
  intro I J _ _ full a T n m hm S ε μ A distance l t H R rStay rClear rVisit hε hμ hA hβ hSide hZ hZA hZB hl ht
    hClock hBox hSpeed hStay hClear hVisit origin x center hWide hCenter hx cell home hNear hAnchor M side
    cutoff hCutoff hSmall b v w q partition c roots active
  let E := ENNReal.ofReal (C * (Real.sqrt (2 * t * (cutoff : ℝ)) / rStay) ^ 3)
  let B (p : CanonicalSubperiodArmArray b) := ∑ j : Fin b.particles,
    sparseProbeInitialBathCellCount b.side center rClear rVisit
      (configurationPrefix 1 b.side cutoff (onePathAt j (sparseProbeQuarterSubperiodIncomingPath b t side p)))
  let ν τ σ := staticProbeSubperiodLiftedBranch b v l ht τ σ w
  let N := partition⁻¹ * c ^ 2
  let U := (Fintype.card I : ℝ≥0∞) * (M : ℝ≥0∞) * E
  have hB : Measurable B := Finset.measurable_fun_sum _ fun j _ ↦
    (measurable_sparseProbeInitialBathCellCount b.side center rClear rVisit).comp
      ((configurationPrefix_continuous 1 b.side cutoff).measurable.comp
        ((onePathAt_continuous j).measurable.comp (measurable_sparseProbeQuarterSubperiodIncomingPath b t side)))
  have hBranch (τ σ : Equiv.Perm (Fin b.particles)) :
      (∫⁻ p, ∫⁻ β, (∑ i, ∑ root ∈ active τ σ p i,
        let e := (splitTiltedSubperiodArms b (Frozen root) p).1.1
        sparseProbeColdBathPrefixCost b.side R cutoff (sparseProbeColdQuarterCenteredPath b t τ σ root e side (x i) β)
          (sparseProbeColdQuarterFrozenPath b t root e side)) ∂Bridge.law ∂ν τ σ) ≤
        U * ν τ σ univ + (M : ℝ≥0∞) * ∫⁻ p, B p ∂ν τ σ := by
    have hIntegrate (p : CanonicalSubperiodArmArray b)
        (hGap : ∀ (root : Fin b.particles) (j : Frozen root),
          splitTiltedSubperiodArms b (Frozen root) p ∈ quarterSubperiodAnchorPass b τ σ root cell
            {z | torusDistance b.side z.1 z.2 ≤ R + rStay + rClear} M →
          R + rStay + rClear < torusDistance b.side (staticProbeRootAnchor b τ σ root (p.1.1.1, p.1.2) side)
            (configurationPrefix 1 b.side cutoff (onePathAt j.val (sparseProbeQuarterSubperiodIncomingPath b t side p)) 0 0)) :
        (∫⁻ β, (∑ i, ∑ root ∈ active τ σ p i,
          let e := (splitTiltedSubperiodArms b (Frozen root) p).1.1
          sparseProbeColdBathPrefixCost b.side R cutoff (sparseProbeColdQuarterCenteredPath b t τ σ root e side (x i) β)
            (sparseProbeColdQuarterFrozenPath b t root e side)) ∂Bridge.law) ≤ U + (M : ℝ≥0∞) * B p := by
      let embed (i : I) : Fin b.particles ↪ I × Fin b.particles := ⟨fun j ↦ (i, j), fun _ _ h ↦ congrArg Prod.snd h⟩
      let A (i : I) := (active τ σ p i).map (embed i)
      let y (j : I × Fin b.particles) := staticProbeRootAnchor b τ σ j.2 (p.1.1.1, p.1.2) side
      let new (j : I × Fin b.particles) (β : Bridge.Noise) := configurationPrefix 1 b.side cutoff
        (sparseProbeColdQuarterCenteredPath b t τ σ j.2 (splitTiltedSubperiodArms b (Frozen j.2) p).1.1 side (x j.1) β)
      let bath (j : Fin b.particles) := configurationPrefix 1 b.side cutoff
        (onePathAt j (sparseProbeQuarterSubperiodIncomingPath b t side p))
      let escape (j : I × Fin b.particles) (β : Bridge.Noise) :=
        if ∃ s : Time, rStay < torusDistance b.side (y j) (new j β s 0) then (1 : ℝ≥0∞) else 0
      have hCard (i : I) : (A i).card ≤ M := by
        rw [Finset.card_map]
        exact card_sparseProbeColdQuarterRetainedAnchorCell_le b τ σ p _ cell _ M side (home i)
          (fun _ h ↦ (Finset.mem_filter.mp h).2)
      have hCell (i : I) (j : I × Fin b.particles) (hj : j ∈ A i) : y j ∈ cell (home i) := by
        obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hj
        exact (Finset.mem_filter.mp hr).2
      have hLocal (β : Bridge.Noise) :
          (∑ i, ∑ root ∈ active τ σ p i,
            let e := (splitTiltedSubperiodArms b (Frozen root) p).1.1
            sparseProbeColdBathPrefixCost b.side R cutoff (sparseProbeColdQuarterCenteredPath b t τ σ root e side (x i) β)
              (sparseProbeColdQuarterFrozenPath b t root e side)) ≤
          (∑ i, ∑ j ∈ A i, escape j β) + (M : ℝ≥0∞) * B p := by
        have h := sparseProbe_initialRetainedContact_le b.side center y A M hCard (fun j ↦ new j β) bath
          (fun j r ↦ r ≠ j.2) (fun i j hj ↦ hNear i (y j) (hCell i j hj)) (by
            intro i j hj r hr
            obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hj
            exact hGap k ⟨r, Finset.mem_erase.mpr ⟨hr, Finset.mem_univ _⟩⟩
              (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2)
        refine le_trans ?_ h
        apply le_of_eq
        apply Finset.sum_congr rfl
        intro i _
        rw [show A i = (active τ σ p i).map (embed i) from rfl, Finset.sum_map]
        exact Finset.sum_congr rfl fun r _ ↦ sparseProbeColdBathPrefixCost_eq_eligible b t R cutoff p r side _
      have hMeas (j : I × Fin b.particles) : Measurable (escape j) := by
        let S := {γ : ConfigurationPath 1 b.side | ∃ s : Time, rStay < torusDistance b.side (y j) (γ s 0)}
        have hS : MeasurableSet S := measurableSet_sparseProbeBathEscapes b.side (y j) rStay
        have hNew := measurable_sparseProbeColdQuarterCenteredPrefix_noise b t τ σ j.2
          (splitTiltedSubperiodArms b (Frozen j.2) p).1.1 side (x j.1) cutoff
        change Measurable (new j) at hNew
        have hEq : escape j = (new j ⁻¹' S).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
          funext β
          by_cases h : β ∈ new j ⁻¹' S
          · change (if ∃ s : Time, rStay < torusDistance b.side (y j) (new j β s 0) then 1 else 0 : ℝ≥0∞) = _
            rw [ite_eq_left (show ∃ s : Time, rStay < torusDistance b.side (y j) (new j β s 0) from h), indicator_of_mem h]
          · change (if ∃ s : Time, rStay < torusDistance b.side (y j) (new j β s 0) then 1 else 0 : ℝ≥0∞) = _
            rw [ite_eq_right (show ¬ ∃ s : Time, rStay < torusDistance b.side (y j) (new j β s 0) from h), indicator_of_notMem h]
        rw [hEq]
        exact measurable_const.indicator (hNew hS)
      have hEsc (i : I) (j : I × Fin b.particles) (hj : j ∈ A i) : (∫⁻ β, escape j β ∂Bridge.law) ≤ E := by
        have hY := hCell i j hj
        obtain ⟨r, _, rfl⟩ := Finset.mem_map.mp hj
        exact hEscape b ht τ σ r (splitTiltedSubperiodArms b (Frozen r) p).1.1 side (x i) (origin i)
          hBox hSpeed hStay (hAnchor i _ hY) (hx i) cutoff (hSmall.trans (by norm_num))
      refine (lintegral_mono hLocal).trans ?_
      rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
      refine add_le_add ?_ le_rfl
      rw [lintegral_finsetSum _ (fun i _ ↦ Finset.measurable_fun_sum _ (fun j _ ↦ hMeas j))]
      simp_rw [lintegral_finsetSum _ (fun j _ ↦ hMeas j)]
      calc
        _ ≤ ∑ _ : I, (M : ℝ≥0∞) * E := by
          apply Finset.sum_le_sum
          intro i _
          calc
            _ ≤ ∑ _j ∈ A i, E := Finset.sum_le_sum (fun j hj ↦ hEsc i j hj)
            _ ≤ _ := by
              rw [Finset.sum_const, nsmul_eq_mul]
              exact mul_le_mul' (by exact_mod_cast hCard i) le_rfl
        _ = U := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          exact (mul_assoc _ _ _).symm
    have hCond : ∀ᵐ p ∂ν τ σ, (∫⁻ β, (∑ i, ∑ root ∈ active τ σ p i,
        let e := (splitTiltedSubperiodArms b (Frozen root) p).1.1
        sparseProbeColdBathPrefixCost b.side R cutoff (sparseProbeColdQuarterCenteredPath b t τ σ root e side (x i) β)
          (sparseProbeColdQuarterFrozenPath b t root e side)) ∂Bridge.law) ≤ U + (M : ℝ≥0∞) * B p := by
      filter_upwards [sparseProbeColdQuarterFrozenPrefix_start_gap_ae b v l ht τ σ w cell M (R + rStay + rClear) cutoff] with p hp
      exact hIntegrate p (fun r j h ↦ hp r side j h)
    refine (lintegral_mono_ae hCond).trans_eq ?_
    rw [lintegral_add_right _ (hB.const_mul _), lintegral_const, lintegral_const_mul _ hB]
  have hw : Measurable w := sparseProbeQuarterField_measurable full.side S ε
  have hwAbs (x : Torus full.side) : |w x| ≤ ε / (torusMeshWidth full.side n) ^ 2 := by
    rw [abs_of_nonneg (sparseProbeQuarterField_nonneg full.side S hε x)]
    exact sparseProbeQuarterField_le full.side S hε x
  have hNorm := lintegral_staticProbeQuarterSubperiodIncomingPath_eq_suffix b v T hZB hl ht hClock hw hwAbs side
    (measurable_const (a := (1 : ℝ≥0∞))) (fun _ _ ↦ rfl)
  let _ := isProbabilityMeasure_canonicalLoopMeasure b v T hZB
  let _ : IsProbabilityMeasure (canonicalStaticFieldTiltedLaw b v T w (-1)) :=
    isProbabilityMeasure_staticFieldTiltedLaw _ (measurable_canonicalStaticFieldOccupation b T hw)
      (abs_canonicalStaticFieldOccupation_le b T hwAbs) _
  simp only [lintegral_const, one_mul, measure_univ] at hNorm
  have hq : q ≤ 1 := ENNReal.ofReal_le_one.mpr (staticFieldSectorWeight_pos_le_one full v T hw hwAbs (-1) μ
    ⟨m + 1, by omega⟩ hZ hZB).2
  have hOld' := hOld full a T hm S hε hμ hA hβ hSide hZ hZA hZB hl ht hClock hClear hVisit
    (fun i ↦ localTorusPositionProject full.side (origin i)) center hWide hCenter side cutoff hCutoff hSmall
  change q * (N * ∑ τ, ∑ σ, ∫⁻ p, B p ∂ν τ σ) ≤ _ at hOld'
  refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl
    (Finset.sum_le_sum fun τ _ ↦ Finset.sum_le_sum fun σ _ ↦ hBranch τ σ))).trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
  have hA' : q * (N * (U * ∑ τ, ∑ σ, ν τ σ univ)) ≤ U := by
    rw [mul_left_comm N U]
    change q * (U * ((partition⁻¹ * c ^ 2) * ∑ τ, ∑ σ, staticProbeSubperiodLiftedBranch b v l ht τ σ w univ)) ≤ U
    rw [hNorm, mul_one]
    exact (mul_le_mul' hq le_rfl).trans_eq (one_mul _)
  have hB' : q * (N * ((M : ℝ≥0∞) * ∑ τ, ∑ σ, ∫⁻ p, B p ∂ν τ σ)) ≤
      (M : ℝ≥0∞) * ((Fintype.card I : ℝ≥0∞) * ENNReal.ofReal (1 + 2 * A) *
        ENNReal.ofReal (4 * Real.pi * (1 + rVisit) ^ 3) *
        (ENNReal.ofReal (Real.sqrt (t * (cutoff : ℝ)) / (rClear / 2)) * K)) := by
    rw [mul_left_comm N, mul_left_comm q]
    exact mul_le_mul' le_rfl hOld'
  refine (add_le_add hA' hB').trans_eq ?_
  dsimp only [U, E]
  ac_rfl

set_option maxHeartbeats 4200000 in
set_option backward.isDefEq.respectTransparency false in
/-- One buffered bin, one relative anchor cell, and one common offset
give a cubic bound for the actual old-dependent retained proposal costs. -/
theorem exists_sparseProbeHardSphereColdQuarter_bulkContactBudget {Mμ R₀ buffer : ℝ}
    (hMμ : 0 ≤ Mμ) (hR₀ : 0 ≤ R₀) (hBuffer : 0 < buffer) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧
    ∀ {I J : Type*} [Fintype I] [Fintype J] (full : Box) (a : SideLength) (T : Temperature)
      {n m : ℕ} (hm : m + 1 ≤ full.particles) (S : Finset (Child n)) {ε μ A l t u H R gap : ℝ},
      0 ≤ ε → μ ≤ Mμ → 0 ≤ A → 1 ≤ T.val⁻¹ → 2 ≤ full.side.val ^ 2 →
      0 < interactionPartitionFunction full (.hardSphere a) T →
      0 < interactionPartitionFunction (full.withParticles m) (.hardSphere a) T →
      0 < interactionPartitionFunction (full.withParticles (m + 1)) (.hardSphere a) T →
      ∀ (hl : 0 < l) (ht : 0 < t), l + t = T.val⁻¹ / 2 →
      0 < u → u ≤ 1 / 2 → 8 * u ^ 2 ≤ t → 1 ≤ H → 3 * H ≤ t → 6 * H < full.side.val →
      0 ≤ R → R ≤ u * R₀ →
      ∀ (origin : I → Point) (x : I → Torus full.side) (c₀ : SparseProbeAnchorOffset H),
      SparseProbeQuarterWideDensityCaps full a T S ε μ (6 * H)
        (fun i ↦ localTorusPositionProject full.side (origin i)) A →
      (∀ i k, dist (localTorusPositionProject full.side (origin i) k) (x i k) ≤ 3 * H / 2) →
      ∀ (cell : J → Set (Torus full.side)) (home : I → J),
      (∀ i y, y ∈ cell (home i) → y ∈ sparseProbeRelativeAnchorCell full.side H (origin i) c₀) →
      (∀ i y, y ∈ cell (home i) → ∀ k,
        dist (localTorusPositionProject full.side (origin i) k) (y k) ≤ 3 * H / 2) →
      ∀ (M : ℕ) (side : Fin 2) (j : Fin (sparseProbeWarmBathEvenMesh u t)),
    let b := full.withParticles (m + 1)
    let v := Interaction.hardSphere a
    let w := sparseProbeQuarterField full.side S ε
    let q := ENNReal.ofReal (staticFieldSectorWeight full v T w (-1) μ ⟨m + 1, by omega⟩)
    let partition := canonicalStaticFieldLoopMeasure b v T w (-1) univ
    let c := ENNReal.ofReal ((b.particles.factorial : ℝ)⁻¹)
    ∀ (roots : Equiv.Perm (Fin b.particles) → Equiv.Perm (Fin b.particles) →
      CanonicalSubperiodArmArray b → I → Finset (Fin b.particles)),
    let active τ σ p i := sparseProbeColdQuarterPrefixRoots b τ σ cell gap M p (roots τ σ p i) side (home i)
    q * ((partition⁻¹ * c ^ 2) * ∑ τ : Equiv.Perm (Fin b.particles), ∑ σ : Equiv.Perm (Fin b.particles),
      ∫⁻ p, (∑ i, ∑ root ∈ active τ σ p i, ∫⁻ β,
        let e := (splitTiltedSubperiodArms b (Frozen root) p).1.1
        sparseProbeColdBathBulkCost b.side R t buffer j (sparseProbeColdQuarterCenteredPath b t τ σ root e side (x i) β)
          (sparseProbeColdQuarterFrozenPath b t root e side) ∂Bridge.law) ∂staticProbeSubperiodLiftedBranch b v l ht τ σ w) ≤
      ((Fintype.card I : ℝ≥0∞) * (M : ℝ≥0∞)) *
        (ENNReal.ofReal (u ^ 3) * (ENNReal.ofReal (1 + 2 * A) * K)) := by
  obtain ⟨P, hP, hMajor⟩ := exists_sparseProbeColdQuarterBin_le_reference hBuffer
  obtain ⟨K, hK, hOld⟩ := exists_sparseProbeHardSphereColdQuarter_oldBinBudget hMμ hR₀
  refine ⟨P * K, ENNReal.mul_ne_top hP hK, ?_⟩
  intro I J _ _ full a T n m hm S ε μ A l t u H R gap hε hμ hA hβ hSide hZ hZA hZB hl ht hClock hu hu₁ hMesh hH
    hSpeed hBox hR hRadius origin x c₀ hWide hx cell home hCell hGuard M side j b v w q partition c roots active
  let N := sparseProbeWarmBathEvenMesh u t
  let s₀ := sparseProbePhaseMeshTime N j.castSucc
  let s₁ := sparseProbePhaseMeshTime N j.succ
  let ρ (i : I) := (sparseProbeColdQuarterBinReference b.side t s₀ s₁ (origin i) c₀ (x i)).law b.side
  let bath (p : CanonicalSubperiodArmArray b) (r : Fin b.particles) :=
    sparseProbeColdBathTrim b.side j (onePathAt r (sparseProbeQuarterSubperiodIncomingPath b t side p))
  let F (i : I) (p : CanonicalSubperiodArmArray b) (γ : ConfigurationPath 1 b.side) :=
    ∑ r : Fin b.particles, (sparseProbeBinContact b.side R).indicator (fun _ ↦ (1 : ℝ≥0∞)) (γ, bath p r)
  let B (p : CanonicalSubperiodArmArray b) := ∑ r : Fin b.particles, ∑ i : I,
    ∫⁻ γ, (sparseProbeBinContact b.side R).indicator (fun _ ↦ (1 : ℝ≥0∞)) (γ, bath p r) ∂ρ i
  let ν τ σ := staticProbeSubperiodLiftedBranch b v l ht τ σ w
  have hF (i : I) (p : CanonicalSubperiodArmArray b) : Measurable (F i p) :=
    Finset.measurable_fun_sum _ fun _ _ ↦
      (measurable_const.indicator (measurableSet_sparseProbeBinContact b.side R)).comp (measurable_id.prodMk measurable_const)
  have hFs (i : I) (p : CanonicalSubperiodArmArray b) (root : Fin b.particles) (γ : ConfigurationPath 1 b.side) :
      (∑ r : Frozen root, (sparseProbeBinContact b.side R).indicator (fun _ ↦ (1 : ℝ≥0∞)) (γ, bath p r.val)) ≤ F i p γ := by
    unfold F
    change (∑ r ∈ (Frozen root).attach, (sparseProbeBinContact b.side R).indicator (fun _ ↦ (1 : ℝ≥0∞)) (γ, bath p r.val)) ≤ _
    rw [Finset.sum_attach (Frozen root) (fun r : Fin b.particles ↦
      (sparseProbeBinContact b.side R).indicator (fun _ ↦ (1 : ℝ≥0∞)) (γ, bath p r))]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ zero_le
  have hPoint (τ σ : Equiv.Perm (Fin b.particles)) (p : CanonicalSubperiodArmArray b) :
      (∑ i, ∑ root ∈ active τ σ p i, ∫⁻ β,
        let e := (splitTiltedSubperiodArms b (Frozen root) p).1.1
        sparseProbeColdBathBulkCost b.side R t buffer j (sparseProbeColdQuarterCenteredPath b t τ σ root e side (x i) β)
          (sparseProbeColdQuarterFrozenPath b t root e side) ∂Bridge.law) ≤ ((M : ℝ≥0∞) * P) * B p := by
    have hSingle (i : I) (root : Fin b.particles) (hr : root ∈ active τ σ p i) :
        (∫⁻ β, let e := (splitTiltedSubperiodArms b (Frozen root) p).1.1
          sparseProbeColdBathBulkCost b.side R t buffer j (sparseProbeColdQuarterCenteredPath b t τ σ root e side (x i) β)
            (sparseProbeColdQuarterFrozenPath b t root e side) ∂Bridge.law) ≤ P * ∫⁻ γ, F i p γ ∂ρ i := by
      let e := (splitTiltedSubperiodArms b (Frozen root) p).1.1
      let path (β : Bridge.Noise) := sparseProbeColdBathTrim b.side j (sparseProbeColdQuarterCenteredPath b t τ σ root e side (x i) β)
      have hPath : Measurable path := measurable_sparseProbeColdQuarterCenteredTrim_noise b t τ σ root e side (x i) j
      by_cases hBulk : buffer < t * (s₀ : ℝ)
      · have hGeo := sparseProbeColdQuarterBinMesh_geometry hu hMesh j
        have hTime : t * ((s₁ : ℝ) - (s₀ : ℝ)) ≤ 1 := hGeo.2.2.2.trans (by
          nlinarith only [hu.le, hu₁, mul_nonneg hu.le (sub_nonneg.mpr hu₁)])
        have hLen : (1 : ℝ) / 2 ≤ t := by linarith only [hH, hSpeed]
        have hrCell : staticProbeRootAnchor b τ σ root e.1.1 side ∈ cell (home i) := (Finset.mem_filter.mp hr).2
        have hDom : Bridge.law.map path ≤ P • ρ i := hMajor b hLen hSpeed hBox τ σ root e side (x i) (origin i)
          c₀ s₀ s₁ (sparseProbePhaseMeshTime_le j) hGeo.1 hGeo.2.1 hGeo.2.2.1 hTime hBulk.le (hx i)
          (hGuard i _ hrCell) (hCell i _ hrCell)
        have hK (β : Bridge.Noise) : sparseProbeColdBathBulkCost b.side R t buffer j
            (sparseProbeColdQuarterCenteredPath b t τ σ root e side (x i) β)
            (sparseProbeColdQuarterFrozenPath b t root e side) ≤ F i p (path β) := by
          unfold sparseProbeColdBathBulkCost
          rw [ite_eq_left hBulk]
          simp only [e, sparseProbeColdQuarterFrozenPath_split]
          exact hFs i p root (path β)
        refine (lintegral_mono hK).trans ?_
        rw [← lintegral_map (hF i p) hPath]
        refine (lintegral_mono' hDom le_rfl).trans_eq ?_
        rw [lintegral_smul_measure, smul_eq_mul]
      · have hZero (β : Bridge.Noise) : sparseProbeColdBathBulkCost b.side R t buffer j
            (sparseProbeColdQuarterCenteredPath b t τ σ root e side (x i) β)
            (sparseProbeColdQuarterFrozenPath b t root e side) = 0 := by
          unfold sparseProbeColdBathBulkCost
          exact ite_eq_right hBulk
        change (∫⁻ β, sparseProbeColdBathBulkCost b.side R t buffer j
          (sparseProbeColdQuarterCenteredPath b t τ σ root e side (x i) β)
          (sparseProbeColdQuarterFrozenPath b t root e side) ∂Bridge.law) ≤ _
        simp only [hZero, lintegral_zero, zero_le]
    calc
      _ ≤ ∑ i, ∑ root ∈ active τ σ p i, P * ∫⁻ γ, F i p γ ∂ρ i :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun root hr ↦ hSingle i root hr
      _ ≤ ∑ i, ((M : ℝ≥0∞) * P) * ∫⁻ γ, F i p γ ∂ρ i := by
        apply Finset.sum_le_sum
        intro i _
        have hCount : (active τ σ p i).card ≤ M := card_sparseProbeColdQuarterRetainedAnchorCell_le
          b τ σ p _ cell _ M side (home i) (fun _ h ↦ (Finset.mem_filter.mp h).2)
        rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
        exact mul_le_mul' (by exact_mod_cast hCount) le_rfl
      _ = _ := by
        rw [← Finset.mul_sum]
        congr 1
        change (∑ i, ∫⁻ γ, F i p γ ∂ρ i) = B p
        unfold F B
        have hSum (i : I) : (∫⁻ γ, ∑ r : Fin b.particles,
            (sparseProbeBinContact b.side R).indicator (fun _ ↦ (1 : ℝ≥0∞)) (γ, bath p r) ∂ρ i) =
            ∑ r : Fin b.particles, ∫⁻ γ, (sparseProbeBinContact b.side R).indicator (fun _ ↦ (1 : ℝ≥0∞)) (γ, bath p r) ∂ρ i :=
          lintegral_finsetSum _ (fun _ _ ↦
            (measurable_const.indicator (measurableSet_sparseProbeBinContact b.side R)).comp
              (measurable_id.prodMk measurable_const))
        simp_rw [hSum]
        exact Finset.sum_comm
  have hOld' := hOld full a T hm S hε hμ hA hβ hSide hZ hZA hZB hl ht hClock hu hu₁ hMesh hH hR hRadius origin x c₀ hWide hx side j
  change q * ((partition⁻¹ * c ^ 2) * ∑ τ, ∑ σ, ∫⁻ p, B p ∂ν τ σ) ≤ _ at hOld'
  have hBath (r : Fin b.particles) : Measurable (fun p ↦ bath p r) :=
    (measurable_sparseProbeColdBathTrim b.side j).comp
      ((onePathAt_continuous r).measurable.comp (measurable_sparseProbeQuarterSubperiodIncomingPath b t side))
  have hB : Measurable B := by
    apply Finset.measurable_fun_sum
    intro r _
    apply Finset.measurable_fun_sum
    intro i _
    let ref := sparseProbeColdQuarterBinReference b.side t s₀ s₁ (origin i) c₀ (x i)
    let read := sparseProbeOrientBin b.side ref.reverse ∘ sparseProbeReadBinRecord b.side
    have hRead : Measurable read := (measurable_sparseProbeOrientBin _ _).comp (measurable_sparseProbeReadBinRecord _)
    have : SFinite (ρ i) := by
      change SFinite ((sparseProbeReferenceBinRecord ref.center ref.startVariance ref.incrementVariance ref.bridgeScale).map read)
      rw [← map_sparseProbeReferenceRecordFromNoise, Measure.map_map hRead (measurable_sparseProbeReferenceRecordFromNoise _ _ _ _)]
      infer_instance
    have h : Measurable (fun p : ConfigurationPath 1 b.side × CanonicalSubperiodArmArray b ↦
        (sparseProbeBinContact b.side R).indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.1, bath p.2 r)) :=
      (measurable_const.indicator (measurableSet_sparseProbeBinContact b.side R)).comp
        (measurable_fst.prodMk ((hBath r).comp measurable_snd))
    exact h.lintegral_prod_left'
  refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl (Finset.sum_le_sum fun τ _ ↦ Finset.sum_le_sum fun σ _ ↦
    lintegral_mono (hPoint τ σ)))).trans ?_
  simp only [lintegral_const_mul _ hB, ← Finset.mul_sum]
  rw [mul_left_comm (partition⁻¹ * c ^ 2), mul_left_comm q]
  exact (mul_le_mul' (a := ((M : ℝ≥0∞) * P)) le_rfl hOld').trans_eq (by ac_rfl)

end
end BoseEinstein
