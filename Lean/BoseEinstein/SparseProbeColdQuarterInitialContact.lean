import BoseEinstein.SparseProbeColdQuarterBathSplit
import BoseEinstein.SparseProbeColdQuarterOldPrefixBudget
import BoseEinstein.SparseProbeColdQuarterPrefixEscape
import BoseEinstein.SparseProbeInitialBathRetainedAnchors

/-! The genuine retained-source centered initial contact cost in the cold two-cut law. -/

namespace BoseEinstein

open Set MeasureTheory ProbabilityTheory GoodSiteRouting MarkedSegment OAI.HardSphere OAI.HardSphere.Wiener
open OAI.HardSphere.GaussianPacking OpenArmFreezeContext
open scoped ENNReal Classical

open private measurableSet_sparseProbeBathEscapes from BoseEinstein.SparseProbeWarmBathPrefixEscape

noncomputable section

local notation "Frozen" root => (Finset.univ.erase root)

/-- Restrict the retained source roots to one anchor cell on one physical arm. -/
def sparseProbeColdQuarterPrefixRoots (b : Box) (τ σ : Equiv.Perm (Fin b.particles))
    {J : Type*} [Fintype J] (cell : J → Set (Torus b.side)) (gap : ℝ) (M : ℕ)
    (p : CanonicalSubperiodArmArray b) (roots : Finset (Fin b.particles)) (side : Fin 2) (c : J) :
    Finset (Fin b.particles) :=
  (roots.filter (fun root ↦ splitTiltedSubperiodArms b (Frozen root) p ∈
    quarterSubperiodAnchorPass b τ σ root cell {z | torusDistance b.side z.1 z.2 ≤ gap} M)).filter
    (fun root ↦ staticProbeRootAnchor b τ σ root (p.1.1.1, p.1.2) side ∈ cell c)

private theorem sparseProbeColdBathPrefixCost_eq_eligible (b : Box) (t R : ℝ) (cutoff : Time)
    (p : CanonicalSubperiodArmArray b) (root : Fin b.particles) (side : Fin 2)
    (new : ConfigurationPath 1 b.side) :
    sparseProbeColdBathPrefixCost b.side R cutoff new
      (sparseProbeColdQuarterFrozenPath b t root (splitTiltedSubperiodArms b (Frozen root) p).1.1 side) =
    sparseProbeInitialRetainedBathCost b.side R (configurationPrefix 1 b.side cutoff new)
      (fun j : Fin b.particles ↦ configurationPrefix 1 b.side cutoff
        (onePathAt j (sparseProbeQuarterSubperiodIncomingPath b t side p))) (fun j ↦ j ≠ root) := by
  unfold sparseProbeColdBathPrefixCost sparseProbeInitialRetainedBathCost
  congr 1
  apply propext
  constructor
  · rintro ⟨j, _, hj⟩
    exact ⟨j.val, (Finset.mem_erase.mp j.property).1, hj⟩
  · rintro ⟨j, hj, hContact⟩
    exact ⟨⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩⟩, trivial, hContact⟩

set_option maxHeartbeats 4300000 in
set_option backward.isDefEq.respectTransparency false in
/-- At a fixed quarter target offset and an anchor-cell index, the actual
centered cold initial contact budget vanishes with the physical prefix.
The old selection is evaluated before the independent proposed noise. -/
theorem exists_sparseProbeColdQuarter_initialContactBudget {Mμ : ℝ} (hMμ : 0 ≤ Mμ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ K : ℝ≥0∞, K ≠ ∞ ∧
    ∀ {I J : Type*} [Fintype I] [Fintype J] (full : Box) (a : BoundedRepulsion) (T : Temperature)
      {n m : ℕ} (hm : m + 1 ≤ full.particles) (S : Finset (Child n))
      {ε μ A distance l t H R rStay rClear rVisit : ℝ},
      0 ≤ ε → μ ≤ Mμ → 0 ≤ A → 1 ≤ T.val⁻¹ → 2 ≤ full.side.val ^ 2 →
      ∀ (hl : 0 < l) (ht : 0 < t), l + t = T.val⁻¹ / 2 →
      6 * H < full.side.val → 3 * H ≤ t → 0 < rStay → 0 < rClear → 0 ≤ rVisit →
      ∀ (origin : I → Point) (x center : I → Torus full.side),
      BoundedQuarterWideDensityCaps full a T S ε μ distance
        (fun i ↦ localTorusPositionProject full.side (origin i)) A →
      (∀ i, torusDistance full.side (localTorusPositionProject full.side (origin i)) (center i) ≤ distance) →
      (∀ i k, dist (localTorusPositionProject full.side (origin i) k) (x i k) ≤ 3 * H / 2) →
      ∀ (cell : J → Set (Torus full.side)) (home : I → J),
      (∀ i y, y ∈ cell (home i) → torusDistance full.side (center i) y + rStay + R ≤ rVisit) →
      (∀ i y, y ∈ cell (home i) → ∀ k,
        dist (localTorusPositionProject full.side (origin i) k) (y k) ≤ 3 * H / 2) →
      ∀ (M : ℕ) (side : Fin 2) (cutoff : Time), 0 < (cutoff : ℝ) → t * (cutoff : ℝ) ≤ 1 / 4 →
    let b := full.withParticles (m + 1)
    let v := Interaction.bounded a
    let w := sparseProbeQuarterField full.side S ε
    let q := ENNReal.ofReal (staticFieldSectorWeight full v T w (-1) μ ⟨m + 1, by omega⟩)
    let Z := canonicalStaticFieldLoopMeasure b v T w (-1) univ
    let c := ENNReal.ofReal ((b.particles.factorial : ℝ)⁻¹)
    ∀ (roots : Equiv.Perm (Fin b.particles) → Equiv.Perm (Fin b.particles) →
      CanonicalSubperiodArmArray b → I → Finset (Fin b.particles)),
    let active τ σ p i := sparseProbeColdQuarterPrefixRoots b τ σ cell (R + rStay + rClear) M p (roots τ σ p i) side (home i)
    q * ((Z⁻¹ * c ^ 2) * ∑ τ : Equiv.Perm (Fin b.particles), ∑ σ : Equiv.Perm (Fin b.particles),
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
  obtain ⟨K, hK, hOld⟩ := exists_sparseProbeColdQuarter_oldPrefixBudget hMμ
  refine ⟨C, hC, K, hK, ?_⟩
  intro I J _ _ full a T n m hm S ε μ A distance l t H R rStay rClear rVisit hε hμ hA hβ hSide hl ht
    hClock hBox hSpeed hStay hClear hVisit origin x center hWide hCenter hx cell home hNear hAnchor M side
    cutoff hCutoff hSmall b v w q Z c roots active
  let E := ENNReal.ofReal (C * (Real.sqrt (2 * t * (cutoff : ℝ)) / rStay) ^ 3)
  let B (p : CanonicalSubperiodArmArray b) := ∑ j : Fin b.particles,
    sparseProbeInitialBathCellCount b.side center rClear rVisit
      (configurationPrefix 1 b.side cutoff (onePathAt j (sparseProbeQuarterSubperiodIncomingPath b t side p)))
  let ν τ σ := staticProbeSubperiodLiftedBranch b v l ht τ σ w
  let N := Z⁻¹ * c ^ 2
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
  have hZB := boundedPartitionFunction_pos b a T
  have hNorm := lintegral_staticProbeQuarterSubperiodIncomingPath_eq_suffix b v T hZB hl ht hClock hw hwAbs side
    (measurable_const (a := (1 : ℝ≥0∞))) (fun _ _ ↦ rfl)
  let _ := isProbabilityMeasure_canonicalLoopMeasure b v T hZB
  let _ : IsProbabilityMeasure (canonicalStaticFieldTiltedLaw b v T w (-1)) :=
    isProbabilityMeasure_staticFieldTiltedLaw _ (measurable_canonicalStaticFieldOccupation b T hw)
      (abs_canonicalStaticFieldOccupation_le b T hwAbs) _
  simp only [lintegral_const, one_mul, measure_univ] at hNorm
  have hq : q ≤ 1 := ENNReal.ofReal_le_one.mpr (staticFieldSectorWeight_pos_le_one full v T hw hwAbs (-1) μ
    ⟨m + 1, by omega⟩ (boundedPartitionFunction_pos full a T) hZB).2
  have hOld' := hOld full a T hm S hε hμ hA hβ hSide hl ht hClock hClear hVisit
    (fun i ↦ localTorusPositionProject full.side (origin i)) center hWide hCenter side cutoff hCutoff hSmall
  change q * (N * ∑ τ, ∑ σ, ∫⁻ p, B p ∂ν τ σ) ≤ _ at hOld'
  refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl
    (Finset.sum_le_sum fun τ _ ↦ Finset.sum_le_sum fun σ _ ↦ hBranch τ σ))).trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
  have hA' : q * (N * (U * ∑ τ, ∑ σ, ν τ σ univ)) ≤ U := by
    rw [mul_left_comm N U]
    change q * (U * ((Z⁻¹ * c ^ 2) * ∑ τ, ∑ σ, staticProbeSubperiodLiftedBranch b v l ht τ σ w univ)) ≤ U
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

end
end BoseEinstein
