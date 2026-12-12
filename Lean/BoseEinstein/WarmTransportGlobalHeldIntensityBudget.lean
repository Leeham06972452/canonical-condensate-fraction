import BoseEinstein.WarmTransportReservedHeldIntensity

/-! Global terminal intensity budgets on the original reserved held environment. -/

namespace BoseEinstein

open Filter MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 210000

variable {b : Box} {T : Temperature} {k : ℕ}

local notation "X" => Torus b.side
local notation "A" => WarmTransportClosedBranch b
local notation "s[" a "]" => warmTransportClosedStitch b T k a
local notation "J[" a "]" => WarmTransportReservedSelection b T k a
local notation "t[" a "," i "]" => warmTransportReservedTag b T k a i
local notation "I[" a "," i "]" => (s[a]).WarmTransportNonemptyRetainedIndex (t[a,i])
local notation "order[" a "," i "," j "]" => (s[a]).warmTransportRefinementOrder (t[a,i]) j
local notation "root[" a "," i "," j "]" => (s[a]).warmTransportRefinementOrder_noRoot (t[a,i]) j
local notation "frozen[" a "," i "," j "]" => (s[a]).warmTransportRefinementOrder_disjoint (t[a,i]) j
local notation "H[" a "]" => WarmTransportReservedHeldSection b T k a
local notation "Held" => WarmTransportReservedHeldEnvironment b T k
local notation "Reserved" => WarmTransportReservedEnvironment b T k

variable (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ)

local notation "P[" q "," a "," i "]" => warmTransportReservedPhysicalBranch b T k v r reg clearance cap visitors q a i
local notation "held[" α "," q "," sites "]" => warmTransportReservedHeldEnvironmentMeasure b T k v r reg clearance cap visitors α q sites
local notation "reserved[" α "," q "]" => warmTransportReservedEnvironmentMeasure b T k v r reg clearance cap visitors α q
local notation "closed[" α "," q "]" => warmTransportClosedEnvironmentMeasure b T k v r reg clearance cap visitors α q
local notation "intensity[" a "," i "," j "]" => warmTransportReservedHeldFibreUnaryIntensity a i j v r reg clearance cap visitors

private def warmTransportReservedHeldSectionUnary (α : ℝ) (home U : Set X) (a : A) :
    ∀ j : WarmTransportReservedBranchIndex b T k a, H[a] j → ℝ
  | .inl _, _ => 0
  | .inr (.inl _), _ => 0
  | .inr (.inr _), ⟨none, _⟩ => 0
  | .inr (.inr i), ⟨some j, e⟩ => intensity[a,i,j] α home U e

/-- The ordinary endpoint intensity on the original held environment.
Only the nonempty moving strata carry weights of original moving labels. -/
def warmTransportReservedHeldUnaryIntensity (α : ℝ) (home U : Set X) (y : Held) : ℝ :=
  warmTransportReservedHeldSectionUnary v r reg clearance cap visitors α home U y.1 y.2.1 y.2.2

local notation "unary" => warmTransportReservedHeldUnaryIntensity v r reg clearance cap visitors

theorem measurable_warmTransportReservedHeldUnaryIntensity (α : ℝ) {home U : Set X}
    (hHome : MeasurableSet home) : Measurable (unary α home U : Held → ℝ) := by
  apply measurable_deletionSigmaFamily
  intro a
  apply measurable_deletionSigmaFamily
  intro i
  rcases i with i | i | i
  · exact measurable_const
  · exact measurable_const
  · apply measurable_deletionSigmaFamily
    intro j
    cases j with
    | none => exact measurable_const
    | some j => exact measurable_warmTransportReservedHeldFibreUnaryIntensity a i j v r reg clearance cap visitors α hHome

theorem warmTransportReservedHeldUnaryIntensity_mem_Icc {α : ℝ} {home U : Set X}
    (hd : 0 < α * (volume : Measure X).real U) (y : Held) :
    unary α home U y ∈ Icc (0 : ℝ) ((b.particles : ℝ) / (α * (volume : Measure X).real U)) := by
  have h₀ : (0 : ℝ) ∈ Icc (0 : ℝ) ((b.particles : ℝ) / (α * (volume : Measure X).real U)) :=
    ⟨le_rfl, div_nonneg (Nat.cast_nonneg _) hd.le⟩
  obtain ⟨a, i, y⟩ := y
  rcases i with i | i | i
  · exact h₀
  · exact h₀
  · obtain ⟨j, y⟩ := y
    cases j with
    | none => exact h₀
    | some j => exact warmTransportReservedHeldFibreUnaryIntensity_mem_Icc a i j v r reg clearance cap visitors hd y

theorem integrable_warmTransportReservedHeldUnaryIntensity (μ : Measure Held) [IsFiniteMeasure μ]
    {α : ℝ} {home U : Set X} (hHome : MeasurableSet home) (hd : 0 < α * (volume : Measure X).real U) :
    Integrable (unary α home U) μ := by
  apply (integrable_const ((b.particles : ℝ) / (α * (volume : Measure X).real U))).mono'
    (measurable_warmTransportReservedHeldUnaryIntensity v r reg clearance cap visitors α hHome).aestronglyMeasurable
  exact Eventually.of_forall fun y ↦ by
    obtain ⟨h₀, h₁⟩ := warmTransportReservedHeldUnaryIntensity_mem_Icc v r reg clearance cap visitors hd y
    rwa [Real.norm_of_nonneg h₀]

private theorem warmTransportReservedObservedTerminalCount_toReal_le (home U : Set X) (z : Reserved) :
    (warmTransportReservedObservedTerminalCount b T k r home U z.1 z.2.1 z.2.2).toReal ≤ b.particles := by
  obtain ⟨a, j, z⟩ := z
  rcases j with j | i | i
  · exact Nat.cast_nonneg _
  · exact Nat.cast_nonneg _
  · let s := s[a]
    let t := t[a,i]
    have hCard : Fintype.card s.Active ≤ b.particles := by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_injective (f := (Subtype.val : s.Active → Fin b.particles))
        Subtype.val_injective
    have hE : s.warmTransportEligibleTerminalCount U z.1 ≤ (Fintype.card s.Active : ℝ≥0∞) := by
      unfold OpenArmWholePeriodStitch.warmTransportEligibleTerminalCount
      calc
        _ ≤ ∑ _i : s.Active, (1 : ℝ≥0∞) := by
          apply Finset.sum_le_sum
          intro i _
          by_cases hi : s.physicalFreezeEnds z.1 i 0 ∈ U <;> simp [Set.indicator, hi]
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have h := (s.warmTransportObservedTerminalCount_le_eligible t.frozen r t.selection home U z).trans hE
    exact (ENNReal.toReal_mono (ENNReal.natCast_ne_top _) h).trans (by exact_mod_cast hCard)

/-- The ordinary endpoint weights on the exact held law inherit the
observed L¹ bound. The two corrections are one reserved mark and the
conditional exclusion error at each home label. -/
theorem integral_warmTransportReservedHeldUnaryIntensity_deviation_le
    {home sites U : Set X} (hHome : MeasurableSet home) (hSites : MeasurableSet sites)
    (hU : MeasurableSet U) (hSubset : home ⊆ sites)
    (hDiam : ∀ x ∈ home, ∀ y ∈ home, torusDistance b.side x y ≤ 50 * r)
    {q α M : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) (hd : 0 < α * (volume : Measure X).real U)
    (hClear : 0 ≤ clearance) (hClearR : clearance ≤ r) (hM₀ : 0 ≤ M) (target : ℝ)
    (hProb : IsProbabilityMeasure (closed[α,q])) :
    let d := α * (volume : Measure X).real U
    let ε := M * (((2 * cap : ℕ) : ℝ) * (4 * Real.pi * clearance ^ 3))
    ε < 1 →
    (∀ (a : A) (i : J[a]) (j : I[a,i]),
      let P := P[q,a,i]
      let μ := (s[a]).warmTransportHeldFibreMeasure (t[a,i]) r sites ((P univ)⁻¹ • P) (some j)
      let labels := (s[a]).warmTransportOrderedHomeLabels (t[a,i]) (order[a,i,j]) (root[a,i,j]) (frozen[a,i,j]) home
      let norm := (s[a]).warmTransportOrderedNormalizedUnary (t[a,i]) v r reg clearance cap visitors
        ((s[a]).canonicalFreezeFill (t[a,i]).root) (order[a,i,j]) (root[a,i,j]) (frozen[a,i,j])
      ∀ᵐ e ∂μ, ∀ l ∈ labels e, ∀ᵐ x ∂(volume : Measure X), norm l (e, x) ≤ M) →
    (∫ e, |unary α home U e - target| ∂held[α,q,sites]) ≤
      (∫ z, |(warmTransportEnvironmentObservedTerminalCount b T k r home U z).toReal / d - target| ∂closed[α,q]) +
        (1 + (cap : ℝ) * ε) / d := by
  intro d ε hSmall hEnvelope
  let cost := (1 + (cap : ℝ) * ε) / d
  have hε : 0 ≤ ε := by dsimp only [ε]; positivity
  have hCost : 0 ≤ cost := by dsimp only [cost]; positivity
  have hRootCost : 1 / d ≤ cost := div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hd.le
  let f (y : Held) := |unary α home U y - target|
  let obs (z : Reserved) := |(warmTransportReservedObservedTerminalCount b T k r home U z.1 z.2.1 z.2.2).toReal / d - target|
  let g (z : Reserved) := obs z + cost
  have hf : Measurable f := ((measurable_warmTransportReservedHeldUnaryIntensity v r reg clearance cap visitors α hHome).sub_const _).abs
  have hCount : Measurable (fun z : Reserved ↦ warmTransportReservedObservedTerminalCount b T k r home U z.1 z.2.1 z.2.2) :=
    measurable_deletionSigmaFamily fun a ↦ measurable_deletionSigmaFamily
      (measurable_warmTransportReservedObservedTerminalCount b T k r hHome hU a)
  have hObs : Measurable obs := ((hCount.ennreal_toReal.div_const d).sub_const target).abs
  have hg : Measurable g := hObs.add_const _
  have hObsBound (z : Reserved) : ‖obs z‖ ≤ (b.particles : ℝ) / d + |target| := by
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    exact (abs_sub _ _).trans (add_le_add
      ((abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg hd.le)).trans_le
        (div_le_div_of_nonneg_right (warmTransportReservedObservedTerminalCount_toReal_le r home U z) hd.le)) le_rfl)
  have hObsInt {R : Type} [MeasurableSpace R] {μ : Measure R} [IsFiniteMeasure μ] {read : R → Reserved}
      (hRead : Measurable read) : Integrable (fun z ↦ obs (read z)) μ :=
    (integrable_const _).mono' (hObs.comp hRead).aestronglyMeasurable (Eventually.of_forall fun z ↦ hObsBound (read z))
  have hPhysical (a : A) (i : J[a]) :
      (∫⁻ y, ENNReal.ofReal (f ⟨a, .inr (.inr i), y⟩)
        ∂warmTransportReservedHeldSectionMeasure b T k v r reg clearance cap visitors q sites a (.inr (.inr i))) ≤
      ∫⁻ z, ENNReal.ofReal (g ⟨a, .inr (.inr i), z⟩) ∂P[q,a,i] := by
    let s := s[a]
    let t := t[a,i]
    let P := P[q,a,i]
    let cell (j : Option I[a,i]) := {z | s.warmTransportHeldRefinementCell t r sites z = j}
    let G (z : s.PhysicalFreezeBranchRecord t.frozen) := g ⟨a, .inr (.inr i), z⟩
    let F (y : Σ j, s.WarmTransportRefinedHeld t j) := f ⟨a, .inr (.inr i), y⟩
    have hEmbed (j : WarmTransportReservedBranchIndex b T k a) :
        Measurable (fun y : H[a] j ↦ (⟨a, j, y⟩ : Held)) :=
      (measurableEmbedding_deletionSigmaMk a).measurable.comp (measurableEmbedding_deletionSigmaMk j).measurable
    have hF : Measurable F := hf.comp (hEmbed (.inr (.inr i)))
    have hRead : Measurable (fun z : s.PhysicalFreezeBranchRecord t.frozen ↦ (⟨a, .inr (.inr i), z⟩ : Reserved)) :=
      (measurableEmbedding_deletionSigmaMk a).measurable.comp (measurableEmbedding_deletionSigmaMk _).measurable
    let _ : IsFiniteMeasure P := isFiniteMeasure_warmTransportReservedPhysicalBranch b T k v r reg clearance cap visitors hq hq₁ a i
    have hG : Integrable G P := (hObsInt (μ := P) hRead).add (integrable_const cost)
    have hCells (j : Option I[a,i]) : MeasurableSet (cell j) := s.measurableSet_warmTransportHeldRefinementCell t r hSites j
    have hDisj : Pairwise (fun j j' ↦ Disjoint (cell j) (cell j')) := fun _ _ h ↦
      Set.disjoint_left.mpr fun _ hz hz' ↦ h (hz.symm.trans hz')
    have hCover : (⋃ j, cell j) = univ := by
      ext z
      exact iff_of_true (mem_iUnion.mpr ⟨_, rfl⟩) (mem_univ z)
    have hSum : (∫⁻ z, ENNReal.ofReal (G z) ∂P) = ∑ j, ∫⁻ z in cell j, ENNReal.ofReal (G z) ∂P := by
      calc
        _ = ∫⁻ z in ⋃ j, cell j, ENNReal.ofReal (G z) ∂P := by rw [hCover, Measure.restrict_univ]
        _ = _ := by rw [lintegral_iUnion hCells hDisj, tsum_fintype]
    change (∫⁻ y, ENNReal.ofReal (F y) ∂deletionSigmaEnvironment (fun _ ↦ 1)
      (s.warmTransportHeldFibreMeasure t r sites P)) ≤ ∫⁻ z, ENNReal.ofReal (G z) ∂P
    rw [lintegral_deletionSigmaEnvironment _ _ hF.ennreal_ofReal, hSum]
    simp only [one_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    cases j with
    | none =>
      have hNone : cell none = s.warmTransportClosedRetainedStratum t r sites ∅ :=
        s.warmTransportHeldRefinementCell_eq_none t r sites
      rw [s.warmTransportHeldFibreMeasure_none t r sites P, hNone]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (s.measurableSet_warmTransportClosedRetainedStratum t r hSites ∅)] with z hz
      have hEmpty : s.warmTransportRetainedMovingSet t r home z.1.1 = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro l hl
        obtain ⟨hf, hr, hs, hAnchor, hNear⟩ := (Finset.mem_filter.mp hl).2
        have hIn : l ∈ s.warmTransportRetainedMovingSet t r sites z.1.1 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf, hr, hs, hSubset hAnchor, hNear⟩
        change s.warmTransportRetainedMovingSet t r sites z.1.1 = ∅ at hz
        exact Finset.notMem_empty _ (hz ▸ hIn)
      have hBound := s.warmTransportMovingObservedDeviation_le t r home U z hd target
      unfold OpenArmWholePeriodStitch.warmTransportMovingObservedTerminalCount at hBound
      simp only [hEmpty, Finset.sum_empty, ENNReal.toReal_zero, zero_div] at hBound
      apply ENNReal.ofReal_le_ofReal
      change |0 - target| ≤ |(s.warmTransportObservedTerminalCount t.frozen r t.selection home U z).toReal / d - target| + cost
      exact hBound.trans (add_le_add le_rfl hRootCost)
    | some j =>
      let μ := s.warmTransportHeldFibreMeasure t r sites P (some j)
      let Q := P.restrict (cell (some j))
      let _ : IsFiniteMeasure μ := by
        unfold μ OpenArmWholePeriodStitch.warmTransportHeldFibreMeasure deletionRefinedFibreMeasure
        infer_instance
      have hInput := hEnvelope a i j
      dsimp only at hInput
      rw [warmTransportReservedHeldFibre_normalized_eq a i j v r reg clearance cap visitors hq hq₁ hSites] at hInput
      have hLocal := integral_warmTransportReservedHeldFibreUnaryIntensity_deviation_le a i j v r reg clearance cap visitors
        hHome hSites hU hSubset hDiam hq hq₁ hd hClear hClearR hM₀ target hSmall hInput
      have hU' : Integrable (intensity[a,i,j] α home U) μ := by
        apply (integrable_const ((b.particles : ℝ) / d)).mono'
          (measurable_warmTransportReservedHeldFibreUnaryIntensity a i j v r reg clearance cap visitors α hHome).aestronglyMeasurable
        exact Eventually.of_forall fun e ↦ by
          obtain ⟨h₀, h₁⟩ := warmTransportReservedHeldFibreUnaryIntensity_mem_Icc a i j v r reg clearance cap visitors hd e
          rwa [Real.norm_of_nonneg h₀]
      have hDev : Integrable (fun y ↦ F ⟨some j, y⟩) μ := (hU'.sub (integrable_const _)).abs
      rw [← ofReal_integral_eq_lintegral_ofReal hDev (Eventually.of_forall fun _ ↦ abs_nonneg _),
        ← ofReal_integral_eq_lintegral_ofReal (hG.integrableOn (s := cell (some j)))
          (Eventually.of_forall fun _ ↦ add_nonneg (abs_nonneg _) hCost)]
      apply ENNReal.ofReal_le_ofReal
      have hCell : P.restrict (cell (some j)) = P.restrict (s.warmTransportClosedRetainedStratum t r sites j.val) := by
        exact congrArg P.restrict (s.warmTransportHeldRefinementCell_eq_some t r sites j)
      rw [hCell]
      change _ ≤ ∫ z, obs ⟨a, .inr (.inr i), z⟩ + cost ∂P.restrict (s.warmTransportClosedRetainedStratum t r sites j.val)
      rw [integral_add (hObsInt (μ := P) hRead).integrableOn (integrable_const cost), integral_const, smul_eq_mul]
      dsimp only [cost]
      rw [← mul_div_assoc]
      exact hLocal
  have hGlobal : (∫⁻ y, ENNReal.ofReal (f y) ∂held[α,q,sites]) ≤ ∫⁻ z, ENNReal.ofReal (g z) ∂reserved[α,q] := by
    rw [warmTransportReservedHeldEnvironmentMeasure, warmTransportReservedEnvironmentMeasure,
      lintegral_deletionSigmaEnvironment _ _ hf.ennreal_ofReal, lintegral_deletionSigmaEnvironment _ _ hg.ennreal_ofReal]
    refine Finset.sum_le_sum fun a _ ↦ mul_le_mul' le_rfl ?_
    have hFA : Measurable (fun p : WarmTransportReservedHeldBranch b T k a ↦ f ⟨a, p⟩) :=
      hf.comp (measurableEmbedding_deletionSigmaMk a).measurable
    have hGA : Measurable (fun p : WarmTransportReservedBranchRecord b T k a ↦ g ⟨a, p⟩) :=
      hg.comp (measurableEmbedding_deletionSigmaMk a).measurable
    rw [warmTransportReservedHeldBranchMeasure, warmTransportReservedBranchMeasure,
      lintegral_deletionSigmaEnvironment _ _ hFA.ennreal_ofReal, lintegral_deletionSigmaEnvironment _ _ hGA.ennreal_ofReal]
    simp only [one_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rcases i with i | i | i
    · apply lintegral_mono
      intro z
      apply ENNReal.ofReal_le_ofReal
      change |0 - target| ≤ |(0 : ℝ≥0∞).toReal / d - target| + cost
      rw [ENNReal.toReal_zero, zero_div]
      exact le_add_of_nonneg_right hCost
    · apply lintegral_mono
      intro z
      apply ENNReal.ofReal_le_ofReal
      change |0 - target| ≤ |(0 : ℝ≥0∞).toReal / d - target| + cost
      rw [ENNReal.toReal_zero, zero_div]
      exact le_add_of_nonneg_right hCost
    · exact hPhysical a i
  let _ := hProb
  let _ : IsProbabilityMeasure (held[α,q,sites]) :=
    isProbabilityMeasure_warmTransportReservedHeldEnvironmentMeasure b T k v r reg clearance cap visitors α q hSites hProb
  let _ : IsProbabilityMeasure (reserved[α,q]) := by
    rw [← map_warmTransportReserveEnvironment b T k v r reg clearance cap visitors α q]
    infer_instance
  have hFI : Integrable f (held[α,q,sites]) :=
    ((integrable_warmTransportReservedHeldUnaryIntensity v r reg clearance cap visitors (held[α,q,sites]) hHome hd).sub
      (integrable_const _)).abs
  have hObsI : Integrable obs (reserved[α,q]) := hObsInt (μ := reserved[α,q]) (read := id) measurable_id
  have hGI : Integrable g (reserved[α,q]) := hObsI.add (integrable_const _)
  rw [← ofReal_integral_eq_lintegral_ofReal hFI (Eventually.of_forall fun _ ↦ abs_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hGI (Eventually.of_forall fun _ ↦ add_nonneg (abs_nonneg _) hCost)] at hGlobal
  have hG₀ : 0 ≤ ∫ z, g z ∂reserved[α,q] := integral_nonneg fun _ ↦ add_nonneg (abs_nonneg _) hCost
  have hLe := (ENNReal.ofReal_le_ofReal_iff hG₀).mp hGlobal
  change _ ≤ ∫ z, obs z + cost ∂reserved[α,q] at hLe
  rw [integral_add hObsI (integrable_const _), integral_const, probReal_univ, one_smul] at hLe
  unfold obs at hLe
  rw [integral_warmTransportReservedObservedTerminalDeviation b T k v r reg clearance cap visitors α q d target hHome hU] at hLe
  exact hLe

end
end BoseEinstein
