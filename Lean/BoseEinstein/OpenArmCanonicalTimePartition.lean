import BoseEinstein.OpenArmPhysicalClocks

/-! # The physical pair interaction across a labelled time partition -/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal BigOperators

noncomputable section

/-- A positive-length piece of the normalized time of a labelled path. -/
structure OpenArmCutInterval where
  left : Time
  right : Time
  left_lt_right : left < right

namespace OpenArmCutInterval

variable (c d : OpenArmCutInterval)

/-- Closed support of the piece. The two inherited cut endpoints
are tested for hard contacts. -/
def whole : Set Time := Set.Icc c.left c.right

/-- Ownership of normalized Lebesgue time. In a consecutive partition,
the cut is assigned to the piece ending there. -/
def owned : Set Time := if c.left = 0 then c.whole else Set.Ioc c.left c.right

theorem measurableSet_owned : MeasurableSet c.owned := by
  unfold owned
  split_ifs
  · exact measurableSet_Icc
  · exact measurableSet_Ioc

theorem owned_subset_whole : c.owned ⊆ c.whole := by
  unfold owned
  split_ifs
  · exact Set.Subset.rfl
  · exact Set.Ioc_subset_Icc_self

theorem width_pos : 0 < (c.right : ℝ) - (c.left : ℝ) := sub_pos.mpr c.left_lt_right

/-- Convert a normalized parameter in a piece to the normalized
parameter of the full labelled path. -/
def globalTime (s : Time) : Time :=
  ⟨(c.left : ℝ) + ((c.right : ℝ) - (c.left : ℝ)) * (s : ℝ), by
    have hl := c.left.property.1
    have hr := c.right.property.2
    have h₀ := mul_nonneg c.width_pos.le s.property.1
    have h₁ := mul_le_mul_of_nonneg_left s.property.2 c.width_pos.le
    constructor <;> linarith⟩

theorem continuous_globalTime : Continuous c.globalTime := by
  unfold globalTime
  exact (continuous_const.add (continuous_const.mul continuous_subtype_val)).subtype_mk _

theorem globalTime_mem_whole (s : Time) : c.globalTime s ∈ c.whole := by
  have h₀ := mul_nonneg c.width_pos.le s.property.1
  have h₁ := mul_le_mul_of_nonneg_left s.property.2 c.width_pos.le
  change (c.left : ℝ) ≤ (c.left : ℝ) + ((c.right : ℝ) - (c.left : ℝ)) * (s : ℝ) ∧
    (c.left : ℝ) + ((c.right : ℝ) - (c.left : ℝ)) * (s : ℝ) ≤ (c.right : ℝ)
  constructor <;> linarith

/-- Invert the piece parameter on its closed interval and clamp outside. -/
def localTime (s : Time) : Time :=
  projIcc 0 1 zero_le_one (((s : ℝ) - (c.left : ℝ)) / ((c.right : ℝ) - (c.left : ℝ)))

theorem measurable_localTime : Measurable c.localTime :=
  (continuous_projIcc.measurable.comp
    ((continuous_subtype_val.sub continuous_const).div_const _).measurable)

theorem globalTime_localTime {s : Time} (hs : s ∈ c.whole) : c.globalTime (c.localTime s) = s := by
  have h₀ : (c.left : ℝ) ≤ (s : ℝ) := hs.1
  have h₁ : (s : ℝ) ≤ (c.right : ℝ) := hs.2
  have hRange : ((s : ℝ) - (c.left : ℝ)) / ((c.right : ℝ) - (c.left : ℝ)) ∈
      Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr h₀) c.width_pos.le, (div_le_one₀ c.width_pos).mpr (by linarith)⟩
  apply Subtype.ext
  change (c.left : ℝ) + ((c.right : ℝ) - (c.left : ℝ)) *
    ((projIcc (0 : ℝ) 1 zero_le_one _) : ℝ) = s
  rw [projIcc_of_mem _ hRange, mul_comm ((c.right : ℝ) - (c.left : ℝ)),
    div_mul_cancel₀ _ c.width_pos.ne']
  ring

/-- The actual one-particle path, restricted to this cut and rescaled to
the time convention used by canonical arm kernels. -/
def piecePath (b : Box) (i : Fin b.particles) (ω : ConfigurationPath b.particles b.side) :
    ConfigurationPath 1 b.side :=
  (restrictConfigurationPath b (fun _ ↦ i) ω).comp ⟨c.globalTime, c.continuous_globalTime⟩

@[simp] theorem piecePath_apply (b : Box) (i : Fin b.particles)
    (ω : ConfigurationPath b.particles b.side) (s : Time) :
    c.piecePath b i ω s 0 = ω (c.globalTime s) i := rfl

/-- Real elapsed time carried by simultaneous positions in two pieces.
The measure records both local parameters of the original time. -/
def phase (t : ℝ) : Measure (Time × Time) :=
  (ENNReal.ofReal t • (volume : Measure Time).restrict (c.owned ∩ d.owned)).map
    (fun s ↦ (c.localTime s, d.localTime s))

instance (t : ℝ) : IsFiniteMeasure (c.phase d t) := by
  unfold phase
  have h : IsFiniteMeasure (ENNReal.ofReal t • (volume : Measure Time).restrict
      (c.owned ∩ d.owned)) := by
    constructor
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  infer_instance

/-- Contacts in the original labelled path compare a common normalized
time. A comparison across the end of the period belongs to a different
label or a different leg, and is not added here. -/
def overlap (n : ℤ) : Set (Time × Time) :=
  if n = 0 then {p | c.globalTime p.1 = d.globalTime p.2} else ∅

theorem isClosed_overlap (n : ℤ) : IsClosed (c.overlap d n) := by
  unfold overlap
  split_ifs
  · exact isClosed_eq (c.continuous_globalTime.comp continuous_fst)
      (d.continuous_globalTime.comp continuous_snd)
  · exact isClosed_empty

/-- The clock measure and hard-contact slices used by the physical
pair factor for these two pieces. -/
def comparisonTimes (t : ℝ) : OpenArmComparisonTimes where
  overlap := c.overlap d
  closed_overlap := c.isClosed_overlap d
  phase := c.phase d t
  sfinite_phase := inferInstance

theorem phase_ae_overlap_zero (t : ℝ) : ∀ᵐ p ∂c.phase d t, p ∈ c.overlap d 0 := by
  have hMap : Measurable (fun s ↦ (c.localTime s, d.localTime s)) :=
    c.measurable_localTime.prodMk d.measurable_localTime
  have hSet : MeasurableSet (c.overlap d 0) := (c.isClosed_overlap d 0).measurableSet
  unfold phase
  apply (ae_map_iff hMap.aemeasurable hSet).mpr
  filter_upwards [Measure.ae_smul_measure
    (ae_restrict_mem (c.measurableSet_owned.inter d.measurableSet_owned)
      (μ := (volume : Measure Time))) (ENNReal.ofReal t)] with s hs
  have hc := c.globalTime_localTime (c.owned_subset_whole hs.1)
  have hd := d.globalTime_localTime (d.owned_subset_whole hs.2)
  change c.globalTime (c.localTime s) = d.globalTime (d.localTime s)
  exact hc.trans hd.symm

/-- Real elapsed clock of a piece of a labelled path of positive duration. -/
def physicalClock {t : ℝ} (ht : 0 < t) : OpenArmPhysicalClock :=
  ⟨t * (c.left : ℝ), t * ((c.right : ℝ) - (c.left : ℝ)), mul_pos ht c.width_pos⟩

theorem physicalClock_absoluteTime {t : ℝ} (ht : 0 < t) (s : Time) :
    (c.physicalClock ht).absoluteTime s = t * (c.globalTime s : ℝ) := by
  unfold physicalClock OpenArmPhysicalClock.absoluteTime globalTime
  ring

theorem overlap_zero_eq_physical (c d : OpenArmCutInterval) {t : ℝ} (ht : 0 < t) :
    c.overlap d 0 = (c.physicalClock ht).overlap (d.physicalClock ht) t false 0 := by
  ext p
  rw [OpenArmPhysicalClock.mem_overlap_zero_distinct, c.physicalClock_absoluteTime,
    d.physicalClock_absoluteTime]
  simp only [overlap, ite_true, mem_ofPred_eq]
  exact ⟨fun h ↦ congrArg (fun s : Time ↦ t * (s : ℝ)) h,
    fun h ↦ Subtype.ext (mul_left_cancel₀ ht.ne' h)⟩

private theorem measurable_piecePotential (b : Box) (w : BoundedRepulsion)
    (γ δ : ConfigurationPath 1 b.side) :
    Measurable (fun p : Time × Time ↦ w.periodize b.side (γ p.1 0 - δ p.2 0)) :=
  (w.measurable_periodize b.side).comp
    ((((continuous_apply 0).comp γ.continuous).measurable.comp measurable_fst).sub
      (((continuous_apply 0).comp δ.continuous).measurable.comp measurable_snd))

theorem softAction_piecePath (b : Box) (w : BoundedRepulsion) {t : ℝ} (ht : 0 ≤ t)
    (ω : ConfigurationPath b.particles b.side) (i j : Fin b.particles) :
    openArmCanonicalSoftAction b.side w (c.phase d t) (c.piecePath b i ω, d.piecePath b j ω) =
      t * ∫ s in c.owned ∩ d.owned, w.periodize b.side (ω s i - ω s j) := by
  let γ := c.piecePath b i ω
  let δ := d.piecePath b j ω
  have hm := measurable_piecePotential b w γ δ
  have hMap : Measurable (fun s ↦ (c.localTime s, d.localTime s)) :=
    c.measurable_localTime.prodMk d.measurable_localTime
  change (∫ p, w.periodize b.side (γ p.1 0 - δ p.2 0) ∂c.phase d t) = _
  rw [phase, integral_map hMap.aemeasurable hm.aestronglyMeasurable, integral_smul_measure,
    ENNReal.toReal_ofReal ht, smul_eq_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (c.measurableSet_owned.inter d.measurableSet_owned)] with s hs
  have hc := c.globalTime_localTime (c.owned_subset_whole hs.1)
  have hd := d.globalTime_localTime (d.owned_subset_whole hs.2)
  simp only [γ, δ, piecePath_apply, hc, hd]

/-- The hard-contact test includes every common time of the two closed
pieces, including inherited endpoints. -/
theorem mem_canonicalContact_piecePath (b : Box) (ω : ConfigurationPath b.particles b.side)
    (i j : Fin b.particles) (r : ℝ) :
    (c.piecePath b i ω, d.piecePath b j ω) ∈ openArmCanonicalContact b.side (c.overlap d) r ↔
      ∃ s ∈ c.whole ∩ d.whole, torusDistance b.side (ω s i) (ω s j) ≤ r := by
  constructor
  · rintro ⟨n, ⟨u, v⟩, hτ, hContact⟩
    have hn : n = 0 := by
      by_contra h
      simp [overlap, h] at hτ
    have hEq : c.globalTime u = d.globalTime v := by
      simpa [overlap, hn] using hτ
    refine ⟨c.globalTime u, ⟨c.globalTime_mem_whole u, hEq ▸ d.globalTime_mem_whole v⟩, ?_⟩
    simpa only [piecePath_apply, hEq] using hContact
  · rintro ⟨s, hs, hContact⟩
    have hc := c.globalTime_localTime hs.1
    have hd := d.globalTime_localTime hs.2
    refine ⟨0, (c.localTime s, d.localTime s), ?_, ?_⟩
    · simp only [overlap, ite_true, mem_ofPred_eq, hc, hd]
    · simpa only [piecePath_apply, hc, hd] using hContact

/-- The physical interaction factor from two pieces of the original
labelled path, at a common phase. -/
def pairFactor (b : Box) (interaction : Interaction) (t : ℝ)
    (ω : ConfigurationPath b.particles b.side) (i j : Fin b.particles) : ℝ≥0∞ :=
  ENNReal.ofReal (openArmCanonicalPairWeight b.side interaction (c.overlap d) (c.phase d t)
    (c.piecePath b i ω, d.piecePath b j ω))

end OpenArmCutInterval

private theorem integral_partition_owned {P : Type*} [Fintype P] (cut : P → OpenArmCutInterval)
    (hCover : ∀ s, ∃! k, s ∈ (cut k).owned) (μ : Measure Time)
    (f : Time → ℝ) (hInt : Integrable f μ) :
    (∫ s, f s ∂μ) = ∑ k, ∫ s in (cut k).owned, f s ∂μ := by
  have hUnion : (⋃ k, (cut k).owned) = Set.univ := by
    ext s
    simp only [mem_iUnion, mem_univ, iff_true]
    exact (hCover s).exists
  have hDisj : Pairwise (fun k l ↦ Disjoint (cut k).owned (cut l).owned) := by
    intro k l hkl
    refine disjoint_left.mpr ?_
    intro s hs ht
    obtain ⟨m, _, hUnique⟩ := hCover s
    exact hkl ((hUnique k hs).trans (hUnique l ht).symm)
  have hMeasure := Measure.restrict_iUnion (μ := μ) hDisj (fun k ↦ (cut k).measurableSet_owned)
  rw [hUnion, Measure.restrict_univ, Measure.sum_fintype] at hMeasure
  conv_lhs => rw [hMeasure]
  exact integral_finsetSum_measure (fun _ _ ↦ hInt.integrableOn)

private theorem integral_partition_pair_owned {P Q : Type*} [Fintype P] [Fintype Q]
    (cut : P → OpenArmCutInterval) (cut' : Q → OpenArmCutInterval)
    (hCover : ∀ s, ∃! k, s ∈ (cut k).owned) (hCover' : ∀ s, ∃! k, s ∈ (cut' k).owned)
    (f : Time → ℝ) (hInt : Integrable f volume) :
    (∫ s, f s) = ∑ k, ∑ l, ∫ s in (cut k).owned ∩ (cut' l).owned, f s := by
  rw [integral_partition_owned cut hCover volume f hInt]
  refine Finset.sum_congr rfl (fun k _ ↦ ?_)
  rw [integral_partition_owned cut' hCover' _ f hInt.integrableOn]
  refine Finset.sum_congr rfl (fun l _ ↦ ?_)
  rw [Measure.restrict_restrict (cut' l).measurableSet_owned, inter_comm]

private theorem integrable_canonicalPairPotential (b : Box) (w : BoundedRepulsion)
    (ω : ConfigurationPath b.particles b.side) (i j : Fin b.particles) :
    Integrable (fun s ↦ w.periodize b.side (ω s i - ω s j)) volume := by
  have hm : Measurable (fun s ↦ w.periodize b.side (ω s i - ω s j)) :=
    (w.measurable_periodize b.side).comp
      (((continuous_apply i).comp ω.continuous).measurable.sub
        ((continuous_apply j).comp ω.continuous).measurable)
  obtain ⟨C, _, hC⟩ := w.periodize_bounded b.side
  refine (integrable_const C).mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall (fun s ↦ ?_))
  simpa only [Real.norm_eq_abs, abs_of_nonneg (w.periodize_nonneg b.side _)] using hC (ω s i - ω s j)

variable {b : Box} {P : Fin b.particles → Type*} [∀ i, Fintype (P i)]

/-- The full bounded action is the sum of the physical pair actions.
Per-label cut partitions can differ. The strict label order counts each
particle pair once, and the owned-piece intersections count each time once. -/
theorem canonicalSoftAction_eq_sum_cutPairs (w : BoundedRepulsion) {t : ℝ} (ht : 0 ≤ t)
    (ω : ConfigurationPath b.particles b.side) (cut : (i : Fin b.particles) → P i → OpenArmCutInterval)
    (hCover : ∀ i s, ∃! k, s ∈ (cut i k).owned) :
    t * (∫ s : Time, (Interaction.bounded w).pairEnergy b (ω s)) =
      ∑ i, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), ∑ p : P i, ∑ q : P j,
        openArmCanonicalSoftAction b.side w ((cut i p).phase (cut j q) t)
          ((cut i p).piecePath b i ω, (cut j q).piecePath b j ω) := by
  let f (i j : Fin b.particles) (s : Time) := w.periodize b.side (ω s i - ω s j)
  let after (i : Fin b.particles) := Finset.univ.filter (fun j ↦ i < j)
  have hInt (i j : Fin b.particles) : Integrable (f i j) volume :=
    integrable_canonicalPairPotential b w ω i j
  have hE (i j : Fin b.particles) : t * (∫ s, f i j s) =
      ∑ p : P i, ∑ q : P j, openArmCanonicalSoftAction b.side w ((cut i p).phase (cut j q) t)
        ((cut i p).piecePath b i ω, (cut j q).piecePath b j ω) := by
    rw [integral_partition_pair_owned (cut i) (cut j) (hCover i) (hCover j) _ (hInt i j),
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun q _ ↦ ((cut i p).softAction_piecePath (cut j q) b w ht ω i j).symm)
  change t * (∫ s, ∑ i, ∑ j ∈ after i, f i j s) = _
  rw [integral_finsetSum Finset.univ (fun i _ ↦ integrable_finsetSum (after i) (fun j _ ↦ hInt i j)),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum (after i) (fun j _ ↦ hInt i j), Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ ↦ hE i j)

private theorem ofReal_exp_neg_sum {J : Type*} (s : Finset J) (f : J → ℝ) :
    ENNReal.ofReal (Real.exp (-(∑ j ∈ s, f j))) =
      ∏ j ∈ s, ENNReal.ofReal (Real.exp (-f j)) := by
  rw [← Finset.sum_neg_distrib, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg
    (fun _ _ ↦ Real.exp_nonneg _)]

/-- The full canonical path weight is the product of the physical factors
on each pair of time pieces for each unordered original label pair.
Soft interactions use uniquely owned intersections. Hard contacts are
tested on the closed intersections, including every cut endpoint. -/
theorem interactionPathWeight_eq_prod_cutPairFactors (interaction : Interaction) {t : ℝ} (ht : 0 ≤ t)
    (ω : ConfigurationPath b.particles b.side) (cut : (i : Fin b.particles) → P i → OpenArmCutInterval)
    (hCover : ∀ i s, ∃! k, s ∈ (cut i k).owned) :
    interactionPathWeight b interaction t ω =
      ∏ i, ∏ j ∈ Finset.univ.filter (fun j ↦ i < j), ∏ p : P i, ∏ q : P j,
        (cut i p).pairFactor (cut j q) b interaction t ω i j := by
  classical
  cases interaction with
  | bounded w =>
      change ENNReal.ofReal (softPathWeight b w t ω) = _
      unfold softPathWeight
      rw [neg_mul, canonicalSoftAction_eq_sum_cutPairs w ht ω cut hCover]
      simp_rw [ofReal_exp_neg_sum]
      rfl
  | hardSphere r =>
      change (staysAllowed b.particles b.side r.val).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω = _
      have hAllowed : ω ∈ staysAllowed b.particles b.side r.val ↔
          ∀ s : Time, ∀ i j : Fin b.particles, i < j → r.val < torusDistance b.side (ω s i) (ω s j) := by
        constructor
        · intro h s i j hij
          exact h (Set.mem_range_self s) i j hij
        · rintro h _ ⟨s, rfl⟩
          exact h s
      by_cases h : ω ∈ staysAllowed b.particles b.side r.val
      · rw [Set.indicator_of_mem h]
        symm
        apply Finset.prod_eq_one
        intro i _
        apply Finset.prod_eq_one
        intro j hj
        apply Finset.prod_eq_one
        intro p _
        apply Finset.prod_eq_one
        intro q _
        have hij := (Finset.mem_filter.mp hj).2
        have hNo : ((cut i p).piecePath b i ω, (cut j q).piecePath b j ω) ∉
            openArmCanonicalContact b.side ((cut i p).overlap (cut j q)) r.val := by
          intro hc
          obtain ⟨s, _, hs⟩ :=
            ((cut i p).mem_canonicalContact_piecePath (cut j q) b ω i j r.val).mp hc
          exact (not_le_of_gt (hAllowed.mp h s i j hij)) hs
        simp [OpenArmCutInterval.pairFactor, openArmCanonicalPairWeight, hNo]
      · rw [Set.indicator_of_notMem h]
        symm
        have hBad : ∃ (s : Time) (i j : Fin b.particles),
            i < j ∧ torusDistance b.side (ω s i) (ω s j) ≤ r.val := by
          by_contra hn
          exact h (hAllowed.mpr (fun s i j hij ↦ lt_of_not_ge (fun hs ↦ hn ⟨s, i, j, hij, hs⟩)))
        obtain ⟨s, i, j, hij, hBad⟩ := hBad
        obtain ⟨p, hp, _⟩ := hCover i s
        obtain ⟨q, hq, _⟩ := hCover j s
        have hContact := ((cut i p).mem_canonicalContact_piecePath (cut j q) b ω i j r.val).mpr
          ⟨s, ⟨(cut i p).owned_subset_whole hp, (cut j q).owned_subset_whole hq⟩, hBad⟩
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        refine Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij⟩) ?_
        refine Finset.prod_eq_zero (Finset.mem_univ p) ?_
        refine Finset.prod_eq_zero (Finset.mem_univ q) ?_
        simp [OpenArmCutInterval.pairFactor, openArmCanonicalPairWeight, hContact]

end
end BoseEinstein
