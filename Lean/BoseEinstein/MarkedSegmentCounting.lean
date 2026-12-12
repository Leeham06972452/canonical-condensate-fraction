import Mathlib.GroupTheory.Perm.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Data.Finset.Powerset

/-!
# Disjoint segments centered at eligible marks

The phase-zero vertices are indexed by a finite permutation. Independent
Bernoulli marks are sampled after the permutation and the paths are fixed.
An eligible mark excludes all other marks at directed distance at most the
segment length, including a return to itself on a short cycle.
-/

namespace BoseEinstein.MarkedSegment

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

variable {ι : Type*}

/-- Eligibility on a permutation cycle in the bounded inverse-temperature
construction. The same exclusion rule applies in both directions. -/
def Eligible (σ : Equiv.Perm ι) (periods : ℕ) (mark : ι → Bool) (x : ι) : Prop :=
  mark x = true ∧ ∀ j : ℕ, 0 < j → j ≤ periods →
    mark ((σ ^ j) x) = false ∧ mark ((σ⁻¹ ^ j) x) = false

/-- When the window is viewed at a cut phase, its leg labels are the
consecutive orbit labels translated back by the common cut offset. For
odd period count `P`, `offset = (P + 1) / 2` gives the centered
phase-half-period segment when cut labels are taken from the preceding
phase-zero vertex. -/
def orbitWindow [DecidableEq ι] (σ : Equiv.Perm ι)
    (offset length : ℕ) (x : ι) : Finset ι :=
  (Finset.range length).image fun i ↦ (σ⁻¹ ^ offset) ((σ ^ i) x)

private theorem eq_of_ordered_window_eq {σ : Equiv.Perm ι} {periods : ℕ}
    {mark : ι → Bool} {x y : ι} {i j : ℕ}
    (hx : Eligible σ periods mark x) (hy : Eligible σ periods mark y)
    (hij : i ≤ j) (hj : j ≤ periods) (h : (σ ^ i) x = (σ ^ j) y) :
    x = y ∧ i = j := by
  have he : x = (σ ^ (j - i)) y := by
    apply (σ ^ i).injective
    rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hij]
    exact h
  have heq : i = j := by
    by_contra hne
    have hh : 0 < j - i := Nat.sub_pos_of_lt (lt_of_le_of_ne hij hne)
    have hfalse := (hy.2 (j - i) hh ((Nat.sub_le _ _).trans hj)).1
    rw [← he, hx.1] at hfalse
    contradiction
  exact ⟨by simpa [heq] using he, heq⟩

/-- Two eligible windows with the same cut offset do not meet at any
leg or cut vertex. The inclusive bound `≤ periods` also covers the
terminal cut vertex. -/
theorem eq_of_eligible_window_eq {σ : Equiv.Perm ι} {periods : ℕ}
    {mark : ι → Bool} {x y : ι} {i j offset : ℕ}
    (hx : Eligible σ periods mark x) (hy : Eligible σ periods mark y)
    (hi : i ≤ periods) (hj : j ≤ periods)
    (h : (σ⁻¹ ^ offset) ((σ ^ i) x) = (σ⁻¹ ^ offset) ((σ ^ j) y)) :
    x = y ∧ i = j := by
  have he := (σ⁻¹ ^ offset).injective h
  obtain hij | hji := le_total i j
  · exact eq_of_ordered_window_eq hx hy hij hj he
  · obtain ⟨hexy, heij⟩ := eq_of_ordered_window_eq hy hx hji hi he.symm
    exact ⟨hexy.symm, heij.symm⟩

/-- An eligible segment contains exactly the prescribed number of
distinct legs. With `length = periods + 1` this also counts the two
anchors and intervening cut vertices. -/
theorem card_orbitWindow_of_eligible [DecidableEq ι]
    {σ : Equiv.Perm ι} {periods offset length : ℕ}
    {mark : ι → Bool} {x : ι} (hx : Eligible σ periods mark x)
    (hlength : length ≤ periods + 1) :
    (orbitWindow σ offset length x).card = length := by
  rw [orbitWindow, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj he
  have hi' := Finset.mem_range.mp hi
  have hj' := Finset.mem_range.mp hj
  exact (eq_of_eligible_window_eq hx hx (by omega) (by omega) he).2

/-- Distinct eligible segments have disjoint sets of legs. The same
statement with `length = periods + 1` makes their cut vertices
disjoint as well. -/
theorem disjoint_orbitWindow_of_eligible [DecidableEq ι]
    {σ : Equiv.Perm ι} {periods offset length : ℕ}
    {mark : ι → Bool} {x y : ι} (hx : Eligible σ periods mark x)
    (hy : Eligible σ periods mark y) (hxy : x ≠ y)
    (hlength : length ≤ periods + 1) :
    Disjoint (orbitWindow σ offset length x) (orbitWindow σ offset length y) := by
  rw [Finset.disjoint_left]
  intro z hzx hzy
  obtain ⟨i, hi, hix⟩ := Finset.mem_image.mp hzx
  obtain ⟨j, hj, hjy⟩ := Finset.mem_image.mp hzy
  have hi' := Finset.mem_range.mp hi
  have hj' := Finset.mem_range.mp hj
  exact hxy (eq_of_eligible_window_eq hx hy (by omega) (by omega)
    (hix.trans hjy.symm)).1

noncomputable section

variable [Fintype ι]

/-- Independent Bernoulli marks at all vertices. -/
def markLaw (α : Set.Icc (0 : ℝ) 1) : Measure (ι → Bool) :=
  Measure.pi fun _ : ι ↦ bernoulliMeasure true false α

/-- The probability of prescribing a mark pattern on a finite set
is the product of the prescribed one-coordinate probabilities. -/
theorem markLaw_pattern (α : Set.Icc (0 : ℝ) 1) (s : Finset ι) (pattern : ι → Bool) :
    markLaw α {m | ∀ x ∈ s, m x = pattern x} =
      ∏ x ∈ s, if pattern x then (unitInterval.toNNReal α : ℝ≥0∞)
        else (unitInterval.toNNReal (unitInterval.symm α) : ℝ≥0∞) := by
  classical
  have hset : {m : ι → Bool | ∀ x ∈ s, m x = pattern x} =
      (s : Set ι).pi (fun x ↦ ({pattern x} : Set Bool)) := by
    ext m
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Set.mem_singleton_iff]
  rw [hset, markLaw, Measure.pi_pi_finset]
  apply Finset.prod_congr rfl
  intro x _
  cases h : pattern x
  · simpa only [h, Bool.false_eq_true, ite_false] using
      bernoulliMeasure_apply_of_notMem_of_mem α (measurableSet_singleton false)
        (by simp : true ∉ ({false} : Set Bool)) (Set.mem_singleton false)
  · simpa only [h, ite_true] using
      bernoulliMeasure_apply_of_mem_of_notMem α (measurableSet_singleton true)
        (Set.mem_singleton true) (by simp : false ∉ ({true} : Set Bool))

/-- Prescribing marks at a fixed collection of centers costs one
Bernoulli factor per center. All other marks are unrestricted. -/
theorem markLaw_all_marked (α : Set.Icc (0 : ℝ) 1) (s : Finset ι) :
    markLaw α {m | ∀ x ∈ s, m x = true} =
      (unitInterval.toNNReal α : ℝ≥0∞) ^ s.card := by
  simpa using markLaw_pattern α s (fun _ ↦ true)

variable [DecidableEq ι]

/-- Exactly one prescribed vertex is marked within an enlarged block.
This event gives eligibility when the block contains the whole
exclusion window and the cycle has no short return. -/
theorem markLaw_single_mark (α : Set.Icc (0 : ℝ) 1) {s : Finset ι} {x : ι} (hx : x ∈ s) :
    markLaw α {m | m x = true ∧ ∀ y ∈ s.erase x, m y = false} =
      (unitInterval.toNNReal α : ℝ≥0∞) *
        (unitInterval.toNNReal (unitInterval.symm α) : ℝ≥0∞) ^ (s.card - 1) := by
  classical
  have hset : {m : ι → Bool | m x = true ∧ ∀ y ∈ s.erase x, m y = false} =
      {m | ∀ y ∈ s, m y = decide (y = x)} := by
    ext m
    constructor
    · rintro ⟨hm, hfalse⟩ y hy
      by_cases h : y = x
      · simpa [h] using hm
      · simpa [h] using hfalse y (Finset.mem_erase.mpr ⟨h, hy⟩)
    · intro hm
      refine ⟨by simpa using hm x hx, ?_⟩
      intro y hy
      have ⟨hne, hys⟩ := Finset.mem_erase.mp hy
      simpa [hne] using hm y hys
  rw [hset, markLaw_pattern, ← Finset.mul_prod_erase _ _ hx]
  simp only [decide_true, ite_true]
  congr 1
  calc
    _ = ∏ _y ∈ s.erase x, (unitInterval.toNNReal (unitInterval.symm α) : ℝ≥0∞) := by
      apply Finset.prod_congr rfl
      intro y hy
      simp [(Finset.mem_erase.mp hy).1]
    _ = _ := by simp [Finset.card_erase_of_mem hx]

/-- A block succeeds when its sole mark lies among the indicated
vertices. The success probability is the number of indicated
vertices times the probability of each disjoint one-mark pattern. -/
theorem markLaw_one_indicated_mark (α : Set.Icc (0 : ℝ) 1) {s t : Finset ι} (ht : t ⊆ s) :
    markLaw α {m | ∃ x ∈ t, m x = true ∧ ∀ y ∈ s.erase x, m y = false} =
      (t.card : ℝ≥0∞) * ((unitInterval.toNNReal α : ℝ≥0∞) *
        (unitInterval.toNNReal (unitInterval.symm α) : ℝ≥0∞) ^ (s.card - 1)) := by
  classical
  let E (x : ι) : Set (ι → Bool) := {m | m x = true ∧ ∀ y ∈ s.erase x, m y = false}
  have hdis : (t : Set ι).PairwiseDisjoint E := by
    intro x hx y hy hxy
    apply Set.disjoint_left.mpr
    intro m hmx hmy
    have hy' : y ∈ s.erase x := Finset.mem_erase.mpr ⟨Ne.symm hxy, ht hy⟩
    have hyFalse : m y = false := hmx.2 y hy'
    have hyTrue : m y = true := hmy.1
    rw [hyTrue] at hyFalse
    contradiction
  have hset : {m : ι → Bool | ∃ x ∈ t, m x = true ∧ ∀ y ∈ s.erase x, m y = false} =
      ⋃ x ∈ t, E x := by
    ext m
    constructor
    · rintro ⟨x, hx, hm⟩
      exact Set.mem_iUnion₂.mpr ⟨x, hx, hm⟩
    · intro hm
      obtain ⟨x, hx, hm⟩ := Set.mem_iUnion₂.mp hm
      exact ⟨x, hx, hm⟩
  rw [hset, measure_biUnion_finset hdis (fun x _ ↦ (Set.toFinite (E x)).measurableSet)]
  calc
    _ = ∑ _x ∈ t, ((unitInterval.toNNReal α : ℝ≥0∞) *
        (unitInterval.toNNReal (unitInterval.symm α) : ℝ≥0∞) ^ (s.card - 1)) := by
      apply Finset.sum_congr rfl
      intro x hx
      exact markLaw_single_mark α (ht hx)
    _ = _ := by simp [nsmul_eq_mul]

omit [Fintype ι] in
/-- If the entire exclusion window lies in an enlarged block, the
single-mark event for that block guarantees eligibility. The
inequalities exclude short forward and backward returns. -/
theorem eligible_of_single_mark {σ : Equiv.Perm ι} {periods : ℕ} {m : ι → Bool}
    {s : Finset ι} {x : ι} (hx : m x = true)
    (hfalse : ∀ y ∈ s.erase x, m y = false)
    (hwindow : ∀ j : ℕ, 0 < j → j ≤ periods →
      (σ ^ j) x ∈ s.erase x ∧ (σ⁻¹ ^ j) x ∈ s.erase x) :
    Eligible σ periods m x :=
  ⟨hx, fun j hj₁ hj₂ ↦
    ⟨hfalse _ (hwindow j hj₁ hj₂).1, hfalse _ (hwindow j hj₁ hj₂).2⟩⟩

/-- An unordered collection of candidate centers is admissible when
their segment leg sets are pairwise disjoint. Its centers can encode
further conditions fixed by the paths, such as lying in a tested cube
and having large segment diameter. -/
def admissibleCollections (σ : Equiv.Perm ι) (periods offset : ℕ)
    (candidates : Finset ι) (k : ℕ) : Finset (Finset ι) := by
  classical
  exact (candidates.powersetCard k).filter fun s ↦
    (s : Set ι).PairwiseDisjoint (orbitWindow σ offset periods)

/-- The candidate centers whose marks are eligible. -/
def eligibleCenters (σ : Equiv.Perm ι) (periods : ℕ)
    (candidates : Finset ι) (m : ι → Bool) : Finset ι := by
  classical
  exact candidates.filter (Eligible σ periods m)

omit [Fintype ι] [DecidableEq ι] in
@[simp]
theorem mem_eligibleCenters {σ : Equiv.Perm ι} {periods : ℕ} {candidates : Finset ι}
    {m : ι → Bool} {x : ι} :
    x ∈ eligibleCenters σ periods candidates m ↔ x ∈ candidates ∧ Eligible σ periods m x := by
  classical
  simp [eligibleCenters]

/-- If at least `k` candidate centers are eligible, one admissible
unordered `k`-collection has all its centers marked. In the resulting
union bound, the eligibility conditions beyond marking can be dropped. -/
theorem markLaw_manyEligible_le (α : Set.Icc (0 : ℝ) 1) (σ : Equiv.Perm ι)
    (periods offset : ℕ) (candidates : Finset ι) (k : ℕ) :
    markLaw α {m | k ≤ (eligibleCenters σ periods candidates m).card} ≤
      ∑ s ∈ admissibleCollections σ periods offset candidates k,
        ∏ _x ∈ s, (unitInterval.toNNReal α : ℝ≥0∞) := by
  classical
  let A := admissibleCollections σ periods offset candidates k
  let E (s : Finset ι) : Set (ι → Bool) := {m | ∀ x ∈ s, m x = true}
  have hcover : {m | k ≤ (eligibleCenters σ periods candidates m).card}
      ⊆ ⋃ s ∈ A, E s := by
    intro m hm
    obtain ⟨s, hss, hsk⟩ := Finset.exists_subset_card_eq
      (show k ≤ (eligibleCenters σ periods candidates m).card from hm)
    have hsc : s ⊆ candidates := fun _ hx ↦ (mem_eligibleCenters.mp (hss hx)).1
    have hElig (x : ι) (hx : x ∈ s) : Eligible σ periods m x :=
      (mem_eligibleCenters.mp (hss hx)).2
    have hs : s ∈ A := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hsc, hsk⟩, ?_⟩
      intro x hx y hy hxy
      exact disjoint_orbitWindow_of_eligible (hElig x hx) (hElig y hy) hxy
        (Nat.le_succ periods)
    exact Set.mem_iUnion₂.mpr ⟨s, hs, fun x hx ↦ (hElig x hx).1⟩
  calc
    _ ≤ markLaw α (⋃ s ∈ A, E s) := measure_mono hcover
    _ ≤ ∑ s ∈ A, markLaw α (E s) := measure_biUnion_finset_le A E
    _ = _ := by simp [A, E, markLaw_all_marked]

/-- Averaging the conditional mark bound over the paths gives the
weighted factorial moment used to control the number of large-diameter
eligible segments. The permutation and candidate set may both depend
on the unmarked path configuration. -/
theorem lintegral_markLaw_manyEligible_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (α : Set.Icc (0 : ℝ) 1) (σ : Ω → Equiv.Perm ι)
    (periods offset : ℕ) (candidates : Ω → Finset ι) (k : ℕ) :
    (∫⁻ ω, markLaw α {m | k ≤ (eligibleCenters (σ ω) periods (candidates ω) m).card} ∂μ) ≤
      ∫⁻ ω, ∑ s ∈ admissibleCollections (σ ω) periods offset (candidates ω) k,
        ∏ _x ∈ s, (unitInterval.toNNReal α : ℝ≥0∞) ∂μ :=
  lintegral_mono fun ω ↦ markLaw_manyEligible_le α (σ ω) periods offset (candidates ω) k

/-- The same factorial-moment bound for the joint law of paths and
independent auxiliary marks. -/
theorem prod_markLaw_manyEligible_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (α : Set.Icc (0 : ℝ) 1) (σ : Ω → Equiv.Perm ι)
    (periods offset : ℕ) (candidates : Ω → Finset ι) (k : ℕ)
    (hEvent : MeasurableSet {om : Ω × (ι → Bool) |
      k ≤ (eligibleCenters (σ om.1) periods (candidates om.1) om.2).card}) :
    (μ.prod (markLaw α)) {om | k ≤ (eligibleCenters (σ om.1) periods
      (candidates om.1) om.2).card} ≤
      ∫⁻ ω, ∑ s ∈ admissibleCollections (σ ω) periods offset (candidates ω) k,
        ∏ _x ∈ s, (unitInterval.toNNReal α : ℝ≥0∞) ∂μ := by
  let : IsProbabilityMeasure (markLaw (ι := ι) α) := by
    unfold markLaw
    infer_instance
  rw [Measure.prod_apply hEvent]
  exact lintegral_markLaw_manyEligible_le μ α σ periods offset candidates k

end
end BoseEinstein.MarkedSegment
