import BoseEinstein.CanonicalColdGramComponentMarginal
import BoseEinstein.CanonicalShortProbePermutationMultiplicity
import BoseEinstein.MarkedSegmentRingStringBound

/-! # Unrooted normalization of the closed components of the cold graph -/

namespace BoseEinstein.MarkedSegment

open MeasureTheory Equiv.Perm
open scoped ENNReal

noncomputable section

/-- The complete matching obtained from a permutation of the marked labels. -/
def permutationRingMatching {ι : Type*} (σ : Equiv.Perm ι) : PartialMatching ι where
  next i := some (σ i)
  unique_prev {_ _ _} h₁ h₂ := σ.injective (Option.some.inj (h₁.trans h₂.symm))

private theorem permutationRingMatching_orbit {ι : Type*} (σ : Equiv.Perm ι) (n : ℕ) (i : ι) :
    (permutationRingMatching σ).orbit n i = some ((σ ^ n) i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [PartialMatching.orbit_succ, ih, PartialMatching.advance_some, pow_succ']
    rfl

private theorem permutationRingMatching_sameComponent {ι : Type*} [Finite ι]
    (σ : Equiv.Perm ι) (i j : ι) :
    (permutationRingMatching σ).SameComponent i j ↔ σ.SameCycle i j := by
  have h (x y : ι) : (permutationRingMatching σ).Reaches x y ↔ σ.SameCycle x y := by
    constructor
    · rintro ⟨n, hn⟩
      rw [permutationRingMatching_orbit, Option.some.injEq] at hn
      exact ⟨(n : ℤ), by simpa only [zpow_natCast] using hn⟩
    · intro hxy
      obtain ⟨n, hn⟩ := hxy.exists_nat_pow_eq
      exact ⟨n, (permutationRingMatching_orbit σ n x).trans (congrArg some hn)⟩
  exact ⟨fun hs ↦ hs.elim (h i j).mp (fun hs' ↦ ((h j i).mp hs').symm),
    fun hs ↦ Or.inl ((h i j).mpr hs)⟩

private theorem canonicalCycleLabels_eq_iff {k : ℕ} (σ : Equiv.Perm (Fin k)) (i j : Fin k) :
    canonicalCycleLabels σ i = canonicalCycleLabels σ j ↔ σ.SameCycle i j := by
  constructor
  · intro hij
    rw [← mem_canonicalCycleLabels, hij]
    exact mem_canonicalCycleLabels.mpr SameCycle.rfl
  · intro hij
    ext v
    simp only [mem_canonicalCycleLabels]
    exact ⟨hij.symm.trans, hij.trans⟩

/-- The quotient components of the total matching are precisely the full
cycle-label sets, including singleton fixed points. -/
def permutationRingComponentsEquiv {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    (permutationRingMatching σ).Components ≃ canonicalShortCycleSets σ k := by
  let M := permutationRingMatching σ
  let f (i : Fin k) : canonicalShortCycleSets σ k :=
    ⟨canonicalCycleLabels σ i, Finset.mem_image.mpr ⟨i,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rootedCycleLength_le σ i⟩, rfl⟩⟩
  let F : M.Components → canonicalShortCycleSets σ k :=
    Quotient.lift f fun i j h ↦ Subtype.ext
      ((canonicalCycleLabels_eq_iff σ i j).mpr ((permutationRingMatching_sameComponent σ i j).mp h))
  refine Equiv.ofBijective F ⟨?_, ?_⟩
  · intro c d
    refine Quotient.inductionOn₂ c d fun i j h ↦ Quotient.sound ?_
    exact (permutationRingMatching_sameComponent σ i j).mpr
      ((canonicalCycleLabels_eq_iff σ i j).mp (congrArg Subtype.val h))
  · rintro ⟨s, hs⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
    exact ⟨M.componentOf i, rfl⟩

private theorem permutationRingMatching_ringLength {k : ℕ} (σ : Equiv.Perm (Fin k))
    (i : Fin k) : ∃ n : ℕ,
      (permutationRingMatching σ).orbit (n + 1) i = some i ∧
      (∀ d, 0 < d → (permutationRingMatching σ).orbit d i = some i → n + 1 ≤ d) ∧
      (canonicalCycleLabels σ i).card = n + 1 := by
  let M := permutationRingMatching σ
  have hReturn : ∃ p, 0 < p ∧ M.orbit p i = some i := by
    rcases M.exists_none_or_return i with hNone | hReturn
    · obtain ⟨p, hp⟩ := hNone
      change (permutationRingMatching σ).orbit p i = none at hp
      rw [permutationRingMatching_orbit] at hp
      cases hp
    · exact hReturn
  obtain ⟨p, hp, hr, hmin, hcard⟩ := M.exists_ring_period_eq_card_component hReturn
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  refine ⟨n, hr, hmin, ?_⟩
  let E : {x // M.SameComponent i x} ≃ canonicalCycleLabels σ i :=
    Equiv.subtypeEquivRight fun x ↦
      (permutationRingMatching_sameComponent σ i x).trans mem_canonicalCycleLabels.symm
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, ← Nat.card_congr E, hcard]

/-- The joint cold Gram integral of a total matching is the product of
diagonal kernel powers at the actual cycle lengths. -/
theorem lintegral_permutationRing_eq_fullCycleType {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] {U : X × X → ℝ≥0∞} (hU : Measurable U)
    {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    (∫⁻ x : Fin k → X, ∏ i, U (x i, x (σ i)) ∂Measure.pi (fun _ : Fin k ↦ μ)) =
      ((canonicalFullCycleType σ).map fun j ↦ ∫⁻ x, kernelPower μ U (j - 1) (x, x) ∂μ).prod := by
  classical
  let M := permutationRingMatching σ
  let := Fintype.ofFinite M.Components
  let E := permutationRingComponentsEquiv σ
  let ν (c : M.Components) := Measure.pi (fun _ : M.ComponentVertices c ↦ μ)
  let a (j : ℕ) := ∫⁻ x, kernelPower μ U (j - 1) (x, x) ∂μ
  have hMass (c : M.Components) : (∫⁻ x, M.componentGramWeight c U x ∂ν c) =
      a (E c).val.card := by
    refine Quotient.inductionOn c ?_
    intro i
    obtain ⟨n, hp, hmin, hc⟩ := permutationRingMatching_ringLength σ i
    change (∫⁻ x, M.componentGramWeight (M.componentOf i) U x ∂ν (M.componentOf i)) =
      a (canonicalCycleLabels σ i).card
    calc
      _ = ((ν (M.componentOf i)).withDensity (M.componentGramWeight (M.componentOf i) U)) Set.univ := by
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      _ = ∫⁻ x, kernelPower μ U n (x, x) ∂μ := M.componentGramWeight_ring_mass μ hU hp hmin
      _ = _ := by simp [hc, a]
  calc
    _ = ∫⁻ x, ∏ i, M.gramEdge U x i ∂Measure.pi (fun _ : Fin k ↦ μ) := rfl
    _ = ∫⁻ z : (∀ c, M.ComponentVertices c → X), ∏ c, M.componentGramWeight c U (z c)
        ∂Measure.pi ν := by
      simpa only [one_mul] using M.lintegral_gramEdge_eq_componentBlocks μ U (fun _ ↦ 1)
    _ = ∏ c, ∫⁻ z, M.componentGramWeight c U z ∂ν c :=
      lintegral_depFintype_prod ν (M.componentGramWeight · U) (fun c ↦ M.measurable_componentGramWeight c hU)
    _ = ∏ c, a (E c).val.card := Finset.prod_congr rfl fun c _ ↦ hMass c
    _ = ∏ c : canonicalShortCycleSets σ k, a c.val.card :=
      E.prod_comp (fun c : canonicalShortCycleSets σ k ↦ a c.val.card)
    _ = _ := by
      simp only [Finset.prod_coe_sort (f := fun c : Finset (Fin k) ↦ a c.card)]
      change ((canonicalShortCycleSets σ k).val.map (a ∘ Finset.card)).prod =
        ((canonicalFullCycleType σ).map a).prod
      rw [canonicalFullCycleType, Multiset.map_map]

/-- Each realized cycle type contributes exactly one inverse unrooted
denominator to the normalized sum of any weight depending on that type. -/
theorem sum_permutationRing_fiber_div_factorial {k : ℕ} (σ : Equiv.Perm (Fin k))
    (A : Multiset ℕ → ℝ≥0∞) :
    (∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin k) ↦ canonicalFullCycleType τ = canonicalFullCycleType σ),
      A (canonicalFullCycleType τ)) / (k.factorial : ℝ≥0∞) =
      A (canonicalFullCycleType σ) / (canonicalCycleTypeDenominator (canonicalFullCycleType σ) : ℝ≥0∞) := by
  let S := Finset.univ.filter (fun τ : Equiv.Perm (Fin k) ↦ canonicalFullCycleType τ = canonicalFullCycleType σ)
  let D := canonicalCycleTypeDenominator (canonicalFullCycleType σ)
  let w := A (canonicalFullCycleType σ)
  have hCard : (S.card : ℝ≥0∞) * (D : ℝ≥0∞) = k.factorial := by
    exact_mod_cast card_canonicalFullCycleType_mul_denominator σ
  have hS : (S.card : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩ : 0 < S.card).ne'
  have hSum : (∑ τ ∈ S, A (canonicalFullCycleType τ)) = (S.card : ℝ≥0∞) * w := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl (fun τ hτ ↦ congrArg A (Finset.mem_filter.mp hτ).2)
  change (∑ τ ∈ S, A (canonicalFullCycleType τ)) / (k.factorial : ℝ≥0∞) = w / (D : ℝ≥0∞)
  rw [hSum, ← hCard, div_eq_mul_inv, ENNReal.mul_inv (.inl hS) (.inl (ENNReal.natCast_ne_top _))]
  calc
    _ = ((S.card : ℝ≥0∞) * (S.card : ℝ≥0∞)⁻¹) * (w * (D : ℝ≥0∞)⁻¹) := by ac_rfl
    _ = _ := by rw [ENNReal.mul_inv_cancel hS (ENNReal.natCast_ne_top _), one_mul, div_eq_mul_inv]

/-- The ring lengths of a complete matching partition the marked degree. -/
def permutationRingPartition {k : ℕ} (σ : Equiv.Perm (Fin k)) : Nat.Partition k where
  parts := canonicalFullCycleType σ
  parts_pos := by
    intro j hj
    rw [canonicalFullCycleType_eq, Multiset.mem_add] at hj
    rcases hj with hj | hj
    · simpa only [Multiset.eq_of_mem_replicate hj] using Nat.zero_lt_one
    · exact Nat.zero_lt_two.trans_le (two_le_of_mem_cycleType hj)
  parts_sum := canonicalFullCycleType_sum σ

theorem permutationRingPartition_surjective (k : ℕ) :
    Function.Surjective (permutationRingPartition (k := k)) := by
  intro p
  let ν := p.parts.filter (fun j ↦ 2 ≤ j)
  have hSplit : Multiset.replicate (p.parts.count 1) 1 + ν = p.parts := by
    have hFilter : p.parts.filter (fun j ↦ ¬ 2 ≤ j) = p.parts.filter (· = 1) := by
      apply Multiset.filter_congr
      intro j hj
      have hPos := p.parts_pos hj
      omega
    rw [← Multiset.filter_eq', ← hFilter, add_comm]
    exact Multiset.filter_add_not _ _
  have hSum : p.parts.count 1 + ν.sum = k := by
    simpa only [Multiset.sum_add, Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id, mul_one] using
      (congrArg Multiset.sum hSplit).trans p.parts_sum
  obtain ⟨σ, hσ⟩ := (exists_with_cycleType_iff (Fin k) (m := ν)).mpr
    ⟨by rw [Fintype.card_fin]; omega, fun _ hj ↦ (Multiset.mem_filter.mp hj).2⟩
  refine ⟨σ, Nat.Partition.ext ?_⟩
  change canonicalFullCycleType σ = p.parts
  rw [canonicalFullCycleType_eq, hσ, show k - ν.sum = p.parts.count 1 by omega, hSplit]

/-- Dividing the complete matching sum by the ordered-mark factorial gives
one term per partition, with the product of the unrooted ring weights. -/
theorem sum_permutationRing_div_factorial_eq_partitions {k : ℕ} (A : Multiset ℕ → ℝ≥0∞) :
    (∑ σ : Equiv.Perm (Fin k), A (canonicalFullCycleType σ)) / (k.factorial : ℝ≥0∞) =
      ∑ p : Nat.Partition k, A p.parts / (canonicalCycleTypeDenominator p.parts : ℝ≥0∞) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := permutationRingPartition)
    (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _) (fun σ ↦ A (canonicalFullCycleType σ))]
  simp only [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p _
  obtain ⟨σ, rfl⟩ := permutationRingPartition_surjective k p
  have hFilter :
      (Finset.univ.filter (fun τ : Equiv.Perm (Fin k) ↦ permutationRingPartition τ = permutationRingPartition σ)) =
        Finset.univ.filter (fun τ : Equiv.Perm (Fin k) ↦ canonicalFullCycleType τ = canonicalFullCycleType σ) := by
    ext τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.Partition.ext_iff, permutationRingPartition]
  rw [hFilter]
  simpa only [div_eq_mul_inv, Finset.sum_mul, permutationRingPartition] using
    sum_permutationRing_fiber_div_factorial σ A

private theorem unrootedRingWeight_eq_prod (ν : Multiset ℕ) (A : ℕ → ℝ≥0∞) :
    (ν.map A).prod / (canonicalCycleTypeDenominator ν : ℝ≥0∞) =
      ∏ j ∈ ν.toFinset, (A j / (j : ℝ≥0∞)) ^ ν.count j / ((ν.count j).factorial : ℝ≥0∞) := by
  rw [canonicalCycleTypeDenominator, Finset.prod_multiset_map_count, Finset.prod_multiset_count,
    Nat.cast_mul, Nat.cast_prod, Nat.cast_prod, ← Finset.prod_mul_distrib]
  simp only [Nat.cast_pow]
  rw [← ENNReal.prod_div_distrib (fun i _ j _ _ ↦ Or.inr
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top j)) (ENNReal.natCast_ne_top _)))]
  apply Finset.prod_congr rfl
  intro j _
  have hj : (j : ℝ≥0∞) ^ ν.count j ≠ ∞ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
  rw [div_eq_mul_inv, ENNReal.mul_inv (.inr (ENNReal.natCast_ne_top _)) (.inl hj),
    ← mul_assoc, ENNReal.inv_pow, ← mul_pow]
  rfl

/-- The all-degree physical closed-component coefficient, with one
cyclic divisor per ring and one multiplicity factorial per length. -/
theorem sum_lintegral_permutationRing_div_factorial {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] {U : X × X → ℝ≥0∞} (hU : Measurable U) (k : ℕ) :
    (∑ σ : Equiv.Perm (Fin k),
      ∫⁻ x : Fin k → X, ∏ i, U (x i, x (σ i)) ∂Measure.pi (fun _ : Fin k ↦ μ)) /
        (k.factorial : ℝ≥0∞) =
      ∑ p : Nat.Partition k, ∏ j ∈ p.parts.toFinset,
        segmentRingActivity μ U (j - 1) ^ p.parts.count j / ((p.parts.count j).factorial : ℝ≥0∞) := by
  simp_rw [lintegral_permutationRing_eq_fullCycleType μ hU]
  rw [sum_permutationRing_div_factorial_eq_partitions
    (fun ν ↦ (ν.map fun j ↦ ∫⁻ x, kernelPower μ U (j - 1) (x, x) ∂μ).prod)]
  apply Finset.sum_congr rfl
  intro p _
  rw [unrootedRingWeight_eq_prod]
  apply Finset.prod_congr rfl
  intro j hj
  have hPos := p.parts_pos (Multiset.mem_toFinset.mp hj)
  rw [segmentRingActivity, Nat.sub_add_cancel (show 1 ≤ j by omega)]

/-- Renaming the closed labels preserves the whole ring integral. -/
theorem lintegral_permutationRing_relabel {ι κ X : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (U : X × X → ℝ≥0∞) (e : ι ≃ κ) (σ : Equiv.Perm ι) :
    (∫⁻ x : κ → X, ∏ i, U (x i, x ((e.permCongr σ) i)) ∂Measure.pi (fun _ : κ ↦ μ)) =
      ∫⁻ x : ι → X, ∏ i, U (x i, x (σ i)) ∂Measure.pi (fun _ : ι ↦ μ) := by
  let E := MeasurableEquiv.piCongrLeft (fun _ : κ ↦ X) e
  have hE := measurePreserving_piCongrLeft (fun _ : κ ↦ μ) e
  let F (x : κ → X) := ∏ i, U (x i, x (e.permCongr σ i))
  change (∫⁻ x, F x ∂Measure.pi (fun _ : κ ↦ μ)) = _
  rw [← hE.lintegral_comp_emb E.measurableEmbedding F]
  apply lintegral_congr
  intro x
  unfold F
  rw [← e.prod_comp]
  simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply,
    MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]

/-- The closed-label sum works on the actual finite subset of marked
vertices, with its own factorial. -/
theorem sum_lintegral_permutationRing_div_factorial_fintype {ι X : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] {U : X × X → ℝ≥0∞} (hU : Measurable U) :
    (∑ σ : Equiv.Perm ι,
      ∫⁻ x : ι → X, ∏ i, U (x i, x (σ i)) ∂Measure.pi (fun _ : ι ↦ μ)) /
        ((Fintype.card ι).factorial : ℝ≥0∞) =
      ∑ p : Nat.Partition (Fintype.card ι), ∏ j ∈ p.parts.toFinset,
        segmentRingActivity μ U (j - 1) ^ p.parts.count j / ((p.parts.count j).factorial : ℝ≥0∞) := by
  classical
  let e := (Fintype.equivFin ι).symm
  rw [← e.permCongr.sum_comp (fun σ : Equiv.Perm ι ↦ ∫⁻ x : ι → X,
    ∏ i, U (x i, x (σ i)) ∂Measure.pi (fun _ : ι ↦ μ))]
  simp_rw [lintegral_permutationRing_relabel μ U e]
  exact sum_lintegral_permutationRing_div_factorial μ hU (Fintype.card ι)

private theorem ringPartition_count_le {d : ℕ} (p : Nat.Partition d) (j : ℕ) :
    p.parts.count j ≤ d := by
  have hSum : (∑ l ∈ p.parts.toFinset, p.parts.count l * l) = d := by
    calc
      _ = (p.parts.map id).sum := by
        simpa using (Finset.sum_multiset_map_count p.parts (id : ℕ → ℕ)).symm
      _ = d := by simpa using p.parts_sum
  calc
    _ ≤ p.parts.card := Multiset.count_le_card _ _
    _ = ∑ l ∈ p.parts.toFinset, p.parts.count l := (Multiset.toFinset_sum_count_eq _).symm
    _ ≤ ∑ l ∈ p.parts.toFinset, p.parts.count l * l := Finset.sum_le_sum fun l hl ↦ by
      have h : 1 ≤ l := p.parts_pos (Multiset.mem_toFinset.mp hl)
      simpa only [mul_one] using Nat.mul_le_mul_left (p.parts.count l) h
    _ = d := hSum

private def ringPartitionProfile (N : ℕ) {d : ℕ} (hd : d ≤ N) (p : Nat.Partition d) :
    Fin N → Fin (N + 1) := fun j ↦
  ⟨p.parts.count (j.val + 1), Nat.lt_succ_of_le ((ringPartition_count_le p _).trans hd)⟩

private theorem ringPartitionProfile_eq_parts {N d e : ℕ} (hd : d ≤ N) (he : e ≤ N)
    {p : Nat.Partition d} {q : Nat.Partition e}
    (h : ringPartitionProfile N hd p = ringPartitionProfile N he q) : p.parts = q.parts := by
  apply Multiset.ext.mpr
  intro j
  by_cases hj : 0 < j ∧ j ≤ N
  · let i : Fin N := ⟨j - 1, by omega⟩
    have hi : i.val + 1 = j := by dsimp [i]; omega
    simpa only [ringPartitionProfile, hi] using congrArg (fun f ↦ (f i).val) h
  · have hD (l : ℕ) (hl : l ≤ N) (r : Nat.Partition l) : j ∉ r.parts :=
      fun hm ↦ hj ⟨r.parts_pos hm, (r.le_of_mem_parts hm).trans hl⟩
    rw [Multiset.count_eq_zero_of_notMem (hD d hd p), Multiset.count_eq_zero_of_notMem (hD e he q)]

private theorem ringPartitionWeight_eq_profile {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (U : X × X → ℝ≥0∞) {N d : ℕ} (hd : d ≤ N) (p : Nat.Partition d) :
    (∏ j ∈ p.parts.toFinset,
      segmentRingActivity μ U (j - 1) ^ p.parts.count j / ((p.parts.count j).factorial : ℝ≥0∞)) =
      segmentRingProfileWeight μ U (ringPartitionProfile N hd p) := by
  let f (i : Fin N) := i.val + 1
  let C := Finset.univ.image f
  have hf : Function.Injective f := fun i j h ↦ Fin.ext (Nat.add_right_cancel h)
  have hSubset : p.parts.toFinset ⊆ C := by
    intro j hj
    have hm := Multiset.mem_toFinset.mp hj
    have hp := p.parts_pos hm
    have hle := (p.le_of_mem_parts hm).trans hd
    refine Finset.mem_image.mpr ⟨⟨j - 1, by omega⟩, Finset.mem_univ _, ?_⟩
    exact Nat.sub_add_cancel hp
  calc
    _ = ∏ j ∈ C, segmentRingActivity μ U (j - 1) ^ p.parts.count j /
        ((p.parts.count j).factorial : ℝ≥0∞) :=
      Finset.prod_subset hSubset (fun j _ hj ↦ by
        rw [Multiset.count_eq_zero_of_notMem (fun h ↦ hj (Multiset.mem_toFinset.mpr h))]
        simp)
    _ = _ := by
      rw [Finset.prod_image hf.injOn]
      simp [f, segmentRingProfileWeight, ringPartitionProfile]

/-- Summing the actual normalized ring coefficients over all closed
degrees up to a fixed cutoff gives the ring exponential bound. -/
theorem sum_lintegral_permutationRing_div_factorial_le_exp {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] {U : X × X → ℝ≥0∞} (hU : Measurable U) (N : ℕ)
    {R : ℝ} (hR₀ : 0 ≤ R) (hR : (∑' j : ℕ, segmentRingActivity μ U j) ≤ ENNReal.ofReal R) :
    (∑ d ∈ Finset.range (N + 1), (∑ σ : Equiv.Perm (Fin d),
      ∫⁻ x : Fin d → X, ∏ i, U (x i, x (σ i)) ∂Measure.pi (fun _ : Fin d ↦ μ)) /
        (d.factorial : ℝ≥0∞)) ≤ ENNReal.ofReal (Real.exp R) := by
  classical
  let f : (Σ d : Fin (N + 1), Nat.Partition d.val) ↪ (Fin N → Fin (N + 1)) :=
    ⟨fun p ↦ ringPartitionProfile N (Nat.lt_succ_iff.mp p.1.isLt) p.2, by
      rintro ⟨d, p⟩ ⟨e, q⟩ h
      have hEq := ringPartitionProfile_eq_parts (Nat.lt_succ_iff.mp d.isLt) (Nat.lt_succ_iff.mp e.isLt) h
      have hDE : d = e := Fin.ext (p.parts_sum.symm.trans ((congrArg Multiset.sum hEq).trans q.parts_sum))
      subst e
      exact congrArg (Sigma.mk d) (Nat.Partition.ext hEq)⟩
  let S := Finset.univ.map f
  have hSum : (∑ j : Fin N, segmentRingActivity μ U j.val) ≤ ENNReal.ofReal R := by
    rw [Fin.sum_univ_eq_sum_range]
    exact (ENNReal.sum_le_tsum _).trans hR
  have hFinite (j : Fin N) : segmentRingActivity μ U j.val ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((ENNReal.le_tsum j.val).trans hR)
  calc
    _ = ∑ d : Fin (N + 1), ∑ p : Nat.Partition d.val,
        segmentRingProfileWeight μ U (ringPartitionProfile N (Nat.lt_succ_iff.mp d.isLt) p) := by
      simp_rw [sum_lintegral_permutationRing_div_factorial μ hU, ← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro d _
      exact Finset.sum_congr rfl (fun p _ ↦ ringPartitionWeight_eq_profile μ U _ p)
    _ = ∑ p ∈ S, segmentRingProfileWeight μ U p := by
      rw [show S = Finset.univ.map f from rfl, Finset.sum_map, Fintype.sum_sigma]
      rfl
    _ ≤ ENNReal.ofReal (Real.exp (∑ j : Fin N, (segmentRingActivity μ U j.val).toReal)) :=
      shortCycleFactorialProfileSum_le_exp_ennreal S (fun j : Fin N ↦ segmentRingActivity μ U j.val) hFinite
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr _)
      rw [← ENNReal.toReal_sum (fun j _ ↦ hFinite j)]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hSum).trans_eq (ENNReal.toReal_ofReal hR₀)

end
end BoseEinstein.MarkedSegment
