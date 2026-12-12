import BoseEinstein.CanonicalExchangeWeightedOccupancy
import BoseEinstein.SparseFieldTiltedStationarity
import BoseEinstein.StaticProbeSubperiodRoot

/-! # Anchor filtering for sparse FK root replanting -/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener OpenArmFreezeContext
open scoped Classical

noncomputable section

variable {ι X C D : Type*} [Fintype ι] [Fintype C] [Fintype D]

/-- A cut particle passes when its unit cells are below the cap and every
other particle on that cut is outside the forbidden neighborhood. -/
def sparseProbeAnchorPass (cell : C → Set X) (near : Set (X × X)) (M : ℕ)
    (z : ι → X) (j : ι) : Prop :=
  (∀ c, z j ∈ cell c → localNumber (cell c) z ≤ M) ∧
    ∀ k, k ≠ j → (z j, z k) ∉ near

/-- Keep the retained roots whose two anchors both pass. The permutations
map root labels to the physical particle labels on their respective cuts. -/
def sparseProbeGoodRoots (R : Finset ι) (cut : Fin 2 → ι → X)
    (label : Fin 2 → Equiv.Perm ι) (cell : C → Set X) (near : Set (X × X)) (M : ℕ) :
    Finset ι := by
  classical
  exact R.filter (fun i ↦ ∀ d, sparseProbeAnchorPass cell near M (cut d) (label d i))

omit [Fintype C] in
@[simp] theorem mem_sparseProbeGoodRoots {R : Finset ι} {cut : Fin 2 → ι → X}
    {label : Fin 2 → Equiv.Perm ι} {cell : C → Set X} {near : Set (X × X)} {M : ℕ}
    {i : ι} : i ∈ sparseProbeGoodRoots R cut label cell near M ↔
      i ∈ R ∧ ∀ d, sparseProbeAnchorPass cell near M (cut d) (label d i) := by
  classical
  simp [sparseProbeGoodRoots]

omit [Fintype C] in
/-- Surviving roots send at most `M` anchors to any one unit cell on a given
cut, by injectivity of the root-to-anchor labeling. -/
theorem card_sparseProbeGoodRoots_anchorCell_le (R : Finset ι) (cut : Fin 2 → ι → X)
    (label : Fin 2 → Equiv.Perm ι) (cell : C → Set X) (near : Set (X × X)) (M : ℕ)
    (d : Fin 2) (c : C) :
    ((sparseProbeGoodRoots R cut label cell near M).filter
      (fun i ↦ cut d (label d i) ∈ cell c)).card ≤ M := by
  classical
  let A := (sparseProbeGoodRoots R cut label cell near M).filter
    (fun i ↦ cut d (label d i) ∈ cell c)
  change A.card ≤ M
  obtain hA | hA := A.eq_empty_or_nonempty
  · simp [hA]
  obtain ⟨i, hi⟩ := hA
  have hi' := Finset.mem_filter.mp hi
  have hCount := ((mem_sparseProbeGoodRoots.mp hi'.1).2 d).1 c hi'.2
  exact (Finset.card_le_card_of_injOn (label d)
    (fun j hj ↦ (mem_localCellLabels _ _ _).2 (Finset.mem_filter.mp hj).2)
    (label d).injective.injOn).trans hCount

/-- The number of roots lost to the two tests is bounded by the summed
congested-cell populations and the summed multiply occupied fine-cell populations.
The shifted fine cells need only cover close pairs involving retained anchors. -/
theorem card_sparseProbeGoodRoots_add_loss_ge (R : Finset ι) (cut : Fin 2 → ι → X)
    (label : Fin 2 → Equiv.Perm ι) (cell : C → Set X) (fine : D → Set X)
    (near : Set (X × X)) (M : ℕ)
    (hCover : ∀ d i, i ∈ R → ∀ k, k ≠ label d i → (cut d (label d i), cut d k) ∈ near →
      ∃ a, cut d (label d i) ∈ fine a ∧ cut d k ∈ fine a) :
    (R.card : ℝ) ≤ (sparseProbeGoodRoots R cut label cell near M).card +
      ∑ d, ((∑ c, numberTail M (localNumber (cell c) (cut d))) +
        ∑ a, (localMultipleCount (fine a) (cut d) : ℝ)) := by
  classical
  let U (d : Fin 2) (c : C) := if M < localNumber (cell c) (cut d)
    then localCellLabels (cell c) (cut d) else ∅
  let F (d : Fin 2) (a : D) := if 2 ≤ localNumber (fine a) (cut d)
    then localCellLabels (fine a) (cut d) else ∅
  let B (d : Fin 2) := (Finset.univ.biUnion (U d)) ∪ (Finset.univ.biUnion (F d))
  let bad (d : Fin 2) := R.filter (fun i ↦ label d i ∈ B d)
  have hB (d : Fin 2) : (B d).card ≤ (∑ c, (U d c).card) + ∑ a, (F d a).card :=
    (Finset.card_union_le _ _).trans (add_le_add Finset.card_biUnion_le Finset.card_biUnion_le)
  have hBad (d : Fin 2) : (bad d).card ≤ (B d).card :=
    Finset.card_le_card_of_injOn (label d) (fun _ hi ↦ (Finset.mem_filter.mp hi).2)
      (label d).injective.injOn
  have hSplit : R ⊆ sparseProbeGoodRoots R cut label cell near M ∪ Finset.univ.biUnion bad := by
    intro i hi
    rw [Finset.mem_union, mem_sparseProbeGoodRoots]
    by_cases h : ∀ d, sparseProbeAnchorPass cell near M (cut d) (label d i)
    · exact Or.inl ⟨hi, h⟩
    push Not at h
    obtain ⟨d, hd⟩ := h
    refine Or.inr (Finset.mem_biUnion.mpr ⟨d, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hi, ?_⟩⟩)
    unfold sparseProbeAnchorPass at hd
    rw [not_and_or] at hd
    push Not at hd
    obtain ⟨c, hIn, hCrowd⟩ | ⟨k, hOther, hNear⟩ := hd
    · apply Finset.mem_union_left
      exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, by simp [U, hCrowd, hIn]⟩
    · obtain ⟨a, hIn, hIn'⟩ := hCover d i hi k hOther hNear
      have hPair : ({label d i, k} : Finset ι) ⊆ localCellLabels (fine a) (cut d) := by
        intro j hj
        rcases Finset.mem_insert.mp hj with h | h
        · simpa [h] using hIn
        · simpa [Finset.mem_singleton.mp h] using hIn'
      have hTwo : 2 ≤ localNumber (fine a) (cut d) := by
        simpa [localNumber, hOther.symm] using Finset.card_le_card hPair
      apply Finset.mem_union_right
      exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, by simp [F, hTwo, hIn]⟩
  have hNational : R.card ≤ (sparseProbeGoodRoots R cut label cell near M).card +
      ∑ d, ((∑ c, (U d c).card) + ∑ a, (F d a).card) :=
    ((Finset.card_le_card hSplit).trans (Finset.card_union_le _ _)).trans
      (Nat.add_le_add_left (Finset.card_biUnion_le.trans
        (Finset.sum_le_sum (fun d _ ↦ (hBad d).trans (hB d)))) _)
  have hU (d : Fin 2) (c : C) : ((U d c).card : ℝ) = numberTail M (localNumber (cell c) (cut d)) := by
    unfold U numberTail
    split_ifs
    · rfl
    · simp
  have hF (d : Fin 2) (a : D) : (F d a).card = localMultipleCount (fine a) (cut d) := by
    unfold F
    change (if 2 ≤ localNumber (fine a) (cut d) then localCellLabels (fine a) (cut d) else ∅).card =
      if 2 ≤ localNumber (fine a) (cut d) then localNumber (fine a) (cut d) else 0
    split_ifs <;> rfl
  have hReal := Nat.cast_le (α := ℝ).mpr hNational
  push_cast at hReal
  simpa only [hU, hF] using hReal

section Expectation

variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace X]

theorem measurableSet_sparseProbeAnchorPass (cell : C → Set X)
    (hCell : ∀ c, MeasurableSet (cell c)) {near : Set (X × X)} (hNear : MeasurableSet near)
    (M : ℕ) (j : ι) : MeasurableSet {z : ι → X | sparseProbeAnchorPass cell near M z j} := by
  have hEq : {z : ι → X | sparseProbeAnchorPass cell near M z j} =
      (⋂ c, {z | z j ∉ cell c} ∪ {z | localNumber (cell c) z ≤ M}) ∩
        ⋂ k : ι, ({_z | k = j} ∪ {z | (z j, z k) ∉ near}) := by
    ext z
    simp only [sparseProbeAnchorPass, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_union]
    simp only [imp_iff_not_or, not_ne_iff]
  rw [hEq]
  apply MeasurableSet.inter
  · exact MeasurableSet.iInter fun c ↦ ((measurable_pi_apply j) (hCell c)).compl.union
      (measurableSet_le (measurable_localNumber (hCell c)) measurable_const)
  · exact MeasurableSet.iInter fun k ↦ (MeasurableSet.const (k = j)).union
      (((measurable_pi_apply j).prodMk (measurable_pi_apply k)) hNear).compl

theorem measurableSet_mem_sparseProbeGoodRoots (R : Ω → Finset ι)
    (cut : Fin 2 → Ω → ι → X) (label : Fin 2 → Ω → Equiv.Perm ι)
    (cell : C → Set X) (hCell : ∀ c, MeasurableSet (cell c)) {near : Set (X × X)}
    (hNear : MeasurableSet near) (M : ℕ) (i : ι)
    (hR : MeasurableSet {p | i ∈ R p}) (hCut : ∀ d, Measurable (cut d))
    (hLabel : ∀ d j, MeasurableSet {p | label d p i = j}) :
    MeasurableSet {p | i ∈ sparseProbeGoodRoots (R p) (fun d ↦ cut d p) (fun d ↦ label d p) cell near M} := by
  have hEq : {p | i ∈ sparseProbeGoodRoots (R p) (fun d ↦ cut d p) (fun d ↦ label d p) cell near M} =
      {p | i ∈ R p} ∩ ⋂ d, ⋃ j, {p | label d p i = j} ∩
        {p | sparseProbeAnchorPass cell near M (cut d p) j} := by
    ext p
    simp
  rw [hEq]
  exact hR.inter (MeasurableSet.iInter fun d ↦ MeasurableSet.iUnion fun j ↦
    (hLabel d j).inter (hCut d (measurableSet_sparseProbeAnchorPass cell hCell hNear M j)))

private theorem integrable_sparseProbeLabelCount {μ : Measure Ω} [IsFiniteMeasure μ]
    (R : Ω → Finset ι) (hR : ∀ i, MeasurableSet {p | i ∈ R p}) :
    Integrable (fun p ↦ ((R p).card : ℝ)) μ := by
  classical
  have hEq : (fun p ↦ ((R p).card : ℝ)) = fun p ↦ ∑ i : ι, if i ∈ R p then 1 else 0 := by
    funext p
    have hFilter : (Finset.univ.filter (fun i ↦ i ∈ R p)) = R p := by ext i; simp
    rw [← hFilter, Finset.card_filter]
    simp only [Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hFilter]; split_ifs <;> norm_num
  rw [hEq]
  apply integrable_finsetSum
  intro i _
  apply Integrable.of_bound (Measurable.ite (hR i) measurable_const measurable_const).aestronglyMeasurable 1
  exact Filter.Eventually.of_forall fun p ↦ by split_ifs <;> norm_num

/-- The retained mean is bounded by the surviving mean plus the two cuts'
tail and multiple-occupancy means. Only their unconditional marginals enter. -/
theorem integral_card_sparseProbeGoodRoots_add_loss_ge (μ : Measure Ω) [IsFiniteMeasure μ]
    (R : Ω → Finset ι) (cut : Fin 2 → Ω → ι → X) (label : Fin 2 → Ω → Equiv.Perm ι)
    (cell : C → Set X) (fine : D → Set X) (near : Set (X × X)) (M : ℕ)
    (hR : ∀ i, MeasurableSet {p | i ∈ R p}) (hCut : ∀ d, Measurable (cut d))
    (hLabel : ∀ d i j, MeasurableSet {p | label d p i = j})
    (hCell : ∀ c, MeasurableSet (cell c)) (hFine : ∀ a, MeasurableSet (fine a))
    (hNear : MeasurableSet near)
    (hCover : ∀ᵐ p ∂μ, ∀ d i, i ∈ R p → ∀ k, k ≠ label d p i →
      (cut d p (label d p i), cut d p k) ∈ near →
      ∃ a, cut d p (label d p i) ∈ fine a ∧ cut d p k ∈ fine a) :
    (∫ p, ((R p).card : ℝ) ∂μ) ≤
      (∫ p, ((sparseProbeGoodRoots (R p) (fun d ↦ cut d p) (fun d ↦ label d p) cell near M).card : ℝ) ∂μ) +
      ∑ d, (exchangeNumberTailMean (μ.map (cut d)) cell M +
        ∑ a, ∫ z, (localMultipleCount (fine a) z : ℝ) ∂(μ.map (cut d))) := by
  let A (p : Ω) := sparseProbeGoodRoots (R p) (fun d ↦ cut d p) (fun d ↦ label d p) cell near M
  let T (c : C) (z : ι → X) := numberTail M (localNumber (cell c) z)
  let F (a : D) (z : ι → X) : ℝ := localMultipleCount (fine a) z
  have hA : Integrable (fun p ↦ ((A p).card : ℝ)) μ :=
    integrable_sparseProbeLabelCount A (fun i ↦
      measurableSet_mem_sparseProbeGoodRoots R cut label cell hCell hNear M i (hR i) hCut (fun d j ↦ hLabel d i j))
  have hT (d : Fin 2) (c : C) : Integrable (fun p ↦ T c (cut d p)) μ := by
    apply Integrable.of_bound (((measurable_numberTail M).comp (measurable_localNumber (hCell c))).comp
      (hCut d)).aestronglyMeasurable (Fintype.card ι)
    exact Filter.Eventually.of_forall fun p ↦ by
      change ‖T c (cut d p)‖ ≤ _
      unfold T
      rw [Real.norm_of_nonneg (numberTail_nonneg _ _)]
      exact (numberTail_le_coe _ _).trans (by exact_mod_cast localNumber_le_card (cell c) (cut d p))
  have hF (d : Fin 2) (a : D) : Integrable (fun p ↦ F a (cut d p)) μ := by
    apply Integrable.of_bound (((measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).comp
      (measurable_localMultipleCount (hFine a))).comp (hCut d)).aestronglyMeasurable (Fintype.card ι)
    exact Filter.Eventually.of_forall fun p ↦ by
      change ‖(localMultipleCount (fine a) (cut d p) : ℝ)‖ ≤ _
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast (localMultipleCount_le_localNumber (fine a) (cut d p)).trans
        (localNumber_le_card (fine a) (cut d p))
  have hTsum (d : Fin 2) := integrable_finsetSum Finset.univ (fun c _ ↦ hT d c)
  have hFsum (d : Fin 2) := integrable_finsetSum Finset.univ (fun a _ ↦ hF d a)
  have hSum (d : Fin 2) := (hTsum d).add (hFsum d)
  have hLoss := integrable_finsetSum Finset.univ (fun d _ ↦ hSum d)
  have hCount := integral_mono_ae (integrable_sparseProbeLabelCount R hR) (hA.add hLoss)
    (hCover.mono (fun p hp ↦ card_sparseProbeGoodRoots_add_loss_ge (R p) (fun d ↦ cut d p)
      (fun d ↦ label d p) cell fine near M hp))
  change _ ≤ (∫ p, ((A p).card : ℝ) + ∑ d, ((∑ c, T c (cut d p)) + (∑ a, F a (cut d p))) ∂μ) at hCount
  have hAdd := integral_add hA hLoss
  change (∫ p, ((A p).card : ℝ) + ∑ d, ((∑ c, T c (cut d p)) + (∑ a, F a (cut d p))) ∂μ) = _ at hAdd
  rw [hAdd, integral_finsetSum _ (fun d _ ↦ hSum d)] at hCount
  refine hCount.trans_eq ?_
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  change (∫ p, (∑ c, T c (cut d p)) + ∑ a, F a (cut d p) ∂μ) = _
  rw [integral_add (hTsum d) (hFsum d), integral_finsetSum _ (fun c _ ↦ hT d c),
    integral_finsetSum _ (fun a _ ↦ hF d a), exchangeNumberTailMean]
  congr 1
  · exact Finset.sum_congr rfl fun c _ ↦
      (integral_map_of_stronglyMeasurable (hCut d) ((measurable_numberTail M).comp
        (measurable_localNumber (hCell c))).stronglyMeasurable).symm
  · exact Finset.sum_congr rfl fun a _ ↦
      (integral_map_of_stronglyMeasurable (hCut d) ((measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).comp
        (measurable_localMultipleCount (hFine a))).stronglyMeasurable).symm

end Expectation

section Physical

/-- In the subperiod lifted law, each outer record contains the full
configuration on that arm's anchor cut. -/
def sparseProbeSubperiodAnchorCut (b : Box) (d : Fin 2)
    (p : CanonicalSubperiodArmArray b) : Configuration b :=
  (subperiodHalfAt p.1.2 d).1

theorem measurable_sparseProbeSubperiodAnchorCut (b : Box) (d : Fin 2) :
    Measurable (sparseProbeSubperiodAnchorCut b d) := by
  fin_cases d
  · exact measurable_fst.snd.fst.fst
  · exact measurable_fst.snd.snd.fst

/-- The physical anchor in the replant fiber is the indicated particle on
the full cut in the original lifted sample. -/
theorem staticProbeRootAnchor_eq_sparseProbeSubperiodAnchorCut (b : Box)
    (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles)
    (p : CanonicalSubperiodArmArray b) (d : Fin 2) :
    staticProbeRootAnchor b τ σ root ((splitTiltedSubperiodArms b (Finset.univ.erase root) p).1.1.1.1) d =
      sparseProbeSubperiodAnchorCut b d p ((subperiodCanonicalAssignment τ σ d).symm root) := rfl

/-- The two whole-period shifts use the original phase-zero configuration.
The subperiod cut reads the chosen time in each of the two canonical halves. -/
def sparseProbeCanonicalAnchorCut (b : Box) (T : Temperature) (u : Option Time)
    (d : Fin 2) (p : CanonicalLoopSample b) : Configuration b :=
  match u with
  | none => canonicalPhaseZeroConfiguration b p
  | some t => canonicalLoopHalfPath b T (d = 1) p t

/-- Positive period offsets follow the cycle permutation, and negative
offsets follow its inverse. On the two subperiod halves, the mark uses its
own label in the first half and the inverse matching label in the second. -/
def sparseProbeCanonicalAnchorLabel (b : Box) (k : Option ℕ) (d : Fin 2)
    (p : CanonicalLoopSample b) : Equiv.Perm (Fin b.particles) :=
  match k with
  | some n => if d = 0 then (p.1 ^ n).symm else p.1 ^ n
  | none => if d = 0 then Equiv.refl _ else p.1.symm

theorem measurable_sparseProbeCanonicalAnchorCut (b : Box) (T : Temperature) (u : Option Time)
    (d : Fin 2) : Measurable (sparseProbeCanonicalAnchorCut b T u d) := by
  cases u with
  | none => exact measurable_canonicalPhaseZeroConfiguration b
  | some t => exact (continuous_eval_const t).measurable.comp (measurable_canonicalLoopHalfPath b T (d = 1))

/-- On the repulsive tilted canonical law, both physical anchor cuts have
the common-cut marginal. The whole-period case uses the recorded phase-zero
positions, and the subperiod case follows from temporal stationarity. -/
theorem map_sparseProbeCanonicalAnchorCut_eq (b : Box) (v : Interaction) (T : Temperature)
    {w : Torus b.side → ℝ} (hw : Measurable w) {W : ℝ} (hW : ∀ x, |w x| ≤ W)
    (hZ : 0 < interactionPartitionFunction b v T) (u : Option Time) (d : Fin 2) :
    let μ := canonicalStaticFieldTiltedLaw b v T w (-1)
    μ.map (sparseProbeCanonicalAnchorCut b T u d) = μ.map (fun p ↦ p.2.1.1) := by
  cases u with
  | some t => exact map_canonicalStaticFieldTiltedLaw_phase_eq_cut b v T hw hW hZ (-1) (d = 1) t
  | none =>
    let μ := canonicalStaticFieldTiltedLaw b v T w (-1)
    have he := canonicalLoopHalfPath_endpoints_ae b v T false
    have hEnd : ∀ᵐ p ∂μ, canonicalLoopHalfPath b T false p 1 = canonicalPhaseZeroConfiguration b p := by
      have hAC : μ ≪ canonicalLoopMeasure b v T := withDensity_absolutelyContinuous _ _
      exact hAC.ae_le (he.mono fun p hp ↦ by
        simpa only [Bool.false_eq_true, ite_false, pathEndpoints, canonicalPhaseZeroConfiguration] using congrArg Prod.snd hp)
    exact (Measure.map_congr hEnd).symm.trans
      (map_canonicalStaticFieldTiltedLaw_phase_eq_cut b v T hw hW hZ (-1) false 1)

/-- For the actual tilted loop law, each of the two anchor filters is
charged against the same physical diagonal count estimates. The pair of
parameters is `(none, some k)` for whole-period shifts or `(some u, none)`
for the two subperiod anchor cuts. -/
theorem integral_card_sparseProbeCanonicalGoodRoots_add_loss_ge
    (b : Box) (v : Interaction) (T : Temperature) {w : Torus b.side → ℝ} (hw : Measurable w)
    {W : ℝ} (hW : ∀ x, |w x| ≤ W) (hZ : 0 < interactionPartitionFunction b v T)
    (u : Option Time) (k : Option ℕ) (R : CanonicalLoopSample b → Finset (Fin b.particles))
    (cell : C → Set (Torus b.side)) (fine : D → Set (Torus b.side))
    (near : Set (Torus b.side × Torus b.side)) (M : ℕ)
    (hR : ∀ i, MeasurableSet {p | i ∈ R p})
    (hCell : ∀ c, MeasurableSet (cell c)) (hFine : ∀ a, MeasurableSet (fine a))
    (hNear : MeasurableSet near)
    (hCover : ∀ᵐ p ∂canonicalStaticFieldTiltedLaw b v T w (-1), ∀ d i, i ∈ R p →
      ∀ j, j ≠ sparseProbeCanonicalAnchorLabel b k d p i →
        (sparseProbeCanonicalAnchorCut b T u d p (sparseProbeCanonicalAnchorLabel b k d p i),
          sparseProbeCanonicalAnchorCut b T u d p j) ∈ near →
        ∃ a, sparseProbeCanonicalAnchorCut b T u d p (sparseProbeCanonicalAnchorLabel b k d p i) ∈ fine a ∧
          sparseProbeCanonicalAnchorCut b T u d p j ∈ fine a) :
    let μ := canonicalStaticFieldTiltedLaw b v T w (-1)
    let ν := μ.map (fun p ↦ p.2.1.1)
    (∫ p, ((R p).card : ℝ) ∂μ) ≤ (∫ p,
      ((sparseProbeGoodRoots (R p) (fun d ↦ sparseProbeCanonicalAnchorCut b T u d p)
        (fun d ↦ sparseProbeCanonicalAnchorLabel b k d p) cell near M).card : ℝ) ∂μ) +
      2 * (exchangeNumberTailMean ν cell M + ∑ a, ∫ z, (localMultipleCount (fine a) z : ℝ) ∂ν) := by
  intro μ ν
  let _ : IsProbabilityMeasure (canonicalLoopMeasure b v T) := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_staticFieldTiltedLaw (canonicalLoopMeasure b v T)
    (measurable_canonicalStaticFieldOccupation b T hw) (abs_canonicalStaticFieldOccupation_le b T hW) _
  have hLabel (d : Fin 2) (i j : Fin b.particles) :
      MeasurableSet {p | sparseProbeCanonicalAnchorLabel b k d p i = j} := by
    let f (σ : Equiv.Perm (Fin b.particles)) : Fin b.particles :=
      match k with
      | some n => (if d = 0 then (σ ^ n).symm else σ ^ n) i
      | none => (if d = 0 then Equiv.refl _ else σ.symm) i
    have hf : Measurable (fun p : CanonicalLoopSample b ↦ f p.1) :=
      (measurable_of_countable f).comp measurable_fst
    cases k <;> exact hf (measurableSet_singleton j)
  have h := integral_card_sparseProbeGoodRoots_add_loss_ge μ R (sparseProbeCanonicalAnchorCut b T u)
    (sparseProbeCanonicalAnchorLabel b k) cell fine near M hR (measurable_sparseProbeCanonicalAnchorCut b T u)
    hLabel hCell hFine hNear hCover
  have hMap (d : Fin 2) : μ.map (sparseProbeCanonicalAnchorCut b T u d) = ν :=
    map_sparseProbeCanonicalAnchorCut_eq b v T hw hW hZ u d
  simpa only [hMap, Fin.sum_univ_two, two_mul] using h

end Physical

end
end BoseEinstein
