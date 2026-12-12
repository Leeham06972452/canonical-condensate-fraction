import BoseEinstein.CanonicalLongProbeLowerTail
import BoseEinstein.TerminalShortCycleMassFactorial

/-! Exact short-cycle generating expansion on the canonical loop sample. -/

namespace BoseEinstein

open Classical MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- The label set of the cycle containing `i`, including a fixed point. -/
def canonicalCycleLabels {N : ℕ} (σ : Equiv.Perm (Fin N)) (i : Fin N) : Finset (Fin N) :=
  Finset.univ.filter (σ.SameCycle i)

@[simp] theorem mem_canonicalCycleLabels {N : ℕ} {σ : Equiv.Perm (Fin N)} {i j : Fin N} :
    j ∈ canonicalCycleLabels σ i ↔ σ.SameCycle i j := by simp [canonicalCycleLabels]

/-- Each short cycle is represented once by its entire set of labels. -/
def canonicalShortCycleSets {N : ℕ} (σ : Equiv.Perm (Fin N)) (Q : ℕ) : Finset (Finset (Fin N)) :=
  (Finset.univ.filter (fun i ↦ rootedCycleLength σ i ≤ Q)).image (canonicalCycleLabels σ)

private theorem canonicalCycleLabels_eq_of_sameCycle {N : ℕ} {σ : Equiv.Perm (Fin N)} {i j : Fin N}
    (h : σ.SameCycle i j) : canonicalCycleLabels σ i = canonicalCycleLabels σ j := by
  ext x
  simp only [mem_canonicalCycleLabels]
  exact ⟨h.symm.trans, h.trans⟩

theorem canonicalShortCycleSets_pairwiseDisjoint {N : ℕ} (σ : Equiv.Perm (Fin N)) (Q : ℕ) :
    (canonicalShortCycleSets σ Q : Set (Finset (Fin N))).PairwiseDisjoint id := by
  intro s hs t ht hst
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht
  refine Finset.disjoint_left.mpr fun x hx hy ↦ hst (canonicalCycleLabels_eq_of_sameCycle ?_)
  exact (mem_canonicalCycleLabels.mp hx).trans (mem_canonicalCycleLabels.mp hy).symm

theorem canonicalShortCycleSets_biUnion {N : ℕ} (σ : Equiv.Perm (Fin N)) (Q : ℕ) :
    (canonicalShortCycleSets σ Q).biUnion id = Finset.univ.filter (fun i ↦ rootedCycleLength σ i ≤ Q) := by
  ext i
  simp only [Finset.mem_biUnion, canonicalShortCycleSets, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, exists_exists_and_eq_and, id_eq, mem_canonicalCycleLabels]
  constructor
  · rintro ⟨j, hj, hji⟩
    have hLength : rootedCycleLength σ j = rootedCycleLength σ i := by
      simpa only [rootedCycleLength_eq_card_sameCycle, canonicalCycleLabels] using
        congrArg Finset.card (canonicalCycleLabels_eq_of_sameCycle hji)
    exact hLength ▸ hj
  · intro hi
    exact ⟨i, hi, Equiv.Perm.SameCycle.rfl⟩

/-- The occupation of a selected closed cycle, retaining both physical
half branches of every label in the cycle. -/
def canonicalCycleProbeCount (b : Box) (T : Temperature) (D : Set (Torus b.side))
    (s : Finset (Fin b.particles)) (p : CanonicalLoopSample b) : ℝ :=
  ∑ i ∈ s, (branchProbeOccupation b D (canonicalLoopHalfPath b T false p) i +
      branchProbeOccupation b D (canonicalLoopHalfPath b T true p) i) / 2

theorem canonicalCycleProbeCount_nonneg (b : Box) (T : Temperature) (D : Set (Torus b.side))
    (s : Finset (Fin b.particles)) (p : CanonicalLoopSample b) : 0 ≤ canonicalCycleProbeCount b T D s p :=
  Finset.sum_nonneg fun i _ ↦ div_nonneg (add_nonneg (branchProbeOccupation_nonneg b D _ i)
    (branchProbeOccupation_nonneg b D _ i)) (by norm_num)

theorem canonicalShortCycleProbeCount_eq_sum_cycles (b : Box) (T : Temperature) (D : Set (Torus b.side))
    (Q : ℕ) (p : CanonicalLoopSample b) :
    canonicalShortCycleProbeCount b T D Q p =
      ∑ s ∈ canonicalShortCycleSets p.1 Q, canonicalCycleProbeCount b T D s p := by
  let f (i : Fin b.particles) := (branchProbeOccupation b D (canonicalLoopHalfPath b T false p) i +
      branchProbeOccupation b D (canonicalLoopHalfPath b T true p) i) / 2
  unfold canonicalShortCycleProbeCount
  rw [Finset.sum_div, ← canonicalShortCycleSets_biUnion p.1 Q]
  change ∑ i ∈ (canonicalShortCycleSets p.1 Q).biUnion id, f i = ∑ s ∈ canonicalShortCycleSets p.1 Q, ∑ i ∈ s, f i
  exact Finset.sum_biUnion (canonicalShortCycleSets_pairwiseDisjoint p.1 Q)

/-- The physical short-cycle Laplace integrand expands into positive
terms indexed by collections of distinct short cycles. In particular the
fixed-point cycles are present with exactly the same multiplicity rule. -/
theorem ofReal_exp_canonicalShortCycleProbeCount_eq_sum (b : Box) (T : Temperature)
    (D : Set (Torus b.side)) (Q : ℕ) {field : ℝ} (hfield : 0 ≤ field) (p : CanonicalLoopSample b) :
    ENNReal.ofReal (Real.exp (field * canonicalShortCycleProbeCount b T D Q p)) =
      ∑ S ∈ (canonicalShortCycleSets p.1 Q).powerset,
        ∏ s ∈ S, ENNReal.ofReal (Real.exp (field * canonicalCycleProbeCount b T D s p) - 1) := by
  let w (s : Finset (Fin b.particles)) := ENNReal.ofReal (Real.exp (field * canonicalCycleProbeCount b T D s p) - 1)
  rw [canonicalShortCycleProbeCount_eq_sum_cycles, Finset.mul_sum, Real.exp_sum,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ Real.exp_nonneg _)]
  calc
    _ = ∏ s ∈ canonicalShortCycleSets p.1 Q, (w s + 1) := by
      apply Finset.prod_congr rfl
      intro s _
      have h₀ := Real.one_le_exp (mul_nonneg hfield (canonicalCycleProbeCount_nonneg b T D s p))
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (sub_nonneg.mpr h₀) zero_le_one, sub_add_cancel]
    _ = _ := by rw [Finset.prod_add]; simp only [Finset.prod_const_one, mul_one, w]

/-- The multiplicity profile of a collection of cycles of lengths up to
`Q`. The finite bound on each multiplicity is uniform over all collections. -/
def canonicalShortCycleMultiplicity {N : ℕ} (Q : ℕ) (S : Finset (Finset (Fin N))) :
    Fin Q → Fin (Fintype.card (Finset (Fin N)) + 1) := fun j ↦
  ⟨(S.filter (fun s ↦ s.card = j.val + 1)).card,
    Nat.lt_succ_of_le (Finset.card_le_univ _)⟩

/-- The positive contribution with one specified multiplicity profile. -/
def canonicalShortCycleProfileWeight (b : Box) (T : Temperature) (D : Set (Torus b.side))
    (Q : ℕ) (field : ℝ) (q : Fin Q → Fin (Fintype.card (Finset (Fin b.particles)) + 1))
    (p : CanonicalLoopSample b) : ℝ≥0∞ :=
  ∑ S ∈ (canonicalShortCycleSets p.1 Q).powerset.filter (fun S ↦ canonicalShortCycleMultiplicity Q S = q),
    ∏ s ∈ S, ENNReal.ofReal (Real.exp (field * canonicalCycleProbeCount b T D s p) - 1)

theorem measurable_canonicalShortCycleProfileWeight (b : Box) (T : Temperature)
    {D : Set (Torus b.side)} (hD : MeasurableSet D) (Q : ℕ) (field : ℝ)
    (q : Fin Q → Fin (Fintype.card (Finset (Fin b.particles)) + 1)) :
    Measurable (canonicalShortCycleProfileWeight b T D Q field q) := by
  let W (s : Finset (Fin b.particles)) (p : CanonicalLoopSample b) :=
    ENNReal.ofReal (Real.exp (field * canonicalCycleProbeCount b T D s p) - 1)
  have hW (s : Finset (Fin b.particles)) : Measurable (W s) := by
    apply Measurable.ennreal_ofReal
    apply Measurable.sub_const _ 1
    apply Measurable.exp
    apply Measurable.const_mul _ _
    apply Finset.measurable_fun_sum
    intro i _
    exact (((measurable_branchProbeOccupation b hD i).comp (measurable_canonicalLoopHalfPath b T false)).add
      ((measurable_branchProbeOccupation b hD i).comp (measurable_canonicalLoopHalfPath b T true))).div_const 2
  let E (S : Finset (Finset (Fin b.particles))) : Set (Equiv.Perm (Fin b.particles)) :=
    {σ | S ⊆ canonicalShortCycleSets σ Q ∧ canonicalShortCycleMultiplicity Q S = q}
  have hExpand (p : CanonicalLoopSample b) : canonicalShortCycleProfileWeight b T D Q field q p =
      ∑ S : Finset (Finset (Fin b.particles)), if p.1 ∈ E S then ∏ s ∈ S, W s p else 0 := by
    unfold canonicalShortCycleProfileWeight
    have hFilter : (canonicalShortCycleSets p.1 Q).powerset.filter (fun S ↦ canonicalShortCycleMultiplicity Q S = q) =
        Finset.univ.filter (fun S ↦ p.1 ∈ E S) := by ext S; simp [E]
    rw [hFilter, Finset.sum_filter]
  change Measurable (fun p ↦ canonicalShortCycleProfileWeight b T D Q field q p)
  simp_rw [hExpand]
  exact Finset.measurable_fun_sum _ fun S _ ↦ (Finset.measurable_fun_prod _ fun s _ ↦ hW s).ite
    (measurable_fst (MeasurableSet.of_discrete (s := E S))) measurable_const

/-- Each canonical profile coefficient is integrated with the same
closed-path law, before any interaction deletion bound is applied. -/
theorem ofReal_mgf_canonicalShortCycleProbeCount_eq_profileSum (b : Box) (v : Interaction)
    (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    {D : Set (Torus b.side)} (hD : MeasurableSet D) (Q : ℕ) {field : ℝ} (hfield : 0 ≤ field) :
    ENNReal.ofReal (mgf (canonicalShortCycleProbeCount b T D Q) (canonicalLoopMeasure b v T) field) =
      ∑ q : Fin Q → Fin (Fintype.card (Finset (Fin b.particles)) + 1),
        ∫⁻ p, canonicalShortCycleProfileWeight b T D Q field q p ∂canonicalLoopMeasure b v T := by
  let μ := canonicalLoopMeasure b v T
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  let X := canonicalShortCycleProbeCount b T D Q
  let G (p : CanonicalLoopSample b) := Real.exp (field * X p)
  have hG : Integrable G μ := by
    apply Integrable.of_bound ((measurable_canonicalShortCycleProbeCount b T hD Q).const_mul _).exp.aestronglyMeasurable
      (Real.exp (field * b.particles))
    filter_upwards with p
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (canonicalShortCycleProbeCount_le_particles b T hD Q p) hfield)
  change ENNReal.ofReal (∫ p, G p ∂μ) = _
  rw [ofReal_integral_eq_lintegral_ofReal hG (Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _),
    ← lintegral_finsetSum _ (fun q _ ↦ measurable_canonicalShortCycleProfileWeight b T hD Q field q)]
  apply lintegral_congr
  intro p
  change ENNReal.ofReal (Real.exp (field * canonicalShortCycleProbeCount b T D Q p)) = _
  rw [ofReal_exp_canonicalShortCycleProbeCount_eq_sum b T D Q hfield]
  unfold canonicalShortCycleProfileWeight
  exact (Finset.sum_fiberwise (canonicalShortCycleSets p.1 Q).powerset (canonicalShortCycleMultiplicity Q)
    (fun S ↦ ∏ s ∈ S, ENNReal.ofReal (Real.exp (field * canonicalCycleProbeCount b T D s p) - 1))).symm

/-- A factorial activity bound on the actual integrated coefficients
immediately bounds the short-cycle moment by the exponential of their
total activity. -/
theorem mgf_canonicalShortCycleProbeCount_le_of_profileActivity (b : Box) (v : Interaction)
    (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    {D : Set (Torus b.side)} (hD : MeasurableSet D) (Q : ℕ) {field : ℝ} (hfield : 0 ≤ field)
    (activity : Fin Q → ℝ≥0∞) (hFinite : ∀ j, activity j ≠ ∞)
    (hProfile : ∀ q : Fin Q → Fin (Fintype.card (Finset (Fin b.particles)) + 1),
      (∫⁻ p, canonicalShortCycleProfileWeight b T D Q field q p ∂canonicalLoopMeasure b v T) ≤
        ∏ j, activity j ^ (q j).val / ((q j).val.factorial : ℝ≥0∞)) :
    mgf (canonicalShortCycleProbeCount b T D Q) (canonicalLoopMeasure b v T) field ≤
      Real.exp (∑ j, (activity j).toReal) := by
  apply (ENNReal.ofReal_le_ofReal_iff (Real.exp_nonneg _)).mp
  rw [ofReal_mgf_canonicalShortCycleProbeCount_eq_profileSum b v T hZ hD Q hfield]
  exact (Finset.sum_le_sum (fun q _ ↦ hProfile q)).trans
    (shortCycleFactorialProfileSum_le_exp_ennreal Finset.univ activity hFinite)

end
end BoseEinstein
