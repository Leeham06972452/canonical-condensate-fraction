import BoseEinstein.IdealAnnulusPressure

/-!
# Ideal cell weights with a particle-number cap

A truncated thermal occupation contributes its full geometric weight
provided its total count is within the cell's particle budget. Markov's
inequality controls the lost partition weight by the ideal mean count.
-/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

noncomputable section

/-- Occupation vectors on finitely many modes with at most `N` particles. -/
def CappedModeCounts (ι : Type*) [Fintype ι] (N : ℕ) :=
  {n : ι → ℕ // ∑ i, n i ≤ N}

instance {ι : Type*} [Fintype ι] (N : ℕ) : Finite (CappedModeCounts ι N) := by
  classical
  let f (n : CappedModeCounts ι N) (i : ι) : Fin (N + 1) :=
    ⟨n.val i, Nat.lt_succ_iff.2 ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans
      n.property)⟩
  exact Finite.of_injective f (fun n m h ↦ Subtype.ext (funext fun i ↦
    congrArg Fin.val (congrFun h i)))

noncomputable instance {ι : Type*} [Fintype ι] (N : ℕ) : Fintype (CappedModeCounts ι N) :=
  Fintype.ofFinite _

/-- The finite log normalization for independent geometric occupation
numbers with positive dimensionless gaps. -/
def finiteIdealLogPartition {ι : Type*} [Fintype ι] (gap : ι → ℝ) : ℝ :=
  ∑ i, idealLogWeight (gap i)

/-- The sum of ideal mode weights after imposing a cell particle cap. -/
def cappedIdealPartition {ι : Type*} [Fintype ι] (gap : ι → ℝ) (N : ℕ) : ℝ :=
  ∑ n : CappedModeCounts ι N, Real.exp (-(∑ i, gap i * (n.val i : ℝ)))

private def finiteIdealModeLaw {ι : Type*} [Fintype ι] (gap : ι → ℝ) (hgap : ∀ i, 0 < gap i) :
    Measure (ι → ℕ) :=
  Measure.pi (fun i ↦ geometricMeasure (idealGeometricSuccess (gap i) (hgap i).le))

private instance {ι : Type*} [Fintype ι] (gap : ι → ℝ) (hgap : ∀ i, 0 < gap i) :
    IsProbabilityMeasure (finiteIdealModeLaw gap hgap) := by
  unfold finiteIdealModeLaw
  infer_instance

private theorem finiteIdealModeLaw_real_singleton {ι : Type*} [Fintype ι]
    (gap : ι → ℝ) (hgap : ∀ i, 0 < gap i) (n : ι → ℕ) :
    (finiteIdealModeLaw gap hgap).real {n} =
      Real.exp (-(finiteIdealLogPartition gap)) * Real.exp (-(∑ i, gap i * (n i : ℝ))) := by
  let w (i : ι) := Real.exp (-gap i)
  have hp (i : ι) : 0 < 1 - w i := sub_pos.2 (Real.exp_lt_one_iff.2 (neg_neg_of_pos (hgap i)))
  rw [measureReal_def, finiteIdealModeLaw, Measure.pi_singleton]
  simp_rw [geometricMeasure_singleton (idealGeometricSuccess_ne_zero (hgap _))]
  simp_rw [show ∀ i, (idealGeometricSuccess (gap i) (hgap i).le : ℝ) = 1 - w i from
    fun _ ↦ rfl, sub_sub_cancel]
  change (∏ i, ENNReal.ofReal (w i ^ n i * (1 - w i))).toReal = _
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ mul_nonneg (pow_nonneg (Real.exp_nonneg _) _) (hp i).le),
    ENNReal.toReal_ofReal (Finset.prod_nonneg (fun i _ ↦ mul_nonneg
      (pow_nonneg (Real.exp_nonneg _) _) (hp i).le)), Finset.prod_mul_distrib]
  have hNorm : Real.exp (-(finiteIdealLogPartition gap)) = ∏ i, (1 - w i) := by
    simp only [finiteIdealLogPartition, idealLogWeight, Finset.sum_neg_distrib, neg_neg, Real.exp_sum]
    exact Finset.prod_congr rfl fun i _ ↦ Real.exp_log (hp i)
  have hweight : (∏ i, w i ^ n i) = Real.exp (-(∑ i, gap i * (n i : ℝ))) := by
    dsimp only [w]
    simp_rw [← Real.exp_nat_mul]
    rw [← Real.exp_sum]
    congr 1
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hNorm, hweight, mul_comm]

private theorem finiteIdealModeLaw_integrable_sum_count {ι : Type*} [Fintype ι]
    (gap : ι → ℝ) (hgap : ∀ i, 0 < gap i) :
    Integrable (fun n : ι → ℕ ↦ ∑ i, (n i : ℝ)) (finiteIdealModeLaw gap hgap) := by
  apply integrable_finsetSum
  intro i _
  let μ (j : ι) := geometricMeasure (idealGeometricSuccess (gap j) (hgap j).le)
  exact (measurePreserving_eval μ i).integrable_comp_of_integrable
    (geometric_integrable_count (idealGeometricSuccess_ne_zero (hgap i)))

private theorem finiteIdealModeLaw_mean_sum_count {ι : Type*} [Fintype ι]
    (gap : ι → ℝ) (hgap : ∀ i, 0 < gap i) :
    (∫ n : ι → ℕ, ∑ i, (n i : ℝ) ∂finiteIdealModeLaw gap hgap) = ∑ i, boseOccupation (gap i) := by
  let p (i : ι) := idealGeometricSuccess (gap i) (hgap i).le
  let μ (i : ι) := geometricMeasure (p i)
  change (∫ n : ι → ℕ, ∑ i, (n i : ℝ) ∂Measure.pi μ) = _
  have hI (i : ι) : Integrable (fun n : ι → ℕ ↦ (n i : ℝ)) (Measure.pi μ) :=
    (measurePreserving_eval μ i).integrable_comp_of_integrable
      (geometric_integrable_count (idealGeometricSuccess_ne_zero (hgap i)))
  rw [integral_finsetSum Finset.univ (fun i _ ↦ hI i)]
  apply Finset.sum_congr rfl
  intro i _
  have hpres := measurePreserving_eval μ i
  calc
    _ = ∫ n : ℕ, (n : ℝ) ∂(Measure.pi μ).map (Function.eval i) :=
      (integral_map hpres.measurable.aemeasurable
        (Measurable.of_discrete : Measurable (fun n : ℕ ↦ (n : ℝ))).aestronglyMeasurable).symm
    _ = _ := by
      rw [hpres.map_eq, show μ i = geometricMeasure (p i) from rfl,
        geometric_count_mean (idealGeometricSuccess_ne_zero (hgap i))]
      exact idealGeometricSuccess_mean (hgap i).le

/-- The capped cell partition captures at least one minus the ratio of the
ideal mean count to the first excluded count, times the uncapped partition. -/
theorem cappedIdealPartition_ge {ι : Type*} [Fintype ι] (gap : ι → ℝ) (hgap : ∀ i, 0 < gap i)
    (N : ℕ) :
    Real.exp (finiteIdealLogPartition gap) *
      (1 - (∑ i, boseOccupation (gap i)) / ((N : ℝ) + 1)) ≤ cappedIdealPartition gap N := by
  classical
  let μ := finiteIdealModeLaw gap hgap
  let C := {n : ι → ℕ | ∑ i, n i ≤ N}
  have hCeq : C = ⋃ n : CappedModeCounts ι N, {n.val} := by
    ext n
    constructor
    · intro hn
      exact mem_iUnion.2 ⟨⟨n, hn⟩, rfl⟩
    · intro hn
      rcases mem_iUnion.1 hn with ⟨k, hk⟩
      rw [mem_singleton_iff] at hk
      exact hk.symm ▸ k.property
  have hC : MeasurableSet C := by
    rw [hCeq]
    exact MeasurableSet.iUnion (fun _ ↦ measurableSet_singleton _)
  have hMass : μ.real C = Real.exp (-(finiteIdealLogPartition gap)) * cappedIdealPartition gap N := by
    have hdis : Pairwise (fun k l : CappedModeCounts ι N ↦ Disjoint ({k.val} : Set (ι → ℕ)) {l.val}) := by
      intro k l h
      rw [disjoint_singleton]
      exact fun hk ↦ h (Subtype.ext hk)
    rw [hCeq, measureReal_def, measure_iUnion hdis (fun _ ↦ measurableSet_singleton _), tsum_fintype,
      ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
    change (∑ n : CappedModeCounts ι N, μ.real {n.val}) = _
    simp only [μ, finiteIdealModeLaw_real_singleton, cappedIdealPartition, Finset.mul_sum]
  have hInt : Integrable (fun n : ι → ℕ ↦ ∑ i, (n i : ℝ)) μ :=
    finiteIdealModeLaw_integrable_sum_count gap hgap
  have hBound (n : ι → ℕ) : Cᶜ.indicator (fun _ ↦ (N : ℝ) + 1) n ≤ ∑ i, (n i : ℝ) := by
    by_cases hn : n ∈ C
    · rw [indicator_of_notMem (notMem_compl_iff.2 hn)]
      exact Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    · rw [indicator_of_mem hn]
      have hlt : N < ∑ i, n i := lt_of_not_ge hn
      exact_mod_cast (Nat.succ_le_iff.2 hlt : N + 1 ≤ ∑ i, n i)
  have h := integral_mono ((integrable_const (μ := μ) ((N : ℝ) + 1)).indicator hC.compl) hInt hBound
  rw [integral_indicator hC.compl, setIntegral_const, smul_eq_mul, finiteIdealModeLaw_mean_sum_count] at h
  have hM : μ.real Cᶜ ≤ (∑ i, boseOccupation (gap i)) / ((N : ℝ) + 1) :=
    (le_div_iff₀ (by positivity)).2 h
  rw [measureReal_compl hC, probReal_univ, hMass] at hM
  have hs : 1 - (∑ i, boseOccupation (gap i)) / ((N : ℝ) + 1) ≤
      Real.exp (-(finiteIdealLogPartition gap)) * cappedIdealPartition gap N := by linarith
  refine (mul_le_mul_of_nonneg_left hs (Real.exp_nonneg _)).trans_eq ?_
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

end
end BoseEinstein
