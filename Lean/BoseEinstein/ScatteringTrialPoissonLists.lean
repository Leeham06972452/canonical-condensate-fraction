import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Tactic

/-!
# Ordered marks in a finite-intensity Poisson family of lists

Reindexing an independent list configuration separates the selected lists
from all remaining lists. The number of ordered selections cancels the
Poisson factorial, leaving the original law for the remaining lists.
-/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

noncomputable section

private def scatteringTrialListIndexEquiv {k n : ℕ} (e : Fin k ↪ Fin (k + n)) :
    Fin k ⊕ Fin n ≃ Fin (k + n) := by
  classical
  let l := Equiv.ofInjective e e.injective
  let s := Equiv.Set.sumCompl (Set.range e)
  have h := Fintype.card_congr s
  rw [Fintype.card_sum, ← Fintype.card_congr l, Fintype.card_fin, Fintype.card_fin] at h
  let r : Fin n ≃ ((Set.range e)ᶜ : Set (Fin (k + n))) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin]; omega)
  exact (Equiv.sumCongr l r).trans s

private theorem scatteringTrialListIndexEquiv_inl {k n : ℕ} (e : Fin k ↪ Fin (k + n)) (i : Fin k) :
    scatteringTrialListIndexEquiv e (.inl i) = e i := by
  simp [scatteringTrialListIndexEquiv]

/-- The remaining list labels in the order used by deletion. -/
def scatteringTrialResidualListEmbedding {k n : ℕ} (e : Fin k ↪ Fin (k + n)) : Fin n ↪ Fin (k + n) where
  toFun j := scatteringTrialListIndexEquiv e (.inr j)
  inj' _ _ h := Sum.inr.inj ((scatteringTrialListIndexEquiv e).injective h)

theorem range_scatteringTrialResidualListEmbedding {k n : ℕ} (e : Fin k ↪ Fin (k + n)) :
    Set.range (scatteringTrialResidualListEmbedding e) = (Set.range e)ᶜ := by
  ext l
  constructor
  · rintro ⟨j, rfl⟩ ⟨i, hi⟩
    have h : scatteringTrialListIndexEquiv e (.inl i) = scatteringTrialListIndexEquiv e (.inr j) :=
      (scatteringTrialListIndexEquiv_inl e i).trans hi
    have h' := (scatteringTrialListIndexEquiv e).injective h
    cases h'
  · intro hl
    obtain ⟨i | j, rfl⟩ := (scatteringTrialListIndexEquiv e).surjective l
    · exact (hl ⟨i, (scatteringTrialListIndexEquiv_inl e i).symm⟩).elim
    · exact ⟨j, rfl⟩

variable {A : Type*} [MeasurableSpace A]

/-- Retain the coordinates of all lists outside the ordered selection. -/
def scatteringTrialDeleteLists {k n : ℕ} (e : Fin k ↪ Fin (k + n)) (x : Fin (k + n) → A) : Fin n → A :=
  x ∘ scatteringTrialResidualListEmbedding e

private def scatteringTrialSplitLists {k n : ℕ} (e : Fin k ↪ Fin (k + n)) :
    (Fin (k + n) → A) → (Fin k → A) × (Fin n → A) :=
  fun x ↦ (x ∘ e, scatteringTrialDeleteLists e x)

private theorem measurePreserving_scatteringTrialSplitLists (μ : Measure A) [IsProbabilityMeasure μ]
    {k n : ℕ} (e : Fin k ↪ Fin (k + n)) :
    MeasurePreserving (scatteringTrialSplitLists e) (Measure.pi (fun _ ↦ μ))
      ((Measure.pi (fun _ ↦ μ)).prod (Measure.pi (fun _ ↦ μ))) := by
  let s := scatteringTrialListIndexEquiv e
  have h := (measurePreserving_sumPiEquivProdPi (X := fun _ : Fin k ⊕ Fin n ↦ A) (fun _ ↦ μ)).comp
    (measurePreserving_piCongrLeft (α := fun _ : Fin k ⊕ Fin n ↦ A) (fun _ ↦ μ) s.symm)
  convert h using 1
  ext x : 1
  rw [Function.comp_apply, MeasurableEquiv.coe_sumPiEquivProdPi, MeasurableEquiv.coe_piCongrLeft]
  apply Prod.ext <;> funext i
  · simp [scatteringTrialSplitLists, Equiv.sumPiEquivProdPi, Equiv.piCongrLeft_apply_eq_cast, s,
      scatteringTrialListIndexEquiv_inl]
  · simp [scatteringTrialSplitLists, scatteringTrialDeleteLists, scatteringTrialResidualListEmbedding, Equiv.sumPiEquivProdPi,
      Equiv.piCongrLeft_apply_eq_cast, s]
    rfl

/-- The Poisson probability for a total number of lists. -/
def scatteringTrialPoissonWeight (r : ℝ≥0) (n : ℕ) : ℝ≥0∞ := poissonMeasure r {n}

theorem scatteringTrialPoissonWeight_mul_descFactorial (r : ℝ≥0) (k n : ℕ) :
    scatteringTrialPoissonWeight r (k + n) * ((k + n).descFactorial k : ℝ≥0∞) =
      (r : ℝ≥0∞) ^ k * scatteringTrialPoissonWeight r n := by
  have hNat : n.factorial * (k + n).descFactorial k = (k + n).factorial := by
    simpa using Nat.factorial_mul_descFactorial (n := k + n) (k := k) (by omega)
  have hd : ((k + n).descFactorial k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr (show k ≤ k + n by omega)).ne'
  unfold scatteringTrialPoissonWeight
  rw [poissonMeasure_singleton, poissonMeasure_singleton]
  rw [show ((k + n).descFactorial k : ℝ≥0∞) = ENNReal.ofReal ((k + n).descFactorial k : ℝ) by simp,
    show (r : ℝ≥0∞) ^ k = ENNReal.ofReal ((r : ℝ) ^ k) by simp]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [pow_add, ← hNat, Nat.cast_mul]
  field_simp [hd, show (n.factorial : ℝ) ≠ 0 by exact_mod_cast n.factorial_ne_zero]

/-- Expectation obtained by first drawing a Poisson list count, then
independent lists with common law `μ`. -/
def scatteringTrialPoissonListExpectation (μ : Measure A) (r : ℝ≥0)
    (g : ∀ n : ℕ, (Fin n → A) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' n, scatteringTrialPoissonWeight r n * ∫⁻ x, g n x ∂Measure.pi (fun _ ↦ μ)

/-- Expectation of an ordered `k`-list mark. A contribution is specified
for each injection of the ordered marked lists into the whole family. -/
def scatteringTrialPoissonMarkedExpectation (μ : Measure A) (r : ℝ≥0) (k : ℕ)
    (F : ∀ n : ℕ, (Fin k ↪ Fin (k + n)) → (Fin (k + n) → A) → ℝ≥0∞) : ℝ≥0∞ := by
  classical
  exact ∑' n, scatteringTrialPoissonWeight r (k + n) *
    ∫⁻ x, ∑ e : Fin k ↪ Fin (k + n), F n e x ∂Measure.pi (fun _ ↦ μ)

theorem scatteringTrialPoissonListExpectation_one (μ : Measure A) [IsProbabilityMeasure μ] (r : ℝ≥0) :
    scatteringTrialPoissonListExpectation μ r (fun _ _ ↦ 1) = 1 := by
  simp only [scatteringTrialPoissonListExpectation, lintegral_const, measure_univ, mul_one,
    scatteringTrialPoissonWeight]
  have hPairwise : Pairwise (fun i j : ℕ ↦ Disjoint ({i} : Set ℕ) {j}) := fun _ _ h ↦ by simpa using h
  have hUniv : (⋃ n : ℕ, ({n} : Set ℕ)) = Set.univ := by ext n; simp
  rw [← measure_iUnion hPairwise (fun _ ↦ measurableSet_singleton _), hUniv, measure_univ]

/-- A labelled family of finitely many lists. -/
abbrev ScatteringTrialListFamily (A : Type*) := Σ n : ℕ, Fin n → A

/-- The compound Poisson law, on a space recording the list count and
the lists drawn independently given that count. -/
def scatteringTrialPoissonListMeasure (μ : Measure A) (r : ℝ≥0) : Measure (ScatteringTrialListFamily A) :=
  Measure.sum fun n ↦ scatteringTrialPoissonWeight r n •
    (Measure.pi (fun _ : Fin n ↦ μ)).map (Sigma.mk n)

theorem lintegral_scatteringTrialPoissonListMeasure (μ : Measure A) (r : ℝ≥0)
    {f : ScatteringTrialListFamily A → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂scatteringTrialPoissonListMeasure μ r) =
      scatteringTrialPoissonListExpectation μ r (fun n x ↦ f ⟨n, x⟩) := by
  rw [scatteringTrialPoissonListMeasure, lintegral_sum_measure, scatteringTrialPoissonListExpectation]
  apply tsum_congr
  intro n
  have hm : Measurable (@Sigma.mk ℕ (fun j ↦ Fin j → A) n) := Measurable.of_le_map (iInf_le _ n)
  rw [lintegral_smul_measure, smul_eq_mul, lintegral_map hf hm]

instance (μ : Measure A) [IsProbabilityMeasure μ] (r : ℝ≥0) :
    IsProbabilityMeasure (scatteringTrialPoissonListMeasure μ r) := by
  constructor
  simpa only [lintegral_const, one_mul] using
    (lintegral_scatteringTrialPoissonListMeasure μ r (f := fun _ ↦ 1) measurable_const).trans
      (scatteringTrialPoissonListExpectation_one μ r)

/-- The sum of marked contributions on a list family with its own list
count. An embedding chooses the ordered marked lists. -/
def scatteringTrialMarkSum (k : ℕ)
    (F : ∀ n : ℕ, (Fin k ↪ Fin n) → (Fin n → A) → ℝ≥0∞) (x : ScatteringTrialListFamily A) : ℝ≥0∞ := by
  classical
  exact ∑ e : Fin k ↪ Fin x.1, F x.1 e x.2

theorem scatteringTrialPoissonMarkedExpectation_eq_listExpectation (μ : Measure A) (r : ℝ≥0) (k : ℕ)
    (F : ∀ n : ℕ, (Fin k ↪ Fin n) → (Fin n → A) → ℝ≥0∞) :
    scatteringTrialPoissonMarkedExpectation μ r k (fun n ↦ F (k + n)) =
      scatteringTrialPoissonListExpectation μ r (fun n x ↦ scatteringTrialMarkSum k F ⟨n, x⟩) := by
  classical
  let a (n : ℕ) := scatteringTrialPoissonWeight r n *
    ∫⁻ x, scatteringTrialMarkSum k F ⟨n, x⟩ ∂Measure.pi (fun _ ↦ μ)
  have hZero (n : ℕ) (hn : n < k) : a n = 0 := by
    have hx (x : Fin n → A) : scatteringTrialMarkSum k F ⟨n, x⟩ = 0 := by
      unfold scatteringTrialMarkSum
      apply Finset.sum_eq_zero
      intro e _
      have hc := Fintype.card_le_of_embedding e
      simp only [Fintype.card_fin] at hc
      exact (hn.not_ge hc).elim
    simp only [a, hx, lintegral_zero, mul_zero]
  have hSumZero : (∑ n ∈ Finset.range k, a n) = 0 :=
    Finset.sum_eq_zero fun n hn ↦ hZero n (Finset.mem_range.mp hn)
  have hTail : (∑' n, a (n + k)) = ∑' n, a n := by
    have hs : Summable (fun n : ℕ ↦ a (n + k)) := ENNReal.summable
    have h := (HasSum.sum_range_add (f := a) (k := k) hs.hasSum).tsum_eq.symm
    simpa only [hSumZero, zero_add] using h
  calc
    _ = ∑' n, a (k + n) := rfl
    _ = ∑' n, a (n + k) := tsum_congr fun n ↦ congrArg a (Nat.add_comm k n)
    _ = ∑' n, a n := hTail
    _ = _ := rfl

/-- The ordered marked expectation is the integral of the marked sum
on the compound Poisson configuration space. -/
theorem lintegral_scatteringTrialMarkSum (μ : Measure A) (r : ℝ≥0) (k : ℕ)
    (F : ∀ n : ℕ, (Fin k ↪ Fin n) → (Fin n → A) → ℝ≥0∞) (hF : Measurable (scatteringTrialMarkSum k F)) :
    (∫⁻ x, scatteringTrialMarkSum k F x ∂scatteringTrialPoissonListMeasure μ r) =
      scatteringTrialPoissonMarkedExpectation μ r k (fun n ↦ F (k + n)) :=
  (lintegral_scatteringTrialPoissonListMeasure μ r hF).trans
    (scatteringTrialPoissonMarkedExpectation_eq_listExpectation μ r k F).symm

/-- After summing over all ordered selections of `k` lists, a product of
the selected-list cost and a function of the remaining lists factors under
the Poisson law. -/
theorem scatteringTrialPoissonMarkedExpectation_product (μ : Measure A) [IsProbabilityMeasure μ]
    (r : ℝ≥0) (k : ℕ) {f : (Fin k → A) → ℝ≥0∞} (hf : Measurable f)
    {g : ∀ n : ℕ, (Fin n → A) → ℝ≥0∞} (hg : ∀ n, Measurable (g n)) :
    scatteringTrialPoissonMarkedExpectation μ r k
      (fun n e x ↦ f (x ∘ e) * g n (scatteringTrialDeleteLists e x)) =
      ((r : ℝ≥0∞) ^ k * ∫⁻ x, f x ∂Measure.pi (fun _ ↦ μ)) *
        scatteringTrialPoissonListExpectation μ r g := by
  classical
  let S : ℝ≥0∞ := ∫⁻ x, f x ∂Measure.pi (fun _ ↦ μ)
  let R (n : ℕ) : ℝ≥0∞ := ∫⁻ x, g n x ∂Measure.pi (fun _ ↦ μ)
  have hSingle (n : ℕ) (e : Fin k ↪ Fin (k + n)) :
      (∫⁻ x, f (x ∘ e) * g n (scatteringTrialDeleteLists e x) ∂Measure.pi (fun _ ↦ μ)) = S * R n := by
    have hPres := measurePreserving_scatteringTrialSplitLists μ e
    have hMeas : Measurable (fun y : (Fin k → A) × (Fin n → A) ↦ f y.1 * g n y.2) := by fun_prop
    calc
      _ = ∫⁻ y : (Fin k → A) × (Fin n → A), f y.1 * g n y.2
          ∂Measure.map (scatteringTrialSplitLists e) (Measure.pi fun _ ↦ μ) :=
        (lintegral_map hMeas hPres.measurable).symm
      _ = S * R n := by rw [hPres.map_eq, lintegral_prod_mul hf.aemeasurable (hg n).aemeasurable]
  have hSum (n : ℕ) :
      (∫⁻ x, ∑ e : Fin k ↪ Fin (k + n), f (x ∘ e) * g n (scatteringTrialDeleteLists e x)
        ∂Measure.pi (fun _ ↦ μ)) = ((k + n).descFactorial k : ℝ≥0∞) * (S * R n) := by
    have hMeas (e : Fin k ↪ Fin (k + n)) :
        Measurable (fun x : Fin (k + n) → A ↦ f (x ∘ e) * g n (scatteringTrialDeleteLists e x)) := by
      have hMeas' : Measurable (fun y : (Fin k → A) × (Fin n → A) ↦ f y.1 * g n y.2) := by fun_prop
      exact hMeas'.comp (measurePreserving_scatteringTrialSplitLists μ e).measurable
    rw [lintegral_finsetSum _ (fun e _ ↦ hMeas e)]
    simp only [hSingle, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_embedding_eq, Fintype.card_fin]
  unfold scatteringTrialPoissonMarkedExpectation scatteringTrialPoissonListExpectation
  simp_rw [hSum, ← mul_assoc, scatteringTrialPoissonWeight_mul_descFactorial]
  change (∑' n, (r : ℝ≥0∞) ^ k * scatteringTrialPoissonWeight r n * S * R n) =
    ((r : ℝ≥0∞) ^ k * S) * ∑' n, scatteringTrialPoissonWeight r n * R n
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr (fun n ↦ by ac_rfl)

/-- Poisson deletion bound for any nonnegative marked contribution. The
pointwise bound in `hF` is obtained for the Jastrow multiplier by dropping
the rest of every list that contains a selected particle. -/
theorem scatteringTrialPoissonMarkedExpectation_le (μ : Measure A) [IsProbabilityMeasure μ]
    (r : ℝ≥0) (k : ℕ) {f : (Fin k → A) → ℝ≥0∞} (hf : Measurable f)
    {g : ∀ n : ℕ, (Fin n → A) → ℝ≥0∞} (hg : ∀ n, Measurable (g n))
    {F : ∀ n : ℕ, (Fin k ↪ Fin (k + n)) → (Fin (k + n) → A) → ℝ≥0∞}
    (hF : ∀ n e x, F n e x ≤ f (x ∘ e) * g n (scatteringTrialDeleteLists e x)) :
    scatteringTrialPoissonMarkedExpectation μ r k F ≤
      scatteringTrialPoissonListExpectation μ r g *
        scatteringTrialPoissonMarkedExpectation μ r k (fun _ e x ↦ f (x ∘ e)) := by
  classical
  have hUpper := scatteringTrialPoissonMarkedExpectation_product μ r k hf hg
  have hUnweighted := scatteringTrialPoissonMarkedExpectation_product
    μ r k hf (g := fun _ _ ↦ 1) (fun _ ↦ measurable_const)
  rw [scatteringTrialPoissonListExpectation_one] at hUnweighted
  simp only [mul_one] at hUnweighted
  rw [hUnweighted, mul_comm (scatteringTrialPoissonListExpectation μ r g), ← hUpper]
  unfold scatteringTrialPoissonMarkedExpectation
  exact ENNReal.tsum_le_tsum fun n ↦ mul_le_mul_of_nonneg_left (lintegral_mono (fun x ↦
    Finset.sum_le_sum fun e _ ↦ hF n e x)) zero_le

end
end BoseEinstein
