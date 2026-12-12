import BoseEinstein.LocalScatteringObservableSectors
import BoseEinstein.Diagonal
import BoseEinstein.LocalStateCompactness

/-!
# Number cutoffs of the local observable

A number cutoff is a bounded block operator on the direct sum of the
position sectors. Its expectation is continuous in the trace norm used
for local states.
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace Topology

noncomputable section

variable {H : ℕ → Type*} [∀ n, NormedAddCommGroup (H n)] [∀ n, InnerProductSpace ℂ (H n)]

/-- The bounded number truncation of a positive or unbounded family of
sector operators. -/
def numberSectorTruncation (A : ∀ n, H n →L[ℂ] H n) (K : ℕ) {C : ℝ}
    (hC : 0 ≤ C) (hA : ∀ n ≤ K, ‖A n‖ ≤ C) : lp H 2 →L[ℂ] lp H 2 :=
  lp.mapCLM 2 (fun n ↦ if n ≤ K then A n else 0) hC fun n ↦ by
    split_ifs with hn
    · exact hA n hn
    · simpa only [norm_zero] using hC

@[simp] theorem numberSectorTruncation_apply (A : ∀ n, H n →L[ℂ] H n) (K : ℕ) {C : ℝ}
    (hC : 0 ≤ C) (hA : ∀ n ≤ K, ‖A n‖ ≤ C) (u : lp H 2) (n : ℕ) :
    numberSectorTruncation A K hC hA u n = if n ≤ K then A n (u n) else 0 := by
  change (if n ≤ K then A n else 0) (u n) = _
  split_ifs <;> rfl

theorem norm_numberSectorTruncation_le (A : ∀ n, H n →L[ℂ] H n) (K : ℕ) {C : ℝ}
    (hC : 0 ≤ C) (hA : ∀ n ≤ K, ‖A n‖ ≤ C) :
    ‖numberSectorTruncation A K hC hA‖ ≤ C :=
  lp.norm_mapCLM_le 2 (fun n ↦ if n ≤ K then A n else 0) hC fun n ↦ by
    split_ifs with hn
    · exact hA n hn
    · simpa only [norm_zero] using hC

theorem numberSectorTruncation_quadratic (A : ∀ n, H n →L[ℂ] H n) (K : ℕ) {C : ℝ}
    (hC : 0 ≤ C) (hA : ∀ n ≤ K, ‖A n‖ ≤ C) (u : lp H 2) :
    ⟪u, numberSectorTruncation A K hC hA u⟫_ℂ =
      ∑ n ∈ Finset.range (K + 1), ⟪u n, A n (u n)⟫_ℂ := by
  rw [lp.inner_eq_tsum, tsum_eq_sum (s := Finset.range (K + 1))]
  · apply Finset.sum_congr rfl
    intro n hn
    rw [numberSectorTruncation_apply, ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))]
  · intro n hn
    have h : ¬ n ≤ K := fun h ↦ hn (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr h))
    simp [h]

/-- Positivity is preserved by truncation. -/
theorem numberSectorTruncation_nonneg (A : ∀ n, H n →L[ℂ] H n)
    (hPos : ∀ n (v : H n), 0 ≤ (⟪v, A n v⟫_ℂ).re) (K : ℕ) {C : ℝ}
    (hC : 0 ≤ C) (hA : ∀ n ≤ K, ‖A n‖ ≤ C) (u : lp H 2) :
    0 ≤ (⟪u, numberSectorTruncation A K hC hA u⟫_ℂ).re := by
  rw [numberSectorTruncation_quadratic, Complex.re_sum]
  exact Finset.sum_nonneg fun n _ ↦ hPos n (u n)

/-- Expectations of a bounded operator converge with the local states in
the norm on the trace-class subspace of bounded expectations. -/
theorem tendsto_localExpectation_boundedObservable {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {α : Type*} {l : Filter α}
    {ρ : α → LocalExpectation E} {ρ₀ : LocalExpectation E} (hρ : Tendsto ρ l (𝓝 ρ₀))
    (A : E →L[ℂ] E) :
    Tendsto (fun n ↦ ENNReal.ofReal (ρ n A).re) l (𝓝 (ENNReal.ofReal (ρ₀ A).re)) := by
  exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (Complex.continuous_re.continuousAt.tendsto.comp
      (((ContinuousLinearMap.apply ℂ ℂ A).continuous.continuousAt.tendsto).comp hρ))

/-- The full nonnegative expectation is bounded from below by the
supremum of the limiting truncated expectations. -/
theorem iSup_localExpectation_le_liminf_of_truncations {E I : Type*} {filt : Filter I} [NeBot filt]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ρ : I → LocalExpectation E} {ρ₀ : LocalExpectation E} (hρ : Tendsto ρ filt (𝓝 ρ₀))
    (A : ℕ → E →L[ℂ] E) (G : I → ℝ≥0∞)
    (hG : ∀ K, ∀ᶠ n in filt, ENNReal.ofReal (ρ n (A K)).re ≤ G n) :
    (⨆ K, ENNReal.ofReal (ρ₀ (A K)).re) ≤ liminf G filt := by
  refine iSup_le fun K ↦ ?_
  rw [← (tendsto_localExpectation_boundedObservable hρ (A K)).liminf_eq]
  exact liminf_le_liminf (hG K)

variable {X : Type*} [MeasurableSpace X]
  (μ : Measure X) [IsFiniteMeasure μ]
  (K : X × X → ℂ) (Q : Set X) (D : Set (X × X))
  (hK : Measurable K) (hQ : MeasurableSet Q) (hD : MeasurableSet D)
  (C : ℝ≥0) (hC : ∀ y, (∫⁻ x, ‖K (x, y)‖ₑ ^ 2 ∂μ) ≤ (C : ℝ≥0∞) ^ 2)

abbrev ShellSector (μ : Measure X) (n : ℕ) : Type _ := Lp ℂ 2 (shellConfigurationMeasure μ (Fin n))

private theorem norm_isolatedShellSectorOperator_le_of_le (N : ℕ) :
    ∀ n ≤ N, ‖isolatedShellSectorOperator (ι := Fin n) μ K Q D hK hQ hD C hC‖ ≤
      (N : ℝ) * (N - 1 : ℕ) * (C : ℝ) ^ 2 := by
  intro n hn
  refine (norm_isolatedShellSectorOperator_le μ K Q D hK hQ hD C hC).trans ?_
  simp only [Fintype.card_fin]
  gcongr

/-- The bounded shell observable supported on local particle counts at
most `N`. To work in a spatial region, use its restricted volume for `μ`. -/
def isolatedShellTruncation (N : ℕ) : lp (ShellSector μ) 2 →L[ℂ] lp (ShellSector μ) 2 :=
  numberSectorTruncation (fun n ↦ isolatedShellSectorOperator (ι := Fin n) μ K Q D hK hQ hD C hC)
    N (by positivity) (norm_isolatedShellSectorOperator_le_of_le μ K Q D hK hQ hD C hC N)

theorem norm_isolatedShellTruncation_le (N : ℕ) :
    ‖isolatedShellTruncation μ K Q D hK hQ hD C hC N‖ ≤ (N : ℝ) * (N - 1 : ℕ) * (C : ℝ) ^ 2 :=
  norm_numberSectorTruncation_le _ _ _ _

theorem isolatedShellTruncation_quadratic (N : ℕ) (u : lp (ShellSector μ) 2) :
    ⟪u, isolatedShellTruncation μ K Q D hK hQ hD C hC N u⟫_ℂ =
      ∑ n ∈ Finset.range (N + 1),
        ⟪u n, isolatedShellSectorOperator μ K Q D hK hQ hD C hC (u n)⟫_ℂ :=
  numberSectorTruncation_quadratic _ _ _ _ _

theorem isolatedShellTruncation_nonneg (N : ℕ) (u : lp (ShellSector μ) 2) :
    0 ≤ (⟪u, isolatedShellTruncation μ K Q D hK hQ hD C hC N u⟫_ℂ).re := by
  apply numberSectorTruncation_nonneg
  intro n v
  rw [isolatedShellSectorOperator_quadratic]
  positivity

end
end BoseEinstein
