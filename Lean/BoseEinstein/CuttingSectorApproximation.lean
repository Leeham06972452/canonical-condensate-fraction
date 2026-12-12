import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# Finite number-sector mixtures for tiling

A normalized number-sector mixture can be truncated while preserving its
first moment and finite weighted cost to any prescribed accuracy. Rounding
the proportions to whole cells then costs a bounded number of cells.
-/

namespace BoseEinstein

open Filter
open scoped BigOperators Topology

noncomputable section

private theorem tendsto_truncated_sector_average {p f : ℕ → ℝ} {E : ℝ}
    (hP : HasSum p 1) (hE : HasSum (fun n ↦ p n * f n) E) :
    Tendsto (fun M : ℕ ↦ (∑ n ∈ Finset.range M, p n * f n) /
      (∑ n ∈ Finset.range M, p n)) atTop (𝓝 E) := by
  have h := hE.tendsto_sum_nat.div hP.tendsto_sum_nat one_ne_zero
  change Tendsto (fun M : ℕ ↦ (∑ n ∈ Finset.range M, p n * f n) /
    (∑ n ∈ Finset.range M, p n)) atTop (𝓝 (E / 1)) at h
  rwa [div_one] at h

/-- Finite truncation preserves the occupied sector support and controls
both the number and the cost. -/
theorem exists_numberSector_truncation_with_support {p f : ℕ → ℝ} {m E : ℝ} {ε : ℝ}
    (hp : ∀ n, 0 ≤ p n) (hP : HasSum p 1) (hε : 0 < ε)
    (hMean : HasSum (fun n ↦ p n * (n : ℝ)) m)
    (hEnergy : HasSum (fun n ↦ p n * f n) E) :
    ∃ M : ℕ, ∃ q : Fin M → ℝ, 0 < M ∧ (∀ i, 0 ≤ q i) ∧ (∑ i, q i) = 1 ∧
      |(∑ i, q i * (i.val : ℝ)) - m| < ε ∧
      |(∑ i, q i * f i.val) - E| < ε ∧ (∀ i, 0 < q i → 0 < p i.val) := by
  let S (M : ℕ) := ∑ n ∈ Finset.range M, p n
  have hS : ∀ᶠ M in atTop, 0 < S M :=
    (tendsto_order.1 hP.tendsto_sum_nat).1 0 zero_lt_one
  have hm := (Metric.tendsto_nhds.mp (tendsto_truncated_sector_average hP hMean)) ε hε
  have hE := (Metric.tendsto_nhds.mp (tendsto_truncated_sector_average hP hEnergy)) ε hε
  have h : ∀ᶠ M in atTop, 0 < M ∧ 0 < S M ∧
      dist ((∑ n ∈ Finset.range M, p n * (n : ℝ)) / S M) m < ε ∧
      dist ((∑ n ∈ Finset.range M, p n * f n) / S M) E < ε := by
    filter_upwards [eventually_gt_atTop (0 : ℕ), hS, hm, hE] with n hn hS hm hE
    exact ⟨hn, hS, hm, hE⟩
  obtain ⟨M, hM, hPos, hm, hE⟩ := h.exists
  let q (i : Fin M) := p i.val / S M
  have hSum : (∑ i, q i) = 1 := by
    unfold q
    rw [← Finset.sum_div, Fin.sum_univ_eq_sum_range p, div_self hPos.ne']
  have hEq (f : ℕ → ℝ) :
      (∑ i : Fin M, q i * f i.val) = (∑ n ∈ Finset.range M, p n * f n) / S M := by
    unfold q
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div, Fin.sum_univ_eq_sum_range (fun n ↦ p n * f n)]
  refine ⟨M, q, hM, fun i ↦ div_nonneg (hp i.val) hPos.le, hSum, ?_, ?_, ?_⟩
  · rw [hEq (fun n ↦ (n : ℝ))]
    simpa only [Real.dist_eq] using hm
  · rw [hEq f]
    simpa only [Real.dist_eq] using hE
  · intro i hi
    simpa only [zero_mul] using (lt_div_iff₀ hPos).1 hi

/-- Finite truncation with simultaneous control of the number and the cost. -/
theorem exists_numberSector_truncation {p f : ℕ → ℝ} {m E : ℝ} {ε : ℝ}
    (hp : ∀ n, 0 ≤ p n) (hP : HasSum p 1) (hε : 0 < ε)
    (hMean : HasSum (fun n ↦ p n * (n : ℝ)) m)
    (hEnergy : HasSum (fun n ↦ p n * f n) E) :
    ∃ M : ℕ, ∃ q : Fin M → ℝ, 0 < M ∧ (∀ i, 0 ≤ q i) ∧ (∑ i, q i) = 1 ∧
      |(∑ i, q i * (i.val : ℝ)) - m| < ε ∧
      |(∑ i, q i * f i.val) - E| < ε := by
  obtain ⟨M, q, hM, hq, hQ, hm, hE, _⟩ := exists_numberSector_truncation_with_support hp hP hε hMean hEnergy
  exact ⟨M, q, hM, hq, hQ, hm, hE⟩

/-- Zero-weight sectors make no contribution to a finite weighted average. -/
theorem sum_positive_sectorWeights {I : Type*} [Fintype I] {p : I → ℝ}
    [DecidablePred (fun i ↦ 0 < p i)] (hp : ∀ i, 0 ≤ p i) (f : I → ℝ) :
    (∑ i : {i // 0 < p i}, p i.val * f i.val) = ∑ i, p i * f i := by
  let support := Finset.univ.filter (fun i ↦ 0 < p i)
  have hS (i) : i ∈ support ↔ 0 < p i := by simp [support]
  exact (Finset.sum_subtype support hS (fun i ↦ p i * f i)).symm.trans
    (Finset.sum_subset (Finset.filter_subset _ _) (fun i _ hi ↦ by
      rw [le_antisymm (not_lt.1 (fun h ↦ hi ((hS i).2 h))) (hp i), zero_mul]))

/-- Taking floors leaves at most one unused cell per sector, and the
corresponding error in any weighted total is bounded independently of
the total number of cells. -/
theorem exists_rounded_sector_cell_counts {ι : Type*} [Fintype ι]
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hP : ∑ i, p i = 1) (N : ℕ) :
    ∃ n : ι → ℕ, (∑ i, n i) ≤ N ∧ N ≤ (∑ i, n i) + Fintype.card ι ∧
      ∀ f : ι → ℝ, |(∑ i, (n i : ℝ) * f i) - (N : ℝ) * ∑ i, p i * f i| ≤ ∑ i, |f i| := by
  let n (i : ι) := ⌊(N : ℝ) * p i⌋₊
  have hLo (i : ι) : (n i : ℝ) ≤ (N : ℝ) * p i := Nat.floor_le (by positivity [hp i])
  have hHi (i : ι) : (N : ℝ) * p i ≤ (n i : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  have hsumLo : (∑ i, (n i : ℝ)) ≤ N := by
    calc
      _ ≤ ∑ i, (N : ℝ) * p i := Finset.sum_le_sum (fun i _ ↦ hLo i)
      _ = _ := by rw [← Finset.mul_sum, hP, mul_one]
  have hsumHi : (N : ℝ) ≤ (∑ i, (n i : ℝ)) + (Fintype.card ι : ℝ) := by
    calc
      _ = ∑ i, (N : ℝ) * p i := by rw [← Finset.mul_sum, hP, mul_one]
      _ ≤ ∑ i, ((n i : ℝ) + 1) := Finset.sum_le_sum (fun i _ ↦ hHi i)
      _ = _ := by simp [Finset.sum_add_distrib]
  refine ⟨n, by exact_mod_cast hsumLo, by exact_mod_cast hsumHi, ?_⟩
  intro f
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro i _
  have hErr : |(n i : ℝ) - (N : ℝ) * p i| ≤ 1 := by
    rw [abs_of_nonpos (sub_nonpos.mpr (hLo i)), neg_sub]
    linarith [hHi i]
  calc
    _ = |(n i : ℝ) - (N : ℝ) * p i| * |f i| := by
      rw [← abs_mul]
      congr 1
      ring
    _ ≤ _ := mul_le_of_le_one_left (abs_nonneg _) hErr

end
end BoseEinstein
