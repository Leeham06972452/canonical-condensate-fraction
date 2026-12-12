import BoseEinstein.VacancySectorComparison

/-!
# Exponential sector comparisons on extensive count classes
-/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- Logarithmic gain associated with the two isolated-site counts. -/
def vacancyLogGain (w : ℝ) (q : ℕ × ℕ) : ℝ :=
  Real.log (w * (q.1 : ℝ) / (q.2 : ℝ))

private def vacancyCountRegion (n : ℕ) (P : ℕ × ℕ → Prop) : Finset (ℕ × ℕ) := by
  classical
  exact ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))).filter P

private theorem mem_vacancyCountRegion_iff (n : ℕ) (P : ℕ × ℕ → Prop) (q : ℕ × ℕ) :
    q ∈ vacancyCountRegion n P ↔ (q.1 ≤ n ∧ q.2 ≤ n) ∧ P q := by
  classical
  simp only [vacancyCountRegion, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff]

private theorem vacancySiteCounts_preimage_region {I : Type*} [Fintype I] (b : Box) (a t : ℝ)
    (z : I → Torus b.side) (P : ℕ × ℕ → Prop) :
    vacancySiteCounts b a t z ⁻¹' ↑(vacancyCountRegion (Fintype.card I) P) =
      {p | P (vacancySiteCounts b a t z p)} := by
  ext p
  simp only [mem_preimage, Finset.mem_coe, mem_vacancyCountRegion_iff, mem_ofPred_eq]
  exact ⟨And.right, fun hp ↦ ⟨⟨Finset.card_le_univ _, Finset.card_le_univ _⟩, hp⟩⟩

set_option maxHeartbeats 1050000 in
private theorem mul_measure_countRegion_le_partitionRatio {I : Type*} [Fintype I]
    (A B : Box) (a : {a : ℝ // 0 < a}) (T : Temperature) (z : I → Torus A.side)
    (hZ : 0 < interactionPartitionFunction A (.hardSphere a) T)
    (P : ℕ × ℕ → Prop) (g : ℕ × ℕ → ℝ) {c : ℝ}
    (hc : ∀ q ∈ vacancyCountRegion (Fintype.card I) P, c ≤ g q)
    (hSum : (∑ q ∈ vacancyCountRegion (Fintype.card I) P, g q * (vacancyCountMass A a T z q.1 q.2).toReal) ≤
      interactionPartitionFunction B (.hardSphere a) T) :
    c * (canonicalLoopMeasure A (.hardSphere a) T).real
      {p | P (vacancySiteCounts A a.val (T.val⁻¹ / 2) z p)} ≤
        interactionPartitionFunction B (.hardSphere a) T / interactionPartitionFunction A (.hardSphere a) T := by
  let μ := canonicalLoopMeasure A (.hardSphere a) T
  let ZA := interactionPartitionFunction A (.hardSphere a) T
  let ZB := interactionPartitionFunction B (.hardSphere a) T
  let S := vacancyCountRegion (Fintype.card I) P
  let E := {p | P (vacancySiteCounts A a.val (T.val⁻¹ / 2) z p)}
  have hMass := sum_vacancyCountMass_toReal A a T z hZ S
  rw [show vacancySiteCounts A a.val (T.val⁻¹ / 2) z ⁻¹' ↑S = E from
    vacancySiteCounts_preimage_region A a.val (T.val⁻¹ / 2) z P] at hMass
  change c * μ.real E ≤ ZB / ZA
  apply (le_div_iff₀ hZ).mpr
  calc
    _ = c * (ZA * μ.real E) := by ring
    _ = ∑ q ∈ S, c * (vacancyCountMass A a T z q.1 q.2).toReal := by rw [← hMass, Finset.mul_sum]
    _ ≤ _ := (Finset.sum_le_sum (fun q hq ↦ mul_le_mul_of_nonneg_right (hc q hq) ENNReal.toReal_nonneg)).trans hSum

set_option maxHeartbeats 1450000 in
/-- The upper tail of the gain contributes to the partition function
after adding singletons, with the quadratic bound on the binomial ratio. -/
theorem hardSphere_vacancyLogGain_upper_tail_insert_le {I : Type*} [Fintype I]
    (b : Box) (a : {a : ℝ // 0 < a}) (T : Temperature) (m k : ℕ) (z : I → Torus b.side)
    (hSep : ∀ c d, c ≠ d → 10 * a.val ≤ torusDistance b.side (z c) (z d))
    (hw : 0 < confinedVacancyWeight b a T)
    (hZ : ∀ i ≤ k, 0 < interactionPartitionFunction (b.withParticles (m + i)) (.hardSphere a) T)
    {e : ℝ} (he : 0 < e) (hk : 2 * (k : ℝ) ≤ e) (x : ℝ) :
    let A := b.withParticles m
    let w := confinedVacancyWeight b a T
    Real.exp ((k : ℝ) * x - (3 / e) * ((k : ℝ) ^ 2 + k)) *
        (canonicalLoopMeasure A (.hardSphere a) T).real
          {p | let q := vacancySiteCounts A a.val (T.val⁻¹ / 2) z p
            e ≤ (q.1 : ℝ) ∧ e ≤ (q.2 : ℝ) ∧ x ≤ vacancyLogGain w q} ≤
      interactionPartitionFunction (b.withParticles (m + k)) (.hardSphere a) T /
        interactionPartitionFunction A (.hardSphere a) T := by
  intro A w
  let B := b.withParticles (m + k)
  let P (q : ℕ × ℕ) := e ≤ (q.1 : ℝ) ∧ e ≤ (q.2 : ℝ) ∧ x ≤ vacancyLogGain w q
  let g (q : ℕ × ℕ) := singletonClassWeight (q.1 - k) (q.2 + k) w / singletonClassWeight q.1 q.2 w
  let S := vacancyCountRegion (Fintype.card I) P
  have hZ₀ : 0 < interactionPartitionFunction A (.hardSphere a) T := by
    simpa only [Nat.add_zero] using hZ 0 (Nat.zero_le _)
  have hK (q : ℕ × ℕ) (hq : q ∈ S) : 2 * k ≤ q.1 := by
    have hP := ((mem_vacancyCountRegion_iff _ P q).mp hq).2
    exact_mod_cast hk.trans hP.1
  refine mul_measure_countRegion_le_partitionRatio A B a T z hZ₀ P g ?_ ?_
  · intro q hq
    have hP := ((mem_vacancyCountRegion_iff _ P q).mp hq).2
    have h := singletonClassWeight_insert_ge he hw hP.1 hP.2.1 (hK q hq)
    exact (Real.exp_le_exp.mpr (sub_le_sub_right (mul_le_mul_of_nonneg_left hP.2.2 (Nat.cast_nonneg k)) _)).trans h
  · exact hardSphere_sum_vacancyClass_insert_le_partitionFunction b a T m z hSep hw k hZ S
      (fun q hq ↦ by have := hK q hq; omega)

set_option maxHeartbeats 1450000 in
/-- The lower tail of the gain contributes to the partition function
after deleting singletons, with the corresponding binomial ratio. -/
theorem hardSphere_vacancyLogGain_lower_tail_delete_le {I : Type*} [Fintype I]
    (b : Box) (a : {a : ℝ // 0 < a}) (T : Temperature) (m k : ℕ) (z : I → Torus b.side)
    (hSep : ∀ c d, c ≠ d → 10 * a.val ≤ torusDistance b.side (z c) (z d))
    (hw : 0 < confinedVacancyWeight b a T) (hm : k ≤ m)
    (hZ : ∀ i ≤ k, 0 < interactionPartitionFunction (b.withParticles (m - k + i)) (.hardSphere a) T)
    {e : ℝ} (he : 0 < e) (hk : 2 * (k : ℝ) ≤ e) (x : ℝ) :
    let A := b.withParticles m
    let w := confinedVacancyWeight b a T
    Real.exp (-(k : ℝ) * x - (3 / e) * ((k : ℝ) ^ 2 + k)) *
        (canonicalLoopMeasure A (.hardSphere a) T).real
          {p | let q := vacancySiteCounts A a.val (T.val⁻¹ / 2) z p
            e ≤ (q.1 : ℝ) ∧ e ≤ (q.2 : ℝ) ∧ vacancyLogGain w q ≤ x} ≤
      interactionPartitionFunction (b.withParticles (m - k)) (.hardSphere a) T /
        interactionPartitionFunction A (.hardSphere a) T := by
  intro A w
  let B := b.withParticles (m - k)
  let P (q : ℕ × ℕ) := e ≤ (q.1 : ℝ) ∧ e ≤ (q.2 : ℝ) ∧ vacancyLogGain w q ≤ x
  let g (q : ℕ × ℕ) := singletonClassWeight (q.1 + k) (q.2 - k) w / singletonClassWeight q.1 q.2 w
  let S := vacancyCountRegion (Fintype.card I) P
  have hZ₀ : 0 < interactionPartitionFunction A (.hardSphere a) T := by
    simpa only [Nat.sub_add_cancel hm] using hZ k le_rfl
  have hK (q : ℕ × ℕ) (hq : q ∈ S) : 2 * k ≤ q.2 := by
    have hP := ((mem_vacancyCountRegion_iff _ P q).mp hq).2
    exact_mod_cast hk.trans hP.2.1
  refine mul_measure_countRegion_le_partitionRatio A B a T z hZ₀ P g ?_ ?_
  · intro q hq
    have hP := ((mem_vacancyCountRegion_iff _ P q).mp hq).2
    have h := singletonClassWeight_delete_ge he hw hP.1 hP.2.1 (hK q hq)
    exact (Real.exp_le_exp.mpr (sub_le_sub_right
      (mul_le_mul_of_nonpos_left hP.2.2 (neg_nonpos.mpr (Nat.cast_nonneg k))) _)).trans h
  · exact hardSphere_sum_vacancyClass_delete_le_partitionFunction b a T m z hSep hw k hm hZ S
      (fun q hq ↦ by have := hK q hq; omega)

end
end BoseEinstein
