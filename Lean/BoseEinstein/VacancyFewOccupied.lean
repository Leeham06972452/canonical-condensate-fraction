import BoseEinstein.VacancySectorComparison

/-!
# Many vacancies and few occupied sites force a large insertion ratio
-/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- A common lower bound on the gain of each insertion gives a power
lower bound on the class weight, including classes with zero occupancy. -/
theorem singletonClassWeight_insert_ge_mul_pow {u j k : ℕ} {w l : ℝ}
    (hw : 0 ≤ w) (hl : 0 ≤ l) (hk : k ≤ u)
    (h : l * ((j + k : ℕ) : ℝ) ≤ w * ((u - k : ℕ) : ℝ)) :
    l ^ k * singletonClassWeight u j w ≤ singletonClassWeight (u - k) (j + k) w := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k ≤ u := Nat.le_of_succ_le hk
    have hJ : ((j + k : ℕ) : ℝ) ≤ ((j + k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (j + k)
    have hU : ((u - (k + 1) : ℕ) : ℝ) ≤ ((u - k : ℕ) : ℝ) := by exact_mod_cast (by omega : u - (k + 1) ≤ u - k)
    have h' : l * ((j + k : ℕ) : ℝ) ≤ w * ((u - k : ℕ) : ℝ) :=
      (mul_le_mul_of_nonneg_left hJ hl).trans (h.trans (mul_le_mul_of_nonneg_left hU hw))
    have hStep := singletonClassWeight_step (u - (k + 1)) (j + k) w
    have hU' : u - (k + 1) + 1 = u - k := by omega
    rw [hU'] at hStep
    let d : ℝ := ((j + k + 1 : ℕ) : ℝ)
    have hd : 0 < d := Nat.cast_pos.mpr (Nat.succ_pos _)
    let A := singletonClassWeight (u - k) (j + k) w
    let B := singletonClassWeight (u - (k + 1)) (j + k + 1) w
    have hA : 0 ≤ A := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hw _)
    have hNext : l * A ≤ B := by
      apply (mul_le_mul_iff_of_pos_right hd).mp
      calc
        _ = (l * d) * A := by ring
        _ ≤ (w * ((u - k : ℕ) : ℝ)) * A := mul_le_mul_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_left hU hw)) hA
        _ = _ := hStep.symm.trans (mul_comm _ _)
    calc
      _ = l * (l ^ k * singletonClassWeight u j w) := by rw [pow_succ]; ring
      _ ≤ l * A := mul_le_mul_of_nonneg_left (ih hk' h') hl
      _ ≤ B := hNext
      _ = _ := by
        change singletonClassWeight (u - (k + 1)) (j + k + 1) w = singletonClassWeight (u - (k + 1)) (j + (k + 1)) w
        rw [Nat.add_assoc]

set_option maxHeartbeats 2000000 in
/-- On a set with many vacancies and few occupied sites, inserting
singletons at these vacancies transfers the entire mass of the set
with the indicated multiplicative gain. -/
theorem hardSphere_lowOccupied_probability_mul_pow_le {I : Type*} [Fintype I]
    (b : Box) (a : {a : ℝ // 0 < a}) (T : Temperature) (m : ℕ) (z : I → Torus b.side)
    (hSep : ∀ c d, c ≠ d → 10 * a.val ≤ torusDistance b.side (z c) (z d))
    (hw : 0 < confinedVacancyWeight b a T)
    (k : ℕ) (hZ : ∀ i ≤ k, 0 < interactionPartitionFunction (b.withParticles (m + i)) (.hardSphere a) T)
    {U₀ J₀ l : ℝ} (hl : 0 ≤ l) (hk : (k : ℝ) ≤ U₀)
    (hGain : l * (J₀ + k) ≤ confinedVacancyWeight b a T * (U₀ - k)) :
    let A := b.withParticles m
    let B := b.withParticles (m + k)
    let t := T.val⁻¹ / 2
    l ^ k * (canonicalLoopMeasure A (.hardSphere a) T).real
        {p | U₀ ≤ ((vacantSites A t (2 * a.val) z p).card : ℝ) ∧
          ((occupiedVacancySites A a.val t z p).card : ℝ) ≤ J₀} ≤
      interactionPartitionFunction B (.hardSphere a) T / interactionPartitionFunction A (.hardSphere a) T := by
  classical
  intro A B t
  let μ := canonicalLoopMeasure A (.hardSphere a) T
  let w := confinedVacancyWeight b a T
  let Z₁ := interactionPartitionFunction A (.hardSphere a) T
  let Z₂ := interactionPartitionFunction B (.hardSphere a) T
  have hZ₁ : 0 < Z₁ := by simpa only [Nat.add_zero] using hZ 0 (Nat.zero_le _)
  let F := vacancySiteCounts A a.val t z
  let P (q : ℕ × ℕ) := U₀ ≤ (q.1 : ℝ) ∧ (q.2 : ℝ) ≤ J₀
  let S := ((Finset.range (Fintype.card I + 1)) ×ˢ (Finset.range (Fintype.card I + 1))).filter P
  let E := {p : CanonicalLoopSample A | P (F p)}
  have hSet : F ⁻¹' (↑S : Set (ℕ × ℕ)) = E := by
    ext p
    have hU : (F p).1 ≤ Fintype.card I := Finset.card_le_univ _
    have hJ : (F p).2 ≤ Fintype.card I := Finset.card_le_univ _
    change F p ∈ S ↔ P (F p)
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨And.right, fun h ↦ ⟨⟨Nat.lt_succ_of_le hU, Nat.lt_succ_of_le hJ⟩, h⟩⟩
  have hK (q : ℕ × ℕ) (hq : q ∈ S) : k ≤ q.1 := by
    have h : (k : ℝ) ≤ q.1 := hk.trans ((Finset.mem_filter.mp hq).2.1)
    exact_mod_cast h
  have hRatio (q : ℕ × ℕ) (hq : q ∈ S) :
      l ^ k ≤ singletonClassWeight (q.1 - k) (q.2 + k) w / singletonClassWeight q.1 q.2 w := by
    have hP := (Finset.mem_filter.mp hq).2
    have hW : 0 < singletonClassWeight q.1 q.2 w :=
      mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (pow_pos hw q.2)
    apply (le_div_iff₀ hW).mpr
    have h := singletonClassWeight_insert_ge_mul_pow (j := q.2) hw.le hl (hK q hq)
    apply h
    rw [Nat.cast_add, Nat.cast_sub (hK q hq)]
    exact (mul_le_mul_of_nonneg_left (add_le_add hP.2 (le_rfl (a := (k : ℝ)))) hl).trans
      (hGain.trans (mul_le_mul_of_nonneg_left (sub_le_sub hP.1 (le_rfl (a := (k : ℝ)))) hw.le))
  have hMass := sum_vacancyCountMass_toReal A a T z hZ₁ S
  change (∑ q ∈ S, (vacancyCountMass A a T z q.1 q.2).toReal) = Z₁ * μ.real (F ⁻¹' ↑S) at hMass
  rw [hSet] at hMass
  change l ^ k * μ.real E ≤ Z₂ / Z₁
  apply (le_div_iff₀ hZ₁).mpr
  calc
    _ = l ^ k * (Z₁ * μ.real E) := by ring
    _ = ∑ q ∈ S, l ^ k * (vacancyCountMass A a T z q.1 q.2).toReal := by rw [← hMass, Finset.mul_sum]
    _ ≤ _ := (Finset.sum_le_sum (fun q hq ↦ mul_le_mul_of_nonneg_right (hRatio q hq) ENNReal.toReal_nonneg)).trans
      (hardSphere_sum_vacancyClass_insert_le_partitionFunction b a T m z hSep hw k hZ S hK)

end
end BoseEinstein
