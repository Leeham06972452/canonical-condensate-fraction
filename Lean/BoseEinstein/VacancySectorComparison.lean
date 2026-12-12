import BoseEinstein.HardSphereVacancyClassRatio
import BoseEinstein.VacancyCountDistribution

/-!
# Summing singleton insertions and deletions across physical count classes
-/

namespace BoseEinstein

open MeasureTheory
open scoped ENNReal

noncomputable section

set_option maxHeartbeats 1450000 in
private theorem sum_vacancyClassTransfer_le_partitionFunction {I : Type*} [Fintype I]
    (b : Box) (a : {a : ℝ // 0 < a}) (T : Temperature) (m n : ℕ) (z : I → Torus b.side)
    (hZ : 0 < interactionPartitionFunction (b.withParticles n) (.hardSphere a) T)
    (hw : 0 < confinedVacancyWeight b a T)
    (S : Finset (ℕ × ℕ)) (F : ℕ × ℕ → ℕ × ℕ) (hF : Set.InjOn F ↑S)
    (hRatio : ∀ q ∈ S,
      let w := confinedVacancyWeight b a T
      (vacancyCountMass (b.withParticles n) a T z (F q).1 (F q).2).toReal /
        singletonClassWeight (F q).1 (F q).2 w =
      (vacancyCountMass (b.withParticles m) a T z q.1 q.2).toReal /
        singletonClassWeight q.1 q.2 w) :
    let w := confinedVacancyWeight b a T
    (∑ q ∈ S, (singletonClassWeight (F q).1 (F q).2 w / singletonClassWeight q.1 q.2 w) *
      (vacancyCountMass (b.withParticles m) a T z q.1 q.2).toReal) ≤
        interactionPartitionFunction (b.withParticles n) (.hardSphere a) T := by
  classical
  intro w
  let A := b.withParticles m
  let B := b.withParticles n
  have hWeight (i j : ℕ) : singletonClassWeight i j w ≠ 0 :=
    (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (pow_pos hw j)).ne'
  let M (q : ℕ × ℕ) := (vacancyCountMass A a T z q.1 q.2).toReal
  let N (q : ℕ × ℕ) := (vacancyCountMass B a T z q.1 q.2).toReal
  let W (q : ℕ × ℕ) := singletonClassWeight q.1 q.2 w
  have hTransfer (q : ℕ × ℕ) (hq : q ∈ S) : (W (F q) / W q) * M q = N (F q) := by
    have h : N (F q) / W (F q) = M q / W q := hRatio q hq
    calc
      _ = (M q / W q) * W (F q) := by ring
      _ = (N (F q) / W (F q)) * W (F q) := by rw [h]
      _ = _ := div_mul_cancel₀ _ (hWeight (F q).1 (F q).2)
  change (∑ q ∈ S, (W (F q) / W q) * M q) ≤ _
  have hSum : (∑ q ∈ S, (W (F q) / W q) * M q) = ∑ q ∈ S.image F, N q := by
    rw [Finset.sum_image hF]
    exact Finset.sum_congr rfl hTransfer
  rw [hSum]
  exact sum_vacancyCountMass_toReal_le_partitionFunction B a T z hZ (S.image F)

theorem hardSphere_sum_vacancyClass_insert_le_partitionFunction {I : Type*} [Fintype I]
    (b : Box) (a : {a : ℝ // 0 < a}) (T : Temperature) (m : ℕ) (z : I → Torus b.side)
    (hSep : ∀ c d, c ≠ d → 10 * a.val ≤ torusDistance b.side (z c) (z d))
    (hw : 0 < confinedVacancyWeight b a T) (k : ℕ)
    (hZ : ∀ i ≤ k, 0 < interactionPartitionFunction (b.withParticles (m + i)) (.hardSphere a) T)
    (S : Finset (ℕ × ℕ)) (hU : ∀ q ∈ S, k ≤ q.1) :
    let w := confinedVacancyWeight b a T
    (∑ q ∈ S, (singletonClassWeight (q.1 - k) (q.2 + k) w / singletonClassWeight q.1 q.2 w) *
      (vacancyCountMass (b.withParticles m) a T z q.1 q.2).toReal) ≤
        interactionPartitionFunction (b.withParticles (m + k)) (.hardSphere a) T := by
  let F (q : ℕ × ℕ) := (q.1 - k, q.2 + k)
  have hF : Set.InjOn F ↑S := by
    intro p hp q hq h
    have hp' := hU p hp
    have hq' := hU q hq
    have h₁ : p.1 - k = q.1 - k := congrArg Prod.fst h
    have h₂ : p.2 + k = q.2 + k := congrArg Prod.snd h
    exact Prod.ext (by omega) (by omega)
  exact sum_vacancyClassTransfer_le_partitionFunction b a T m (m + k) z (hZ k le_rfl) hw S F hF
    (fun q hq ↦ hardSphere_vacancyCountMass_div_classWeight_add b a T m z hSep hw q.1 q.2 k (hU q hq) hZ)

theorem hardSphere_sum_vacancyClass_delete_le_partitionFunction {I : Type*} [Fintype I]
    (b : Box) (a : {a : ℝ // 0 < a}) (T : Temperature) (m : ℕ) (z : I → Torus b.side)
    (hSep : ∀ c d, c ≠ d → 10 * a.val ≤ torusDistance b.side (z c) (z d))
    (hw : 0 < confinedVacancyWeight b a T) (k : ℕ) (hm : k ≤ m)
    (hZ : ∀ i ≤ k, 0 < interactionPartitionFunction (b.withParticles (m - k + i)) (.hardSphere a) T)
    (S : Finset (ℕ × ℕ)) (hJ : ∀ q ∈ S, k ≤ q.2) :
    let w := confinedVacancyWeight b a T
    (∑ q ∈ S, (singletonClassWeight (q.1 + k) (q.2 - k) w / singletonClassWeight q.1 q.2 w) *
      (vacancyCountMass (b.withParticles m) a T z q.1 q.2).toReal) ≤
        interactionPartitionFunction (b.withParticles (m - k)) (.hardSphere a) T := by
  let F (q : ℕ × ℕ) := (q.1 + k, q.2 - k)
  have hF : Set.InjOn F ↑S := by
    intro p hp q hq h
    have hp' := hJ p hp
    have hq' := hJ q hq
    have h₁ : p.1 + k = q.1 + k := congrArg Prod.fst h
    have h₂ : p.2 - k = q.2 - k := congrArg Prod.snd h
    exact Prod.ext (by omega) (by omega)
  have hPos : 0 < interactionPartitionFunction (b.withParticles (m - k)) (.hardSphere a) T := by
    simpa only [Nat.add_zero] using hZ 0 (Nat.zero_le _)
  exact sum_vacancyClassTransfer_le_partitionFunction b a T m (m - k) z hPos hw S F hF
    (fun q hq ↦ hardSphere_vacancyCountMass_div_classWeight_sub b a T m z hSep hw q.1 q.2 k hm (hJ q hq) hZ)

end
end BoseEinstein
