import BoseEinstein.VacancyCountStep
import BoseEinstein.HardSphereToggleWeights

/-!
# Binomial weights of the physical vacancy-count classes
-/

namespace BoseEinstein

open MeasureTheory
open scoped ENNReal

noncomputable section

def confinedVacancyWeight (b : Box) (a : {a : ℝ // 0 < a}) (T : Temperature) : ℝ :=
  let t := T.val⁻¹ / 2
  (freeSingletonLoopMeasure b t (confinedSingletonEvent b t (a.val / 4) 0)).toReal

theorem singletonClassWeight_step (u j : ℕ) (w : ℝ) :
    ((j + 1 : ℕ) : ℝ) * singletonClassWeight u (j + 1) w =
      w * ((u + 1 : ℕ) : ℝ) * singletonClassWeight (u + 1) j w := by
  let n := u + (j + 1)
  have hChoose := Nat.choose_succ_right_eq n j
  have hu : n - j = u + 1 := by dsimp only [n]; omega
  have hn : u + 1 + j = n := by dsimp only [n]; omega
  rw [hu] at hChoose
  have hChooseR : ((n.choose (j + 1) : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) =
      (n.choose j : ℝ) * ((u + 1 : ℕ) : ℝ) := by exact_mod_cast hChoose
  unfold singletonClassWeight
  rw [hn, show u + (j + 1) = n from rfl, pow_succ]
  calc
    _ = w * (((n.choose (j + 1) : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ)) * w ^ j := by ring
    _ = _ := by rw [hChooseR]; ring

private theorem singletonClassWeight_ne_zero (u j : ℕ) {w : ℝ} (hw : 0 < w) :
    singletonClassWeight u j w ≠ 0 :=
  (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (pow_pos hw j)).ne'

set_option maxHeartbeats 1150000 in
/-- Dividing each class mass by its binomial weight gives the same value
before and after adding a marked singleton. -/
theorem hardSphere_vacancyCountMass_div_classWeight_step {I : Type*} [Fintype I]
    (b : Box) (a : {a : ℝ // 0 < a}) (T : Temperature) (m : ℕ) (z : I → Torus b.side)
    (hSep : ∀ c d, c ≠ d → 10 * a.val ≤ torusDistance b.side (z c) (z d))
    (hZ₁ : 0 < interactionPartitionFunction (b.withParticles m) (.hardSphere a) T)
    (hZ₂ : 0 < interactionPartitionFunction (b.withParticles (m + 1)) (.hardSphere a) T)
    (hw : 0 < confinedVacancyWeight b a T) (u j : ℕ) :
    let w := confinedVacancyWeight b a T
    (vacancyCountMass (b.withParticles (m + 1)) a T z u (j + 1)).toReal / singletonClassWeight u (j + 1) w =
      (vacancyCountMass (b.withParticles m) a T z (u + 1) j).toReal / singletonClassWeight (u + 1) j w := by
  intro w
  let X := (vacancyCountMass (b.withParticles (m + 1)) a T z u (j + 1)).toReal
  let Y := (vacancyCountMass (b.withParticles m) a T z (u + 1) j).toReal
  let L := singletonClassWeight u (j + 1) w
  let R := singletonClassWeight (u + 1) j w
  let k := ((j + 1 : ℕ) : ℝ)
  let l := ((u + 1 : ℕ) : ℝ)
  have hM := congrArg ENNReal.toReal (hardSphere_vacancyCountMass_step b a T m z hSep hZ₁ hZ₂ u j)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hM
  change k * X = w * l * Y at hM
  have hW : k * L = w * l * R := singletonClassWeight_step u j w
  have hK : k ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
  change X / L = Y / R
  apply (div_eq_div_iff (singletonClassWeight_ne_zero u _ hw) (singletonClassWeight_ne_zero _ j hw)).mpr
  apply mul_left_cancel₀ hK
  calc
    k * (X * R) = (k * X) * R := by ring
    _ = (w * l * Y) * R := by rw [hM]
    _ = Y * (w * l * R) := by ring
    _ = Y * (k * L) := by rw [hW]
    _ = k * (Y * L) := by ring

set_option maxHeartbeats 1450000 in
theorem hardSphere_vacancyCountMass_div_classWeight_add {I : Type*} [Fintype I]
    (b : Box) (a : {a : ℝ // 0 < a}) (T : Temperature) (m : ℕ) (z : I → Torus b.side)
    (hSep : ∀ c d, c ≠ d → 10 * a.val ≤ torusDistance b.side (z c) (z d))
    (hw : 0 < confinedVacancyWeight b a T) (u j k : ℕ) (hk : k ≤ u)
    (hZ : ∀ i ≤ k, 0 < interactionPartitionFunction (b.withParticles (m + i)) (.hardSphere a) T) :
    let w := confinedVacancyWeight b a T
    (vacancyCountMass (b.withParticles (m + k)) a T z (u - k) (j + k)).toReal /
        singletonClassWeight (u - k) (j + k) w =
      (vacancyCountMass (b.withParticles m) a T z u j).toReal / singletonClassWeight u j w := by
  intro w
  induction k with
  | zero => simp
  | succ k ih =>
    have h := hardSphere_vacancyCountMass_div_classWeight_step b a T (m + k) z hSep
      (hZ k (Nat.le_succ _)) (hZ (k + 1) le_rfl) hw (u - (k + 1)) (j + k)
    have hU : u - (k + 1) + 1 = u - k := by omega
    change (vacancyCountMass (b.withParticles (m + (k + 1))) a T z (u - (k + 1)) (j + (k + 1))).toReal /
        singletonClassWeight (u - (k + 1)) (j + (k + 1)) w =
      (vacancyCountMass (b.withParticles m) a T z u j).toReal / singletonClassWeight u j w
    rw [← Nat.add_assoc m k 1, ← Nat.add_assoc j k 1, h, hU]
    exact ih (Nat.le_of_succ_le hk) (fun i hi ↦ hZ i (hi.trans (Nat.le_succ _)))

set_option maxHeartbeats 1250000 in
theorem hardSphere_vacancyCountMass_div_classWeight_sub {I : Type*} [Fintype I]
    (b : Box) (a : {a : ℝ // 0 < a}) (T : Temperature) (m : ℕ) (z : I → Torus b.side)
    (hSep : ∀ c d, c ≠ d → 10 * a.val ≤ torusDistance b.side (z c) (z d))
    (hw : 0 < confinedVacancyWeight b a T) (u j k : ℕ) (hm : k ≤ m) (hj : k ≤ j)
    (hZ : ∀ i ≤ k, 0 < interactionPartitionFunction (b.withParticles (m - k + i)) (.hardSphere a) T) :
    let w := confinedVacancyWeight b a T
    (vacancyCountMass (b.withParticles (m - k)) a T z (u + k) (j - k)).toReal /
        singletonClassWeight (u + k) (j - k) w =
      (vacancyCountMass (b.withParticles m) a T z u j).toReal / singletonClassWeight u j w := by
  intro w
  have h := hardSphere_vacancyCountMass_div_classWeight_add b a T (m - k) z hSep hw
    (u + k) (j - k) k (Nat.le_add_left k u) hZ
  dsimp only at h
  rw [Nat.sub_add_cancel hm, Nat.add_sub_cancel_right, Nat.sub_add_cancel hj] at h
  exact h.symm

end
end BoseEinstein
