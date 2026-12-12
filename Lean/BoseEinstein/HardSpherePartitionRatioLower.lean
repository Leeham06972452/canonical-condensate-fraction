import BoseEinstein.HardSphereVacancyMean
import BoseEinstein.ConfinedSingletonPositive

/-!
# The lower bound on adjacent hard-sphere partition functions

At bounded dilute density a separated grid can accommodate both
particle sectors. Its extensive mean vacancy count and the confined
singleton weight give a volume-uniform lower bound on the ratio.
-/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal
noncomputable section

private theorem hardSpherePartitionFunction_pos_of_site_capacity {I : Type*} [Fintype I]
    (b : Box) (a : {a : ℝ // 0 < a}) (T : Temperature) (z : I → Torus b.side)
    (hSep : ∀ i j, i ≠ j → 10 * a.val ≤ torusDistance b.side (z i) (z j))
    (hN : b.particles ≤ Fintype.card I) : 0 < interactionPartitionFunction b (.hardSphere a) T := by
  let e : Fin b.particles → I := fun i ↦ (Fintype.equivFin I).symm (Fin.castLE hN i)
  have he : Function.Injective e := (Fintype.equivFin I).symm.injective.comp (Fin.castLE_injective hN)
  have hDom : (hardSphereDomain b a.val).Nonempty := by
    refine ⟨z ∘ e, (mem_hardSphereDomain b a.val _).mpr (fun i j hij ↦ ?_)⟩
    exact (show a.val < 10 * a.val by linarith [a.property]).trans_le (hSep _ _ (he.ne hij.ne))
  let _ := hardSphereL2_nontrivial_of_domain_nonempty b hDom
  exact hardSpherePartitionFunction_pos b a T

/-- The separated mesh accommodates every sector in the dilute density interval. -/
theorem hardSpherePartitionFunction_pos_of_dilute_density (b : Box)
    (a : {a : ℝ // 0 < a}) (T : Temperature) {D : ℝ}
    (hDilute : 8 * D * (20 * a.val) ^ 3 ≤ 1) (hL : 20 * a.val ≤ b.side.val)
    (hN : (b.particles : ℝ) ≤ D * b.volume) :
    0 < interactionPartitionFunction b (.hardSphere a) T := by
  obtain ⟨k, _, hSep, hLo, _⟩ := exists_vacancy_mesh b.side a.property hL
  have hCapReal : (b.particles : ℝ) ≤ (Fintype.card (Fin 3 → Fin k) : ℝ) := by
    refine hN.trans (le_trans ?_ hLo)
    have hP : 0 < (20 * a.val) ^ 3 := pow_pos (mul_pos (by norm_num) a.property) 3
    have hX : D * (20 * a.val) ^ 3 ≤ 1 := by
      nlinarith only [hDilute]
    apply (le_div_iff₀ hP).mpr
    rw [mul_right_comm]
    exact mul_le_of_le_one_left b.volume_pos.le hX
  exact hardSpherePartitionFunction_pos_of_site_capacity b a T (torusMeshCenter b.side) hSep
    (by exact_mod_cast hCapReal)

set_option maxHeartbeats 1000000 in
/-- The lower bound on the neighboring ratio is uniform in the volume
and particle number on a fixed dilute bounded-density interval. -/
theorem exists_hardSphere_adjacent_partitionRatio_pos (a : {a : ℝ // 0 < a}) (T : Temperature) {D : ℝ}
    (hD : 0 < D) (hDilute : 8 * D * (20 * a.val) ^ 3 ≤ 1) :
    ∃ c > (0 : ℝ), ∀ (b : Box) (m : ℕ), 20 * a.val ≤ b.side.val →
      ((m + 1 : ℕ) : ℝ) ≤ D * b.volume →
      c ≤ interactionPartitionFunction (b.withParticles (m + 1)) (.hardSphere a) T /
        interactionPartitionFunction (b.withParticles m) (.hardSphere a) T := by
  let t := T.val⁻¹ / 2
  have ht : 0 < t := div_pos (inv_pos.mpr T.property) (by norm_num)
  have hr : 0 < a.val / 4 := div_pos a.property (by norm_num)
  obtain ⟨η, hη, hMean⟩ := exists_extensive_hardSphere_vacancyMean a T hD hDilute
  obtain ⟨w, hw, hConf⟩ := exists_freeSingletonLoopMeasure_confined_lower ht hr
  let ω := (min w 1).toReal
  have hWinf : min w 1 ≠ ∞ := ne_of_lt ((min_le_right w 1).trans_lt ENNReal.one_lt_top)
  have hω : 0 < ω := ENNReal.toReal_pos (lt_min hw zero_lt_one).ne' hWinf
  refine ⟨ω * η / D, div_pos (mul_pos hω hη) hD, fun b m hL hN ↦ ?_⟩
  let A := b.withParticles m
  let B := b.withParticles (m + 1)
  have hn : (A.particles : ℝ) ≤ D * A.volume := by
    change (m : ℝ) ≤ D * b.volume
    exact (Nat.cast_le.mpr (Nat.le_succ m)).trans hN
  have hZ₁ := hardSpherePartitionFunction_pos_of_dilute_density A a T hDilute hL hn
  have hZ₂ := hardSpherePartitionFunction_pos_of_dilute_density B a T hDilute hL hN
  obtain ⟨k', _, hSep, hVac⟩ := hMean A hL hn hZ₁
  have hSite (i j : Fin 3 → Fin k') (hij : i ≠ j) :
      2 * (a.val / 4) ≤ torusDistance b.side (torusMeshCenter b.side i) (torusMeshCenter b.side j) :=
    (show 2 * (a.val / 4) ≤ 10 * a.val by linarith [a.property]).trans (hSep i j hij)
  have hConf' : ENNReal.ofReal ω ≤ freeSingletonLoopMeasure b t (confinedSingletonEvent b t (a.val / 4) 0) := by
    rw [ENNReal.ofReal_toReal hWinf]
    exact (min_le_left w 1).trans (hConf b (by linarith [a.property]) 0)
  exact hardSphere_adjacent_partitionRatio_ge_of_vacancyMean b a T m (torusMeshCenter b.side) hSite hZ₁ hZ₂
    hD hω.le hN hConf' hVac

/-- Removing any fixed number of particles costs at most a fixed factor
per particle, uniformly over the dilute sectors. -/
theorem exists_hardSphere_removed_partitionRatio_le (a : {a : ℝ // 0 < a})
    (T : Temperature) {D : ℝ} (hD : 0 < D) (hDilute : 8 * D * (20 * a.val) ^ 3 ≤ 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (b : Box) (m k : ℕ), 20 * a.val ≤ b.side.val →
      ((m + k : ℕ) : ℝ) ≤ D * b.volume →
      interactionPartitionFunction (b.withParticles m) (.hardSphere a) T /
        interactionPartitionFunction (b.withParticles (m + k)) (.hardSphere a) T ≤ C ^ k := by
  obtain ⟨c, hc, hAdj⟩ := exists_hardSphere_adjacent_partitionRatio_pos a T hD hDilute
  let d := min c 1
  have hd : 0 < d := lt_min hc zero_lt_one
  refine ⟨d⁻¹, (one_le_inv₀ hd).mpr (min_le_right c 1), fun b m k hL hk ↦ ?_⟩
  let Z (j : ℕ) := interactionPartitionFunction (b.withParticles j) (.hardSphere a) T
  have hPos (j : ℕ) (hj : (j : ℝ) ≤ D * b.volume) : 0 < Z j :=
    hardSpherePartitionFunction_pos_of_dilute_density (b.withParticles j) a T hDilute hL hj
  change Z m / Z (m + k) ≤ d⁻¹ ^ k
  apply (div_le_iff₀ (hPos _ hk)).mpr
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : ((m + k : ℕ) : ℝ) ≤ D * b.volume :=
      (Nat.cast_le.mpr (Nat.le_succ (m + k))).trans hk
    have hdc : d ≤ Z (m + k + 1) / Z (m + k) :=
      (min_le_left c 1).trans (hAdj b (m + k) hL hk)
    have hz : Z (m + k) ≤ d⁻¹ * Z (m + k + 1) := by
      rw [← div_eq_inv_mul]
      exact (le_div_iff₀ hd).mpr (by
        rw [mul_comm]
        exact (le_div_iff₀ (hPos _ hk')).mp hdc)
    calc
      _ ≤ d⁻¹ ^ k * Z (m + k) := ih hk'
      _ ≤ d⁻¹ ^ k * (d⁻¹ * Z (m + k + 1)) :=
        mul_le_mul_of_nonneg_left hz (pow_nonneg (inv_nonneg.mpr hd.le) k)
      _ = d⁻¹ ^ (k + 1) * Z (m + (k + 1)) := by rw [pow_succ, mul_assoc, Nat.add_assoc]

end
end BoseEinstein
