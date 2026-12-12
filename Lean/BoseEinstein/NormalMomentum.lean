import BoseEinstein.Limits
import BoseEinstein.Kinetic

/-!
# Counting small momenta in the normal regime

The momentum ball lies in a lattice cube whose cardinal is controlled
by the volume and the cutoff. A uniform bound on individual mean
occupations then controls the fraction below the cutoff.
-/

namespace BoseEinstein

open Filter MeasureTheory
open scoped Topology

noncomputable section

def momentumRadius (L : SideLength) (κ : ℝ) : ℝ := L.val * κ / (2 * Real.pi)

def momentumCube (L : SideLength) (κ : ℝ) : Finset Mode :=
  let m := ⌈momentumRadius L κ⌉
  Fintype.piFinset (fun _ : Fin 3 ↦ Finset.Icc (-m) m)

private theorem momentumNorm_coordinate_abs_le (L : SideLength) (k : Mode) (j : Fin 3) :
    (2 * Real.pi / L.val) * |(k j : ℝ)| ≤ momentumNorm L k := by
  have hpos : 0 < 2 * Real.pi / L.val := div_pos (mul_pos (by norm_num) Real.pi_pos) L.property
  have h := Finset.single_le_sum (f := fun p : Fin 3 ↦ (2 * Real.pi / L.val * (k p : ℝ)) ^ 2)
    (fun p _ ↦ sq_nonneg _) (Finset.mem_univ j)
  have hh := Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos hpos] at hh
  exact hh

theorem mem_momentumCube_of_momentumNorm_le (L : SideLength) (k : Mode) {κ : ℝ}
    (hk : momentumNorm L k ≤ κ) : k ∈ momentumCube L κ := by
  have hpos : 0 < 2 * Real.pi / L.val := div_pos (mul_pos (by norm_num) Real.pi_pos) L.property
  apply Fintype.mem_piFinset.2
  intro j
  have hle := (mul_le_mul_iff_of_pos_left hpos).1
    (show (2 * Real.pi / L.val) * |(k j : ℝ)| ≤ (2 * Real.pi / L.val) * momentumRadius L κ by
      rw [momentumRadius]
      have hId : (2 * Real.pi / L.val) * (L.val * κ / (2 * Real.pi)) = κ := by
        field_simp [L.property.ne']
      rw [hId]
      exact (momentumNorm_coordinate_abs_le L k j).trans hk)
  have hb := (abs_le.1 (hle.trans (Int.le_ceil (momentumRadius L κ))))
  exact Finset.mem_Icc.2 ⟨by exact_mod_cast hb.1, by exact_mod_cast hb.2⟩

theorem momentumCube_card_le (L : SideLength) {κ : ℝ} (h : 1 ≤ momentumRadius L κ) :
    ((momentumCube L κ).card : ℝ) ≤ (5 * momentumRadius L κ) ^ 3 := by
  let m := ⌈momentumRadius L κ⌉
  have hm : 0 ≤ m := by
    have hm' := (show (0 : ℝ) ≤ momentumRadius L κ from zero_le_one.trans h).trans
      (Int.le_ceil (momentumRadius L κ))
    exact_mod_cast hm'
  have hcard : (((Finset.Icc (-m) m).card : ℕ) : ℤ) = 2 * m + 1 :=
    (Int.card_Icc_of_le (a := -m) (b := m) (by omega)).trans (by ring)
  have hcard' : ((Finset.Icc (-m) m).card : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hcard
  have hm' := Int.ceil_lt_add_one (momentumRadius L κ)
  change ((Fintype.piFinset (fun _ : Fin 3 ↦ Finset.Icc (-m) m)).card : ℝ) ≤ _
  rw [Fintype.card_piFinset_const, Nat.cast_pow, hcard']
  exact pow_le_pow_left₀ (by positivity) (by linarith) 3

def modeMeanCount (law : OccupationLaw) (b : Box) (T : Temperature) (k : Mode) : ℝ :=
  ∫ n, (n.counts k : ℝ) ∂(law b T : Measure (Occupation b.particles))

theorem count_le_particles {N : ℕ} (n : Occupation N) (k : Mode) : n.counts k ≤ N := by
  classical
  by_cases hk : k ∈ n.counts.support
  · exact (Finset.single_le_sum (f := fun l ↦ n.counts l) (fun _ _ ↦ Nat.zero_le _) hk).trans_eq n.total
  · simp [Finsupp.notMem_support_iff.1 hk]

private theorem ballCount_le_sum_momentumCube {N : ℕ} (n : Occupation N) (L : SideLength) (κ : ℝ) :
    n.ballCount L κ ≤ ∑ k ∈ momentumCube L κ, n.counts k := by
  classical
  rw [Occupation.ballCount, Finsupp.sum, ← Finset.sum_filter]
  refine Finset.sum_le_sum_of_subset ?_
  intro k hk
  exact mem_momentumCube_of_momentumNorm_le L k (Finset.mem_filter.1 hk).2

theorem meanFraction_le_of_modeMeanCount_bound (law : OccupationLaw) (b : Box)
    (T : Temperature) (κ : ℝ) {C : ℝ} (hN : 0 < b.particles)
    (hC : ∀ k, modeMeanCount law b T k ≤ C) :
    meanFraction law b T κ ≤ C * (momentumCube b.side κ).card / b.particles := by
  let μ : Measure (Occupation b.particles) := law b T
  let S := momentumCube b.side κ
  have hN' : 0 < (b.particles : ℝ) := Nat.cast_pos.2 hN
  have hInt (k : Mode) : Integrable (fun n : Occupation b.particles ↦ (n.counts k : ℝ)) μ :=
    (integrable_const (b.particles : ℝ)).mono' Measurable.of_discrete.aestronglyMeasurable
      (ae_of_all _ fun n ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast count_le_particles n k)
  have hS : Integrable (fun n : Occupation b.particles ↦ ∑ k ∈ S, (n.counts k : ℝ)) μ :=
    integrable_finsetSum _ (fun k _ ↦ hInt k)
  have hFrac : Integrable (fun n : Occupation b.particles ↦ n.fraction b.side κ) μ :=
    (integrable_const (1 : ℝ)).mono' Measurable.of_discrete.aestronglyMeasurable
      (ae_of_all _ fun n ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (n.fraction_nonneg _ _)]
        exact n.fraction_le_one _ _)
  calc
    _ ≤ ∫ n, (∑ k ∈ S, (n.counts k : ℝ)) / b.particles ∂μ :=
      integral_mono hFrac (hS.div_const _) (fun n ↦ by
        unfold Occupation.fraction
        have hn : n.ballCount b.side κ ≤ ∑ k ∈ S, n.counts k := ballCount_le_sum_momentumCube n b.side κ
        have hcast : (n.ballCount b.side κ : ℝ) ≤ (((∑ k ∈ S, n.counts k) : ℕ) : ℝ) :=
          Nat.cast_le.mpr hn
        exact div_le_div_of_nonneg_right (by simpa only [Nat.cast_sum] using hcast) hN'.le)
    _ = (∑ k ∈ S, modeMeanCount law b T k) / b.particles := by
      rw [integral_div, integral_finsetSum _ (fun k _ ↦ hInt k)]
      rfl
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ hN'.le
      calc
        _ ≤ ∑ _ ∈ S, C := Finset.sum_le_sum (fun k _ ↦ hC k)
        _ = _ := by simp only [S, Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem cutoffLimitError_eq_zero_of_modeCount_bound (law : OccupationLaw) {ρ : ℝ}
    (hρ : 0 < ρ) (T : Temperature) (hTarget : idealFraction ρ T = 0)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᶠ b in thermodynamic ρ, ∀ k, modeMeanCount law b T k ≤ C) :
    cutoffLimitError law ρ T = 0 := by
  have hbound (κ : PositiveCutoff) :
      thermodynamicError law ρ T κ.val ≤ C * (5 * κ.val / (2 * Real.pi)) ^ 3 / (ρ / 2) := by
    have hκ := κ.property
    have hL := tendsto_atTop.1 (tendsto_side_thermodynamic ρ) (2 * Real.pi / κ.val)
    have hd := (tendsto_order.1 (tendsto_density_thermodynamic ρ)).1 (ρ / 2) (by linarith)
    apply thermodynamicError_le_of_eventually law hρ.le T κ.val
    filter_upwards [h, hL, hd, eventually_particles_pos hρ] with b hb hLb hdb hN
    have hrad : 1 ≤ momentumRadius b.side κ.val := by
      apply (le_div_iff₀ (by positivity : 0 < 2 * Real.pi)).2
      simpa only [one_mul] using (div_le_iff₀ hκ).1 hLb
    have hfrac := meanFraction_le_of_modeMeanCount_bound law b T κ.val hN hb
    have hMono : meanSquareError law ρ b T κ.val ≤ meanFraction law b T κ.val := by
      let μ : Measure (Occupation b.particles) := law b T
      have hi (f : Occupation b.particles → ℝ) (h₀ : ∀ n, 0 ≤ f n) (h₁ : ∀ n, f n ≤ 1) :=
        (integrable_const (1 : ℝ) (μ := μ)).mono' (Measurable.of_discrete (f := f)).aestronglyMeasurable
          (ae_of_all _ fun n ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (h₀ n)]; exact h₁ n)
      unfold meanSquareError meanFraction
      rw [hTarget]
      refine integral_mono (hi _ (fun n ↦ n.cutoffError_nonneg b.side _ _) (fun n ↦
        n.cutoffError_le_one b.side _ le_rfl zero_le_one))
        (hi _ (fun n ↦ n.fraction_nonneg _ _) (fun n ↦ n.fraction_le_one _ _)) ?_
      intro n
      simp only [Occupation.cutoffError, sub_zero]
      have hm := n.fraction_mono b.side hκ.le
      have h0 := n.fraction_nonneg b.side 0
      have h1 := n.fraction_le_one b.side κ.val
      have hsquare : n.fraction b.side κ.val ^ 2 ≤ n.fraction b.side κ.val := by
        rw [pow_two]
        exact mul_le_of_le_one_right (n.fraction_nonneg _ _) h1
      exact max_le ((pow_le_pow_left₀ h0 hm 2).trans hsquare) hsquare
    have hN' : 0 < (b.particles : ℝ) := Nat.cast_pos.2 hN
    refine (hMono.trans hfrac).trans ?_
    calc
      _ ≤ C * (5 * momentumRadius b.side κ.val) ^ 3 / b.particles :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (momentumCube_card_le _ hrad) hC) hN'.le
      _ = (C * (5 * κ.val / (2 * Real.pi)) ^ 3) / b.density := by
        rw [show 5 * momentumRadius b.side κ.val = b.side.val * (5 * κ.val / (2 * Real.pi)) by
          unfold momentumRadius; ring, mul_pow, Box.density, Box.volume, div_div_eq_mul_div]
        ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) hdb.le
  apply le_antisymm _ (cutoffLimitError_nonneg law hρ.le T)
  apply le_of_forall_pos_le_add
  intro ε hε
  let f (κ : ℝ) := C * (5 * κ / (2 * Real.pi)) ^ 3 / (ρ / 2)
  have hcont : Continuous f := by dsimp only [f]; fun_prop
  have hzero : f 0 = 0 := by simp [f]
  have ht₀ : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (f 0)) := hcont.continuousAt.continuousWithinAt
  have ht : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 0) := by simpa only [hzero] using ht₀
  have hpos : ∀ᶠ κ in 𝓝[>] (0 : ℝ), 0 < κ := self_mem_nhdsWithin
  obtain ⟨κ, hκ, hε'⟩ := (hpos.and ((tendsto_order.1 ht).2 ε hε)).exists
  exact ((cutoffLimitError_le law hρ.le T ⟨κ, hκ⟩).trans
    ((hbound ⟨κ, hκ⟩).trans hε'.le)).trans_eq (zero_add ε).symm

end
end BoseEinstein
