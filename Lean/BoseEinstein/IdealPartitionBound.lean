import BoseEinstein.IdealGas
import BoseEinstein.ProductDensities

/-!
# Upper bound on the canonical ideal partition function

The fixed-particle sum is bounded by a product of geometric series over
finite sets of modes. This yields the factorial bound used in Section 2.
-/

namespace BoseEinstein

open scoped ENNReal Nat

noncomputable section

theorem occupationKineticEnergy_eq_sum {N : ℕ} (L : SideLength) (n : Occupation N) :
    occupationKineticEnergy L n =
      ∑ k ∈ n.counts.support, (n.counts k : ℝ) * momentumNorm L k ^ 2 := by
  let F : Multiset Mode →+ ℝ := Multiset.sumAddMonoidHom.comp
    (Multiset.mapAddMonoidHom (fun k ↦ momentumNorm L k ^ 2))
  change F n.counts.toMultiset = _
  rw [Finsupp.toMultiset_apply, Finsupp.sum, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_nsmul]
  simp [F, nsmul_eq_mul]

private theorem fugacity_mul_boltzmannWeight {N : ℕ} (L : SideLength) (T : Temperature)
    (z : ℝ) (n : Occupation N) (modes : Finset Mode) (hm : n.counts.support ⊆ modes) :
    z ^ N * boltzmannWeight (occupationKineticEnergy L) T n =
      ∏ k : modes, (z * oneParticleBoltzmannWeight L T k) ^ n.counts k := by
  have hcount : (∑ k ∈ modes, n.counts k) = N := by
    exact (Finset.sum_subset hm (fun k _ hk ↦ Finsupp.notMem_support_iff.mp hk)).symm.trans n.total
  have henergy : occupationKineticEnergy L n =
      ∑ k ∈ modes, (n.counts k : ℝ) * momentumNorm L k ^ 2 := by
    rw [occupationKineticEnergy_eq_sum]
    exact Finset.sum_subset hm (fun k _ hk ↦ by
      simp [Finsupp.notMem_support_iff.mp hk])
  rw [Finset.prod_coe_sort (s := modes) (f := fun k ↦ (z * oneParticleBoltzmannWeight L T k) ^ n.counts k)]
  simp_rw [mul_pow, oneParticleBoltzmannWeight, ← Real.exp_nat_mul]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hcount, ← Real.exp_sum,
    boltzmannWeight, henergy, ← Finset.sum_neg_distrib, Finset.sum_div]
  congr 2
  exact Finset.sum_congr rfl (fun k _ ↦ by ring)

private theorem inv_one_sub_le_exp {r : ℝ} (hr : 0 ≤ r) (hr₂ : r ≤ 1 / 2) :
    (1 - r)⁻¹ ≤ Real.exp (2 * r) := by
  have hp : 0 < 1 - r := by linarith
  have h : (1 - r)⁻¹ ≤ 2 * r + 1 := by
    rw [inv_eq_one_div, div_le_iff₀ hp]
    nlinarith [mul_nonneg hr (show 0 ≤ 1 - 2 * r by linarith)]
  exact h.trans (Real.add_one_le_exp _)

/-- At fugacity \(0 \le z \le 1/2\), the fixed sector contributes at most
`exp (2 * z * Q₁)`, where (Q₁) is the one-particle heat trace. -/
theorem idealPartitionFunction_fugacity_bound (b : Box) (T : Temperature)
    {z : ℝ} (hz : 0 ≤ z) (hz₂ : z ≤ 1 / 2) :
    z ^ b.particles * partitionFunction (occupationKineticEnergy (N := b.particles) b.side) T ≤
      Real.exp (2 * z * oneParticleHeatTrace b.side T) := by
  classical
  let w := boltzmannWeight (occupationKineticEnergy (N := b.particles) b.side) T
  change z ^ b.particles * (∑' n, w n) ≤ _
  rw [← tsum_mul_left]
  apply Real.tsum_le_of_sum_le (fun n ↦ mul_nonneg (pow_nonneg hz _) (Real.exp_nonneg _))
  intro s
  let modes : Finset Mode := s.biUnion (fun n ↦ n.counts.support)
  have hm (n : Occupation b.particles) (hn : n ∈ s) : n.counts.support ⊆ modes :=
    fun k hk ↦ Finset.mem_biUnion.mpr ⟨n, hn, hk⟩
  let counts (n : Occupation b.particles) : modes → ℕ := fun k ↦ n.counts k
  have hinj : Set.InjOn counts (↑s : Set (Occupation b.particles)) := by
    intro n hn m hm' he
    have h : n.counts = m.counts := by
      ext k
      by_cases hk : k ∈ modes
      · exact congrFun he ⟨k, hk⟩
      · exact (Finsupp.notMem_support_iff.mp (fun hn' ↦ hk (hm n hn hn'))).trans
          (Finsupp.notMem_support_iff.mp (fun hm'' ↦ hk (hm m hm' hm''))).symm
    cases n
    cases m
    cases h
    rfl
  let r (k : Mode) := z * oneParticleBoltzmannWeight b.side T k
  have hr (k : Mode) : 0 ≤ r k := mul_nonneg hz (Real.exp_nonneg _)
  have hr₂ (k : Mode) : r k ≤ 1 / 2 :=
    (mul_le_of_le_one_right hz (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) T.property.le))).trans hz₂
  have hr₁ (k : Mode) : r k < 1 := (hr₂ k).trans_lt (by norm_num)
  have hrinv (k : modes) : 0 ≤ (1 - r k)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr (hr₁ k).le)
  let G (j : modes → ℕ) : ℝ≥0∞ := ∏ k : modes, ENNReal.ofReal ((r k) ^ j k)
  have hG : (∑' j, G j) = ENNReal.ofReal (∏ k : modes, (1 - r k)⁻¹) := by
    rw [tsum_fintype_prod_ennreal (f := fun (k : modes) (j : ℕ) ↦ ENNReal.ofReal ((r k) ^ j))
      (fun _ ↦ measurable_of_countable _), ENNReal.ofReal_prod_of_nonneg (fun k _ ↦ hrinv k)]
    apply Finset.prod_congr rfl
    intro k _
    have h := hasSum_geometric_of_lt_one (hr k) (hr₁ k)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ pow_nonneg (hr k) j) h.summable, h.tsum_eq]
  have hwn (n : Occupation b.particles) : 0 ≤ z ^ b.particles * w n := 
    mul_nonneg (pow_nonneg hz _) (Real.exp_nonneg _)
  have hsector : (∑ n ∈ s, z ^ b.particles * w n) ≤ ∏ k : modes, (1 - r k)⁻¹ := by
    rw [← ENNReal.ofReal_le_ofReal_iff (Finset.prod_nonneg (fun k _ ↦ hrinv k))]
    rw [ENNReal.ofReal_sum_of_nonneg (fun n _ ↦ hwn n),
      ← hG]
    calc
      _ = ∑ n ∈ s, G (counts n) := by
        apply Finset.sum_congr rfl
        intro n hn
        change ENNReal.ofReal (z ^ b.particles * boltzmannWeight (occupationKineticEnergy b.side) T n) = _
        rw [fugacity_mul_boltzmannWeight b.side T z n modes (hm n hn),
          ENNReal.ofReal_prod_of_nonneg (fun (k : modes) _ ↦ pow_nonneg (hr k) _)]
      _ = ∑ j ∈ s.image counts, G j := (Finset.sum_image hinj).symm
      _ ≤ ∑' j, G j := ENNReal.sum_le_tsum _
  calc
    _ ≤ ∏ k : modes, (1 - r k)⁻¹ := hsector
    _ ≤ ∏ k : modes, Real.exp (2 * r k) :=
      Finset.prod_le_prod₀ (fun k _ ↦ hrinv k)
        (fun k _ ↦ inv_one_sub_le_exp (hr k) (hr₂ k))
    _ = Real.exp (2 * z * ∑ k ∈ modes, oneParticleBoltzmannWeight b.side T k) := by
      rw [← Real.exp_sum, Finset.sum_coe_sort (s := modes) (f := fun k ↦ 2 * r k), Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl (fun k _ ↦ (mul_assoc 2 z (oneParticleBoltzmannWeight b.side T k)).symm)
    _ ≤ Real.exp (2 * z * oneParticleHeatTrace b.side T) := by
      apply Real.exp_le_exp.mpr
      gcongr
      exact (summable_oneParticleBoltzmannWeight b.side T).sum_le_tsum _ (fun _ _ ↦ Real.exp_nonneg _)

/-- Upper bound with the canonical factorial. It holds for every box and
particle number, including the empty sector. -/
theorem idealPartitionFunction_le_factorial (b : Box) (T : Temperature) :
    partitionFunction (occupationKineticEnergy (N := b.particles) b.side) T ≤
      (2 * Real.exp 1 * ((b.particles : ℝ) + oneParticleHeatTrace b.side T)) ^ b.particles /
        (b.particles.factorial : ℝ) := by
  let N := b.particles
  let Q := oneParticleHeatTrace b.side T
  have hQ : 0 < Q := oneParticleHeatTrace_pos b.side T
  have hN : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  let D := (N : ℝ) + Q
  have hD : 0 < D := add_pos_of_nonneg_of_pos hN hQ
  change partitionFunction (occupationKineticEnergy (N := N) b.side) T ≤
    (2 * Real.exp 1 * D) ^ N / (N.factorial : ℝ)
  by_cases hzero : N = 0
  · have h := idealPartitionFunction_fugacity_bound b T (z := 0) le_rfl (by norm_num)
    change 0 ^ N * partitionFunction (occupationKineticEnergy (N := N) b.side) T ≤ _ at h
    simpa [hzero] using h
  have hNp : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hzero)
  let z := (N : ℝ) / (2 * D)
  have hz : 0 < z := div_pos hNp (by positivity)
  have hz₂ : z ≤ 1 / 2 := by
    apply (div_le_iff₀ (show 0 < 2 * D by positivity)).mpr
    dsimp only [D]
    linarith
  have hexp : 2 * z * Q ≤ (N : ℝ) := by
    calc
      _ ≤ 2 * z * D := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hN) (by positivity)
      _ = _ := by
        dsimp only [z]
        field_simp [hD.ne']
  have hf : (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
  have hcoeff : (2 * Real.exp 1 * D) ^ N / (N : ℝ) ^ N ≤
      (2 * Real.exp 1 * D) ^ N / (N.factorial : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast Nat.factorial_pos N) hf
  calc
    _ ≤ Real.exp (2 * z * Q) / z ^ N :=
      (le_div_iff₀ (pow_pos hz N)).mpr (by
        rw [mul_comm]
        exact idealPartitionFunction_fugacity_bound b T hz.le hz₂)
    _ ≤ Real.exp (N : ℝ) / z ^ N :=
      div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hexp) (by positivity)
    _ = (2 * Real.exp 1 * D) ^ N / (N : ℝ) ^ N := by
      change Real.exp (N : ℝ) / ((N : ℝ) / (2 * D)) ^ N = _
      rw [show Real.exp (N : ℝ) = Real.exp 1 ^ N by simp [← Real.exp_nat_mul],
        div_pow, div_div_eq_mul_div, ← mul_pow,
        show Real.exp 1 * (2 * D) = 2 * Real.exp 1 * D by ring]
    _ ≤ _ := hcoeff

end
end BoseEinstein
