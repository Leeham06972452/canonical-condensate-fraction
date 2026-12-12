import BoseEinstein.BufferedSpectralTrace

/-!
# Absolute convergence of the buffered trace

The mixed trace between particle sectors can be summed over their two
eigenbases. Its norm is bounded by complementary powers of the two
partition functions, times the norms of the two connecting maps.
-/

namespace BoseEinstein

open scoped ComplexConjugate InnerProductSpace

noncomputable section

variable {I J H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- One matrix entry in the mixed trace between two eigensectors. -/
def bufferedSpectralEntry (u : I → H) (v : J → K) (x : I → ℝ) (y : J → ℝ)
    (D E : K →L[ℂ] H) (s : ℝ) (p : I × J) : ℂ :=
  ((x p.1 ^ s * y p.2 ^ (1 - s) : ℝ) : ℂ) * ⟪u p.1, D (v p.2)⟫_ℂ *
    conj ⟪u p.1, E (v p.2)⟫_ℂ

private theorem norm_inv_smul_map_le_one (D : K →L[ℂ] H) {A : ℝ}
    (hA : 0 < A) (hD : ‖D‖ ≤ A) : ‖((A⁻¹ : ℝ) : ℂ) • D‖ ≤ 1 := by
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hA.le),
    ← div_eq_inv_mul, div_le_one hA]
  exact hD

private theorem norm_inner_map_eq_scaled (D : K →L[ℂ] H) {A : ℝ}
    (hA : 0 < A) (u : H) (v : K) :
    ‖⟪u, D v⟫_ℂ‖ = A * ‖⟪u, (((A⁻¹ : ℝ) : ℂ) • D) v⟫_ℂ‖ := by
  have hScale : (A : ℂ) • (((A⁻¹ : ℝ) : ℂ) • D) = D := by
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hA.ne', Complex.ofReal_one, one_smul]
  conv_lhs => rw [← hScale]
  rw [smul_apply, inner_smul_right, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hA.le]

private theorem norm_bufferedSpectralEntry_eq_normalized
    (u : I → H) (v : J → K) (x : I → ℝ) (y : J → ℝ) (D E : K →L[ℂ] H)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j)
    {X Y A B : ℝ} (hX : 0 < X) (hY : 0 < Y) (hA : 0 < A) (hB : 0 < B)
    (s : ℝ) (p : I × J) :
    ‖bufferedSpectralEntry u v x y D E s p‖ = (A * B * (X ^ s * Y ^ (1 - s))) *
      ‖bufferedSpectralEntry u v (fun i ↦ x i / X) (fun j ↦ y j / Y)
        (((A⁻¹ : ℝ) : ℂ) • D) (((B⁻¹ : ℝ) : ℂ) • E) s p‖ := by
  have hRx : x p.1 ^ s = X ^ s * (x p.1 / X) ^ s := by
    calc
      _ = (X * (x p.1 / X)) ^ s := by rw [← mul_div_assoc, mul_div_cancel_left₀ _ hX.ne']
      _ = _ := Real.mul_rpow hX.le (div_nonneg (hx _) hX.le)
  have hRy : y p.2 ^ (1 - s) = Y ^ (1 - s) * (y p.2 / Y) ^ (1 - s) := by
    calc
      _ = (Y * (y p.2 / Y)) ^ (1 - s) := by rw [← mul_div_assoc, mul_div_cancel_left₀ _ hY.ne']
      _ = _ := Real.mul_rpow hY.le (div_nonneg (hy _) hY.le)
  simp only [bufferedSpectralEntry, norm_mul, Complex.norm_real, Complex.norm_conj,
    Real.norm_of_nonneg (Real.rpow_nonneg (hx _) _), Real.norm_of_nonneg (Real.rpow_nonneg (hy _) _),
    Real.norm_of_nonneg (Real.rpow_nonneg (div_nonneg (hx _) hX.le) _),
    Real.norm_of_nonneg (Real.rpow_nonneg (div_nonneg (hy _) hY.le) _)]
  conv_lhs => rw [norm_inner_map_eq_scaled D hA, norm_inner_map_eq_scaled E hB, hRx, hRy]
  ring

variable [CompleteSpace H] [CompleteSpace K]

set_option maxHeartbeats 700000 in
/-- For summable nonnegative spectral weights, the mixed trace is absolutely
summable over the two sectors. This includes rectangular connecting maps. -/
theorem summable_norm_and_norm_tsum_bufferedSpectralTrace_le
    (u : I → H) (v : J → K) (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v)
    (x : I → ℝ) (y : J → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j)
    (hxSum : Summable x) (hySum : Summable y)
    (hX : 0 < ∑' i, x i) (hY : 0 < ∑' j, y j)
    (D E : K →L[ℂ] H) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hD : ‖D‖ ≤ A) (hE : ‖E‖ ≤ B) {s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) :
    Summable (fun p ↦ ‖bufferedSpectralEntry u v x y D E s p‖) ∧
      ‖∑' p, bufferedSpectralEntry u v x y D E s p‖ ≤
        A * B * ((∑' i, x i) ^ s * (∑' j, y j) ^ (1 - s)) := by
  classical
  let X := ∑' i, x i
  let Y := ∑' j, y j
  let f := bufferedSpectralEntry u v x y D E s
  let C := A * B * (X ^ s * Y ^ (1 - s))
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg hA.le hB.le)
    (mul_nonneg (Real.rpow_nonneg hX.le _) (Real.rpow_nonneg hY.le _))
  have hRect (S : Finset I) (R : Finset J) :
      (∑ i ∈ S, ∑ j ∈ R, ‖f (i, j)‖) ≤ C := by
    let x₀ (i : I) := x i / X
    let y₀ (j : J) := y j / Y
    have hx₀ (i : I) : 0 ≤ x₀ i := div_nonneg (hx i) hX.le
    have hy₀ (j : J) : 0 ≤ y₀ j := div_nonneg (hy j) hY.le
    have hSX : (∑ i ∈ S, x₀ i) ≤ 1 := by
      dsimp only [x₀]
      rw [← Finset.sum_div, div_le_one hX]
      exact hxSum.sum_le_tsum _ (fun i _ ↦ hx i)
    have hRY : (∑ j ∈ R, y₀ j) ≤ 1 := by
      dsimp only [y₀]
      rw [← Finset.sum_div, div_le_one hY]
      exact hySum.sum_le_tsum _ (fun j _ ↦ hy j)
    let D₀ := (((A⁻¹ : ℝ) : ℂ) • D)
    let E₀ := (((B⁻¹ : ℝ) : ℂ) • E)
    let g := bufferedSpectralEntry u v x₀ y₀ D₀ E₀ s
    have hG : ∀ p, ‖f p‖ = C * ‖g p‖ :=
      norm_bufferedSpectralEntry_eq_normalized u v x y D E hx hy hX hY hA hB s
    have hSum : (∑ i ∈ S, ∑ j ∈ R, ‖g (i, j)‖) ≤ 1 :=
      sum_norm_mixedSpectralWeight_le S R u v hu hv x₀ y₀ hx₀ hy₀ hSX hRY
        D₀ E₀ (norm_inv_smul_map_le_one D hA hD) (norm_inv_smul_map_le_one E hB hE) hs₀ hs₁
    simp_rw [hG, ← Finset.mul_sum]
    exact mul_le_of_le_one_right hC hSum
  have hFinite (F : Finset (I × J)) : (∑ p ∈ F, ‖f p‖) ≤ C := by
    let S := F.image Prod.fst
    let R := F.image Prod.snd
    have hSub : F ⊆ S ×ˢ R := by
      intro p hp
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
    calc
      _ ≤ ∑ p ∈ S ×ˢ R, ‖f p‖ := Finset.sum_le_sum_of_subset_of_nonneg hSub (fun p _ _ ↦ norm_nonneg _)
      _ = ∑ i ∈ S, ∑ j ∈ R, ‖f (i, j)‖ := Finset.sum_product ..
      _ ≤ _ := hRect S R
  have hSum := summable_of_sum_le (fun p ↦ norm_nonneg (f p)) hFinite
  exact ⟨hSum, (norm_tsum_le_tsum_norm hSum).trans (hSum.tsum_le_of_sum_le hFinite)⟩

set_option maxHeartbeats 550000 in
/-- The physical Boltzmann specialization bounds the mixed trace divided
by the larger sector's partition function. -/
theorem buffered_boltzmannTrace_div_partition_le
    (u : I → H) (v : J → K) (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v)
    (U : I → ℝ) (V : J → ℝ) (T : Temperature)
    (hU : Summable (boltzmannWeight U T)) (hV : Summable (boltzmannWeight V T))
    (hX : 0 < partitionFunction U T) (hY : 0 < partitionFunction V T)
    (D E : K →L[ℂ] H) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hD : ‖D‖ ≤ A) (hE : ‖E‖ ≤ B) {s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) :
    ‖∑' p, bufferedSpectralEntry u v (boltzmannWeight U T) (boltzmannWeight V T) D E s p‖ /
      partitionFunction V T ≤ A * B * (partitionFunction U T / partitionFunction V T) ^ s := by
  have h := (summable_norm_and_norm_tsum_bufferedSpectralTrace_le u v hu hv
    (boltzmannWeight U T) (boltzmannWeight V T)
    (fun i ↦ (boltzmannWeight_pos U T i).le) (fun j ↦ (boltzmannWeight_pos V T j).le)
    hU hV hX hY D E hA hB hD hE hs₀ hs₁).2
  let X := partitionFunction U T
  let Y := partitionFunction V T
  refine (div_le_div_of_nonneg_right h hY.le).trans_eq ?_
  change (A * B * (X ^ s * Y ^ (1 - s))) / Y = A * B * (X / Y) ^ s
  have hRatio : Y ^ (1 - s) / Y = (Y ^ s)⁻¹ := by
    calc
      _ = Y ^ (1 - s) / Y ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = Y ^ (-s) := by rw [← Real.rpow_sub hY, sub_sub_cancel_left]
      _ = _ := Real.rpow_neg hY.le s
  rw [Real.div_rpow hX.le hY.le, div_eq_mul_inv (X ^ s)]
  calc
    _ = A * B * (X ^ s * (Y ^ (1 - s) / Y)) := by ring
    _ = _ := by rw [hRatio]

end
end BoseEinstein
