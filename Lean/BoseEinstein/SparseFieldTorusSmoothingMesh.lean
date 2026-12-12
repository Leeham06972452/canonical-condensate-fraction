import BoseEinstein.SparseFieldSmoothingGaussian
import BoseEinstein.SparseFieldSmoothing
import BoseEinstein.VacancyMeshGeometry
import BoseEinstein.HardSphereVacancyInsertion

/-!
# Gaussian smoothing on a periodic healing-scale mesh

Centered representatives of the cyclic offsets give a volume-independent
sum of Gaussian bounds for the torus heat kernel.
-/

namespace BoseEinstein

open MeasureTheory Set Function
open scoped ENNReal BigOperators

noncomputable section

private theorem sparseMeshWidth_pos (L : SideLength) {m : ℕ} (hm : 0 < m) :
    0 < torusMeshWidth L m :=
  div_pos L.property (Nat.cast_pos.mpr hm)

private theorem sparseMeshWidth_mul (L : SideLength) {m : ℕ} (hm : 0 < m) :
    torusMeshWidth L m * (m : ℝ) = L.val :=
  div_mul_cancel₀ _ (Nat.cast_pos.mpr hm).ne'

private theorem sparseMeshCenter_mem (L : SideLength) {m : ℕ} (hm : 0 < m)
    (i : Fin 3 → Fin m) : torusMeshCenter L i ∈ torusMeshCell L i := by
  apply Set.mem_univ_pi.mpr
  intro j
  let d := torusMeshWidth L m
  let x := d * ((i j).val + 1 / 2 : ℝ)
  have hd : 0 < d := sparseMeshWidth_pos L hm
  have hj : ((i j).val : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt (i j).isLt
  have hx0 : 0 < x := by dsimp only [x]; positivity
  have hxL : x ≤ L.val := by
    rw [← sparseMeshWidth_mul L hm]
    dsimp only [x]
    exact mul_le_mul_of_nonneg_left (by linarith) hd.le
  let y : Ioc (0 : ℝ) (0 + L.val) := ⟨x, hx0, by simpa only [zero_add] using hxL⟩
  have hy : (AddCircle.equivIoc L.val 0) (x : AddCircle L.val) = y :=
    (AddCircle.equivIoc L.val 0).apply_symm_apply y
  change ((AddCircle.equivIoc L.val 0) (x : AddCircle L.val)).val ∈
    Ioc (d * ((i j).val : ℝ)) (d * ((i j).val + 1 : ℕ))
  rw [hy, Nat.cast_add, Nat.cast_one]
  change d * ((i j).val : ℝ) < x ∧ x ≤ d * ((i j).val + 1 : ℝ)
  exact ⟨mul_lt_mul_of_pos_left (by linarith) hd, mul_le_mul_of_nonneg_left (by linarith) hd.le⟩

private def sparseMeshOffset {m : ℕ} [NeZero m] (i : Fin 3 → Fin m) :
    (Fin 3 → Fin m) ≃ (Fin 3 → Fin m) :=
  Equiv.addLeft i

private def sparseMeshSignedIndex {m : ℕ} (i : Fin m) : ℤ :=
  if 2 * i.val ≤ m then i.val else (i.val : ℤ) - m

private theorem sparseMeshSignedIndex_injective (m : ℕ) :
    Injective (sparseMeshSignedIndex : Fin m → ℤ) := by
  intro i j hij
  apply Fin.ext
  unfold sparseMeshSignedIndex at hij
  split at hij <;> split at hij <;> omega

private theorem sparseMesh_centerDiff (L : SideLength) {m : ℕ} [NeZero m]
    (h i : Fin m) :
    ((torusMeshWidth L m * ((h + i).val + 1 / 2 : ℝ) : ℝ) : AddCircle L.val) -
      ((torusMeshWidth L m * (h.val + 1 / 2 : ℝ) : ℝ) : AddCircle L.val) =
      ((torusMeshWidth L m * (sparseMeshSignedIndex i : ℝ) : ℝ) : AddCircle L.val) := by
  let d := torusMeshWidth L m
  have hm : 0 < m := NeZero.pos m
  have hdm : d * (m : ℝ) = L.val := sparseMeshWidth_mul L hm
  have hMod : (((h + i).val : ℕ) : ℝ) = (h.val : ℝ) + i.val -
      (m : ℝ) * ((h.val + i.val) / m : ℕ) := by
    rw [Fin.val_add]
    have hCast : (((h.val + i.val) % m : ℕ) : ℝ) +
        (m : ℝ) * ((h.val + i.val) / m : ℕ) = h.val + i.val := by
      exact_mod_cast Nat.mod_add_div (h.val + i.val) m
    linarith
  have hPeriod (n : ℕ) : ((L.val * (n : ℝ) : ℝ) : AddCircle L.val) = 0 := by
    rw [mul_comm, ← nsmul_eq_mul, AddCircle.coe_nsmul, AddCircle.coe_period, nsmul_zero]
  rw [← AddCircle.coe_sub]
  change ((d * ((h + i).val + 1 / 2) - d * (h.val + 1 / 2) : ℝ) : AddCircle L.val) =
    ((d * (sparseMeshSignedIndex i : ℝ) : ℝ) : AddCircle L.val)
  rw [hMod]
  have hAlg : d * ((h.val + i.val - (m : ℝ) * ((h.val + i.val) / m : ℕ)) + 1 / 2) -
      d * (h.val + 1 / 2) = d * i.val - L.val * ((h.val + i.val) / m : ℕ) := by
    rw [← hdm]
    ring
  rw [hAlg, AddCircle.coe_sub, hPeriod, sub_zero, sparseMeshSignedIndex]
  split
  · rw [Int.cast_natCast]
  · rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, mul_sub, hdm,
      AddCircle.coe_sub, AddCircle.coe_period, sub_zero]

private theorem sparseMesh_abs_signedIndex_le (L : SideLength) {m : ℕ} (hm : 0 < m)
    (i : Fin m) : |torusMeshWidth L m * (sparseMeshSignedIndex i : ℝ)| ≤ L.val / 2 := by
  let d := torusMeshWidth L m
  have hd := sparseMeshWidth_pos L hm
  have hdm : d * (m : ℝ) = L.val := sparseMeshWidth_mul L hm
  have hi : (i.val : ℝ) < m := by exact_mod_cast i.isLt
  change |d * (sparseMeshSignedIndex i : ℝ)| ≤ L.val / 2
  rw [abs_mul, abs_of_pos hd, ← hdm]
  unfold sparseMeshSignedIndex
  split
  · rename_i h
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    have hR : 2 * (i.val : ℝ) ≤ m := by exact_mod_cast h
    have hMul := mul_le_mul_of_nonneg_left hR hd.le
    linarith
  · rename_i h
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, abs_of_neg (sub_neg.mpr hi)]
    have hR : (m : ℝ) < 2 * i.val := by exact_mod_cast Nat.lt_of_not_ge h
    have hMul := mul_le_mul_of_nonneg_left hR.le hd.le
    linarith

private theorem sparseMesh_centerDistance_sq (L : SideLength) {m : ℕ} [NeZero m]
    (h i : Fin 3 → Fin m) :
    torusDistance L (torusMeshCenter L ((sparseMeshOffset h) i)) (torusMeshCenter L h) ^ 2 =
      torusMeshWidth L m ^ 2 * ∑ j, (sparseMeshSignedIndex (i j) : ℝ) ^ 2 := by
  unfold torusDistance
  rw [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hC := sparseMesh_centerDiff L (h j) (i j)
  have hCoord : dist (torusMeshCenter L ((sparseMeshOffset h) i) j) (torusMeshCenter L h j) =
      |torusMeshWidth L m * (sparseMeshSignedIndex (i j) : ℝ)| := by
    rw [dist_eq_norm]
    change ‖((torusMeshWidth L m * ((h j + i j).val + 1 / 2 : ℝ) : ℝ) : AddCircle L.val) -
      ((torusMeshWidth L m * ((h j).val + 1 / 2 : ℝ) : ℝ) : AddCircle L.val)‖ = _
    rw [hC]
    apply (AddCircle.norm_coe_eq_abs_iff L.val L.property.ne').mpr
    rw [abs_of_pos L.property]
    exact sparseMesh_abs_signedIndex_le L (NeZero.pos m) (i j)
  rw [hCoord, sq_abs, mul_pow]

private theorem sparseMesh_summable_gaussian (c : ℝ) (hc : 0 < c) :
    Summable (fun n : ℤ ↦ Real.exp (-c * (n : ℝ) ^ 2)) := by
  have hNat : Summable (fun n : ℕ ↦ Real.exp (-c * (n : ℝ) ^ 2)) := by
    apply Real.summable_exp_nat_mul_of_ge (neg_neg_of_pos hc)
    intro n
    by_cases hn : n = 0
    · simp [hn]
    · have hOne : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      simpa only [mul_one, pow_two] using mul_le_mul_of_nonneg_left hOne (Nat.cast_nonneg n)
  exact summable_int_iff_summable_nat_and_neg.mpr
    ⟨by simpa only [Int.cast_natCast] using hNat,
      by simpa only [Int.cast_neg, Int.cast_natCast, neg_sq] using hNat⟩

private theorem sparseMesh_gaussianSum_le (c : ℝ) (hc : 0 < c) (m : ℕ) :
    (∑ i : Fin 3 → Fin m, Real.exp (-c * ∑ j, (sparseMeshSignedIndex (i j) : ℝ) ^ 2)) ≤
      (∑' n : ℤ, Real.exp (-c * (n : ℝ) ^ 2)) ^ 3 := by
  let f (n : ℤ) := Real.exp (-c * (n : ℝ) ^ 2)
  have hf : ∀ n, 0 ≤ f n := fun _ ↦ Real.exp_nonneg _
  have hs : Summable f := sparseMesh_summable_gaussian c hc
  have hSum : (∑ i : Fin m, f (sparseMeshSignedIndex i)) ≤ ∑' n, f n := by
    rw [← Finset.sum_image (sparseMeshSignedIndex_injective m).injOn]
    exact hs.sum_le_tsum _ (fun n _ ↦ hf n)
  calc
    _ = ∑ i : Fin 3 → Fin m, ∏ j, f (sparseMeshSignedIndex (i j)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum, Real.exp_sum]
    _ = ∏ _j : Fin 3, ∑ i : Fin m, f (sparseMeshSignedIndex i) :=
      (Fintype.prod_sum (fun (_ : Fin 3) (i : Fin m) ↦ f (sparseMeshSignedIndex i))).symm
    _ ≤ ∏ _j : Fin 3, ∑' n, f n :=
      Finset.prod_le_prod₀ (fun _ _ ↦ Finset.sum_nonneg (fun _ _ ↦ hf _)) (fun _ _ ↦ hSum)
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

set_option maxHeartbeats 600000 in
private theorem sparseMesh_heatBound {κ C : ℝ} (hκ : 1 ≤ κ) (hC : 0 ≤ C)
    (L : SideLength) {m : ℕ} [NeZero m] {t : ℝ} (ht : 0 < t)
    (hLo : torusMeshWidth L m / κ ≤ Real.sqrt t)
    (hHi : Real.sqrt t ≤ κ * torusMeshWidth L m)
    (hGaussian : ∀ x y, freeTorusHeatKernel L t x y ≤ ENNReal.ofReal
      (C / (Real.sqrt t) ^ 3 * Real.exp (-(torusDistance L x y) ^ 2 / (8 * t))))
    (h i : Fin 3 → Fin m) {x y : Torus L}
    (hx : torusDistance L (torusMeshCenter L h) x ≤ 6 * torusMeshWidth L m)
    (hy : y ∈ torusMeshCell L ((sparseMeshOffset h) i)) :
    freeTorusHeatKernel L t x y ≤ ENNReal.ofReal
      (C * κ ^ 3 * Real.exp (11 * κ ^ 2) / torusMeshWidth L m ^ 3 *
        Real.exp (-(1 / (16 * κ ^ 2)) * ∑ j, (sparseMeshSignedIndex (i j) : ℝ) ^ 2)) := by
  let d := torusMeshWidth L m
  let v := torusDistance L x y
  let D := torusDistance L (torusMeshCenter L ((sparseMeshOffset h) i)) (torusMeshCenter L h)
  let S := ∑ j, (sparseMeshSignedIndex (i j) : ℝ) ^ 2
  have hd : 0 < d := sparseMeshWidth_pos L (NeZero.pos m)
  have hκ₀ : 0 < κ := by linarith
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
  have hEq : D ^ 2 = d ^ 2 * S := sparseMesh_centerDistance_sq L h i
  have hTri : D ≤ v + 9 * d := by
    have hY := torusDistance_le_of_mem_torusMeshCell L (NeZero.pos m) ((sparseMeshOffset h) i)
      (sparseMeshCenter_mem L (NeZero.pos m) _) hy
    have hA := torusDistance_triangle L (torusMeshCenter L h) x (torusMeshCenter L ((sparseMeshOffset h) i))
    have hB := torusDistance_triangle L x y (torusMeshCenter L ((sparseMeshOffset h) i))
    rw [torusDistance_comm L (torusMeshCenter L h) _] at hA
    rw [torusDistance_comm L y _] at hB
    linarith only [hA, hB, hY, hx]
  have hGeom : d ^ 2 * S ≤ 2 * v ^ 2 + 162 * d ^ 2 := by
    rw [← hEq]
    have hSq := pow_le_pow_left₀ hD hTri 2
    nlinarith only [hSq, sq_nonneg (v - 9 * d)]
  have htLo : d ^ 2 / κ ^ 2 ≤ t := by
    rw [← div_pow, ← Real.sq_sqrt ht.le]
    exact pow_le_pow_left₀ (div_nonneg hd.le hκ₀.le) hLo 2
  have htHi : t ≤ κ ^ 2 * d ^ 2 := by
    rw [← mul_pow, ← Real.sq_sqrt ht.le]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hHi 2
  have hA : 162 * d ^ 2 / (16 * t) ≤ 11 * κ ^ 2 := by
    apply (div_le_iff₀ (by positivity : 0 < 16 * t)).mpr
    have h := (div_le_iff₀ (sq_pos_of_pos hκ₀)).mp htLo
    nlinarith only [h, mul_nonneg ht.le (sq_nonneg κ)]
  have hB : S / (16 * κ ^ 2) ≤ d ^ 2 * S / (16 * t) := by
    apply (div_le_div_iff₀ (by positivity : 0 < 16 * κ ^ 2) (by positivity : 0 < 16 * t)).mpr
    have h := mul_le_mul_of_nonneg_left htHi hS
    nlinarith only [h]
  have hExp : -(v ^ 2) / (8 * t) ≤ 11 * κ ^ 2 + (-(1 / (16 * κ ^ 2)) * S) := by
    have h : -(v ^ 2) / (8 * t) ≤ 162 * d ^ 2 / (16 * t) - d ^ 2 * S / (16 * t) := by
      have hDiv := div_le_div_of_nonneg_right hGeom (show 0 ≤ 16 * t by positivity)
      rw [add_div, show 2 * v ^ 2 / (16 * t) = v ^ 2 / (8 * t) by ring] at hDiv
      rw [neg_div]
      linarith only [hDiv]
    have hAlg : -(1 / (16 * κ ^ 2)) * S = -(S / (16 * κ ^ 2)) := by ring
    rw [hAlg]
    linarith only [h, hA, hB]
  have hNorm : C / (Real.sqrt t) ^ 3 ≤ C * κ ^ 3 / d ^ 3 := by
    have h := div_le_div_of_nonneg_left hC (by positivity : 0 < (d / κ) ^ 3)
      (pow_le_pow_left₀ (div_nonneg hd.le hκ₀.le) hLo 3)
    have hAlg : C / (d / κ) ^ 3 = C * κ ^ 3 / d ^ 3 := by
      rw [div_pow, div_div_eq_mul_div]
    exact h.trans_eq hAlg
  refine (hGaussian x y).trans (ENNReal.ofReal_le_ofReal ?_)
  change C / (Real.sqrt t) ^ 3 * Real.exp (-(v ^ 2) / (8 * t)) ≤
    C * κ ^ 3 * Real.exp (11 * κ ^ 2) / d ^ 3 * Real.exp (-(1 / (16 * κ ^ 2)) * S)
  calc
    _ ≤ (C * κ ^ 3 / d ^ 3) * Real.exp (11 * κ ^ 2 + (-(1 / (16 * κ ^ 2)) * S)) :=
      mul_le_mul hNorm (Real.exp_le_exp.mpr hExp) (Real.exp_nonneg _) (by positivity)
    _ = _ := by rw [Real.exp_add]; ring

private theorem sparseMesh_uniformBound {κ : ℝ} (hκ : 1 ≤ κ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (L : SideLength) {m : ℕ} [NeZero m] {t : ℝ},
      0 < t → t ≤ L.val ^ 2 → torusMeshWidth L m / κ ≤ Real.sqrt t →
      Real.sqrt t ≤ κ * torusMeshWidth L m →
      ∃ bound : (Fin 3 → Fin m) → ℝ≥0∞,
        (∑ i, bound i) ≤ ENNReal.ofReal (A / torusMeshWidth L m ^ 3) ∧
        ∀ (h i : Fin 3 → Fin m) (x y : Torus L),
          torusDistance L (torusMeshCenter L h) x ≤ 6 * torusMeshWidth L m →
          y ∈ torusMeshCell L ((sparseMeshOffset h) i) →
          freeTorusHeatKernel L t x y ≤ bound i := by
  obtain ⟨C, hC, hGaussian⟩ := exists_sparseField_freeTorusHeatKernel_gaussian_bound
  let c := 1 / (16 * κ ^ 2)
  let G := ∑' n : ℤ, Real.exp (-c * (n : ℝ) ^ 2)
  let B := C * κ ^ 3 * Real.exp (11 * κ ^ 2)
  have hκ₀ : 0 < κ := by linarith
  have hc : 0 < c := by dsimp only [c]; positivity
  have hG : 0 ≤ G := tsum_nonneg fun n ↦ Real.exp_nonneg _
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  refine ⟨B * G ^ 3, by positivity, ?_⟩
  intro L m _ t ht htL hLo hHi
  let d := torusMeshWidth L m
  let f (i : Fin 3 → Fin m) := Real.exp (-c * ∑ j, (sparseMeshSignedIndex (i j) : ℝ) ^ 2)
  have hd : 0 < d := sparseMeshWidth_pos L (NeZero.pos m)
  refine ⟨fun i ↦ ENNReal.ofReal (B / d ^ 3 * f i), ?_, ?_⟩
  · rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ mul_nonneg (by positivity) (Real.exp_nonneg _)),
      ← Finset.mul_sum]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ (B / d ^ 3) * G ^ 3 :=
        mul_le_mul_of_nonneg_left (sparseMesh_gaussianSum_le c hc m) (by positivity)
      _ = _ := by change B / d ^ 3 * G ^ 3 = B * G ^ 3 / d ^ 3; ring
  · intro h i x y hx hy
    exact sparseMesh_heatBound hκ hC L ht hLo hHi (hGaussian L ht htL) h i hx hy

private theorem sparseMesh_iUnion (L : SideLength) {m : ℕ} (hm : 0 < m) :
    (⋃ i : Fin 3 → Fin m, torusMeshCell L i) = univ := by
  ext x
  constructor
  · intro _
    exact mem_univ x
  · intro _
    exact mem_iUnion.mpr (exists_mem_torusMeshCell L hm x)

private theorem sparseMesh_offset_overlap {I : Type*} [Fintype I] {m : ℕ} [NeZero m]
    (home : I → Fin 3 → Fin m) (overlap : ℕ)
    (hOverlap : ∀ c, ((Finset.univ : Finset I).filter (fun i ↦ home i = c)).card ≤ overlap)
    (a c : Fin 3 → Fin m) :
    ((Finset.univ : Finset I).filter (fun i ↦ sparseMeshOffset (home i) a = c)).card ≤ overlap := by
  have h : (Finset.univ : Finset I).filter (fun i ↦ sparseMeshOffset (home i) a = c) =
      (Finset.univ : Finset I).filter (fun i ↦ home i = (Equiv.addRight a).symm c) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change (Equiv.addRight a) (home i) = c ↔ home i = (Equiv.addRight a).symm c
    exact (Equiv.eq_symm_apply _).symm
  rw [h]
  exact hOverlap _

/-- The physical Gaussian convolutions over the probe centers are controlled
by the coarse mass estimate. Multiplicity of the home cells only enters the
term proportional to excess energy. -/
theorem exists_sparseField_sum_freeHeat_le {κ : ℝ} (hκ : 1 ≤ κ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (L : SideLength) {m : ℕ} [NeZero m] {t : ℝ},
      0 < t → t ≤ L.val ^ 2 → torusMeshWidth L m / κ ≤ Real.sqrt t →
      Real.sqrt t ≤ κ * torusMeshWidth L m →
      ∀ {I : Type*} [Fintype I] (home : I → Fin 3 → Fin m) (x : I → Torus L)
      (ρ : Torus L → ℝ≥0∞) (_hρ : Measurable ρ) (overlap : ℕ) (cellVolume energy : ℝ≥0∞),
      (∀ i, torusDistance L (torusMeshCenter L (home i)) (x i) ≤ 6 * torusMeshWidth L m) →
      (∀ c, ((Finset.univ : Finset I).filter (fun i ↦ home i = c)).card ≤ overlap) →
      (∀ s : Finset (Fin 3 → Fin m), s.card ≤ Fintype.card I →
        (∑ c ∈ s, ∫⁻ y in torusMeshCell L c, ρ y) ≤ (s.card : ℝ≥0∞) * cellVolume + energy) →
      (∑ i, ∫⁻ y, freeTorusHeatKernel L t (x i) y * ρ y) ≤
        ENNReal.ofReal (A / torusMeshWidth L m ^ 3) *
          ((Fintype.card I : ℝ≥0∞) * cellVolume + (overlap : ℝ≥0∞) * energy) := by
  obtain ⟨A, hA, hUniform⟩ := sparseMesh_uniformBound hκ
  refine ⟨A, hA, ?_⟩
  intro L m _ t ht htL hLo hHi I _ home x ρ hρ overlap cellVolume energy hx hOverlap hCoarse
  obtain ⟨bound, hBound, hHeat⟩ := hUniform L ht htL hLo hHi
  exact (sparseField_sum_kernel_le volume (torusMeshCell L) (measurableSet_torusMeshCell L)
    (pairwise_disjoint_torusMeshCell L (NeZero.pos m)) (sparseMesh_iUnion L (NeZero.pos m))
    ρ hρ (fun i y ↦ freeTorusHeatKernel L t (x i) y) (fun i ↦ sparseMeshOffset (home i))
    bound overlap cellVolume energy (fun i a y hy ↦ hHeat (home i) a (x i) y (hx i) hy)
    (sparseMesh_offset_overlap home overlap hOverlap) hCoarse).trans (mul_le_mul' hBound le_rfl)

/-- For small probes within the distance bound from their home centers, the
integrated smoothing inequality incurs the same multiplicity factor. The
probe measure can include the strength of the static field. -/
theorem exists_sparseField_sum_freeHeat_probeMass_le {κ : ℝ} (hκ : 1 ≤ κ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (L : SideLength) {m : ℕ} [NeZero m] {t : ℝ},
      0 < t → t ≤ L.val ^ 2 → torusMeshWidth L m / κ ≤ Real.sqrt t →
      Real.sqrt t ≤ κ * torusMeshWidth L m →
      ∀ {I J : Type*} [Fintype I] [Fintype J]
      (ν : Measure (Torus L)) (home : I → Fin 3 → Fin m) (probe : I → Set (Torus L))
      (_hProbe : ∀ i, MeasurableSet (probe i)) (ρ : Torus L → ℝ≥0∞)
      (density : J → Torus L → ℝ≥0∞) (_hDensity : ∀ j, Measurable (density j))
      (overlap : ℕ) (cellVolume probeMass base gain : ℝ≥0∞) (energy : J → ℝ≥0∞),
      (∀ i, ν (probe i) ≤ probeMass) →
      (∀ i x, x ∈ probe i → torusDistance L (torusMeshCenter L (home i)) x ≤ 6 * torusMeshWidth L m) →
      (∀ i x, x ∈ probe i →
        ρ x ≤ base + gain * ∑ j, ∫⁻ y, freeTorusHeatKernel L t x y * density j y) →
      (∀ c, ((Finset.univ : Finset I).filter (fun i ↦ home i = c)).card ≤ overlap) →
      (∀ j (s : Finset (Fin 3 → Fin m)), s.card ≤ Fintype.card I →
        (∑ c ∈ s, ∫⁻ y in torusMeshCell L c, density j y) ≤ (s.card : ℝ≥0∞) * cellVolume + energy j) →
      (∑ i, ∫⁻ x in probe i, ρ x ∂ν) ≤ probeMass *
        ((Fintype.card I : ℝ≥0∞) * base + gain * ENNReal.ofReal (A / torusMeshWidth L m ^ 3) *
          ∑ j, ((Fintype.card I : ℝ≥0∞) * cellVolume + (overlap : ℝ≥0∞) * energy j)) := by
  obtain ⟨A, hA, hUniform⟩ := sparseMesh_uniformBound hκ
  refine ⟨A, hA, ?_⟩
  intro L m _ t ht htL hLo hHi I J _ _ ν home probe hProbe ρ density hDensity
    overlap cellVolume probeMass base gain energy hMass hx hSmooth hOverlap hCoarse
  obtain ⟨bound, hBound, hHeat⟩ := hUniform L ht htL hLo hHi
  refine (sparseField_sum_probeMass_le volume ν (torusMeshCell L) (measurableSet_torusMeshCell L)
    (pairwise_disjoint_torusMeshCell L (NeZero.pos m)) (sparseMesh_iUnion L (NeZero.pos m))
    probe hProbe ρ density hDensity (freeTorusHeatKernel L t) (fun i ↦ sparseMeshOffset (home i))
    bound overlap cellVolume probeMass base gain energy hMass hSmooth
    (fun i x hi a y hy ↦ hHeat (home i) a x y (hx i x hi) hy)
    (sparseMesh_offset_overlap home overlap hOverlap) hCoarse).trans ?_
  gcongr

/-- Each side-width cell is contained in the torus ball of radius one
width about its center. -/
theorem sparseField_torusMeshCell_dist_center_le (L : SideLength) {m : ℕ} (hm : 0 < m)
    (c : Fin 3 → Fin m) {x : Torus L} (hx : x ∈ torusMeshCell L c) :
    torusDistance L (torusMeshCenter L c) x ≤ torusMeshWidth L m := by
  let d := torusMeshWidth L m
  have hd := sparseMeshWidth_pos L hm
  have hCoord (j : Fin 3) : dist (torusMeshCenter L c j) (x j) ≤ d / 2 := by
    let u := (AddCircle.equivIoc L.val 0 (x j)).val
    let v := d * ((c j).val + 1 / 2 : ℝ)
    have hu : u ∈ Ioc (d * ((c j).val : ℝ)) (d * ((c j).val + 1 : ℕ)) :=
      Set.mem_univ_pi.mp hx j
    rw [Nat.cast_add, Nat.cast_one] at hu
    have hReal : |v - u| ≤ d / 2 := by
      apply abs_le.mpr
      dsimp only [v]
      constructor <;> linarith only [hu.1, hu.2]
    have hProj : (u : AddCircle L.val) = x j :=
      (AddCircle.equivIoc L.val 0).symm_apply_apply (x j)
    change dist (v : AddCircle L.val) (x j) ≤ d / 2
    rw [← hProj, dist_eq_norm, ← AddCircle.coe_sub]
    by_cases h : |v - u| ≤ L.val / 2
    · rw [(AddCircle.norm_coe_eq_abs_iff L.val L.property.ne').mpr
        (by simpa only [abs_of_pos L.property] using h)]
      exact hReal
    · exact (AddCircle.norm_le_half_period L.val L.property.ne').trans
        (by rw [abs_of_pos L.property]; linarith only [hReal, lt_of_not_ge h])
  unfold torusDistance
  apply (Real.sqrt_le_iff).mpr
  refine ⟨hd.le, ?_⟩
  calc
    _ ≤ ∑ _j : Fin 3, (d / 2) ^ 2 :=
      Finset.sum_le_sum (fun j _ ↦ pow_le_pow_left₀ dist_nonneg (hCoord j) 2)
    _ ≤ _ := by rw [Fin.sum_univ_three]; nlinarith only [sq_nonneg d]

/-- Sparseness on physical torus balls bounds the multiplicity of every
home cell, uniformly under translations of the centers. -/
theorem sparseField_torusMesh_homeMultiplicity_le {I : Type*} [Fintype I]
    (L : SideLength) {m : ℕ} (hm : 0 < m) (home : I → Fin 3 → Fin m) (z : I → Torus L)
    (hHome : ∀ i, z i ∈ torusMeshCell L (home i)) (overlap : ℕ)
    (hBall : ∀ x : Torus L, ((Finset.univ : Finset I).filter
      (fun i ↦ torusDistance L x (z i) ≤ torusMeshWidth L m)).card ≤ overlap)
    (c : Fin 3 → Fin m) : ((Finset.univ : Finset I).filter (fun i ↦ home i = c)).card ≤ overlap := by
  classical
  refine le_trans ?_ (hBall (torusMeshCenter L c))
  apply Finset.card_le_card
  intro i hi
  have h := (Finset.mem_filter.mp hi).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,
    sparseField_torusMeshCell_dist_center_le L hm c (by simpa only [← h] using hHome i)⟩

/-- Sufficiently separated roots have distinct home cells, so the common
periodic offset does not increase the number of coarse mass bounds used. -/
theorem sparseField_torusMesh_homeMultiplicity_le_one {I : Type*} [Fintype I]
    (L : SideLength) {m : ℕ} (hm : 0 < m) (home : I → Fin 3 → Fin m) (z : I → Torus L)
    (hHome : ∀ i, z i ∈ torusMeshCell L (home i))
    (hSep : Pairwise fun i j ↦ 2 * torusMeshWidth L m < torusDistance L (z i) (z j))
    (c : Fin 3 → Fin m) : ((Finset.univ : Finset I).filter (fun i ↦ home i = c)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  by_contra hij
  have hi' : z i ∈ torusMeshCell L c := by simpa only [(Finset.mem_filter.mp hi).2] using hHome i
  have hj' : z j ∈ torusMeshCell L c := by simpa only [(Finset.mem_filter.mp hj).2] using hHome j
  have hI := sparseField_torusMeshCell_dist_center_le L hm c hi'
  have hJ := sparseField_torusMeshCell_dist_center_le L hm c hj'
  have hTri := torusDistance_triangle L (z i) (torusMeshCenter L c) (z j)
  rw [torusDistance_comm L (z i) (torusMeshCenter L c)] at hTri
  linarith only [hSep hij, hI, hJ, hTri]

/-- Summing essential suprema of the smoothed density over torus regions.
The sector smoothing input is only required almost everywhere on each region. -/
theorem exists_sparseField_sum_freeHeat_essSup_le {κ : ℝ} (hκ : 1 ≤ κ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (L : SideLength) {m : ℕ} [NeZero m] {t : ℝ},
      0 < t → t ≤ L.val ^ 2 → torusMeshWidth L m / κ ≤ Real.sqrt t →
      Real.sqrt t ≤ κ * torusMeshWidth L m →
      ∀ {I J : Type*} [Fintype I] [Fintype J]
      (ν : Measure (Torus L)) (home : I → Fin 3 → Fin m) (probe : I → Set (Torus L))
      (_hProbe : ∀ i, MeasurableSet (probe i)) (ρ : Torus L → ℝ≥0∞)
      (density : J → Torus L → ℝ≥0∞) (_hDensity : ∀ j, Measurable (density j))
      (overlap : ℕ) (cellVolume base gain : ℝ≥0∞) (energy : J → ℝ≥0∞),
      (∀ i x, x ∈ probe i → torusDistance L (torusMeshCenter L (home i)) x ≤ 6 * torusMeshWidth L m) →
      (∀ i, ∀ᵐ x ∂(ν.restrict (probe i)),
        ρ x ≤ base + gain * ∑ j, ∫⁻ y, freeTorusHeatKernel L t x y * density j y) →
      (∀ c, ((Finset.univ : Finset I).filter (fun i ↦ home i = c)).card ≤ overlap) →
      (∀ j (s : Finset (Fin 3 → Fin m)), s.card ≤ Fintype.card I →
        (∑ c ∈ s, ∫⁻ y in torusMeshCell L c, density j y) ≤ (s.card : ℝ≥0∞) * cellVolume + energy j) →
      (∑ i, essSup ρ (ν.restrict (probe i))) ≤
        (Fintype.card I : ℝ≥0∞) * base + gain * ENNReal.ofReal (A / torusMeshWidth L m ^ 3) *
          ∑ j, ((Fintype.card I : ℝ≥0∞) * cellVolume + (overlap : ℝ≥0∞) * energy j) := by
  obtain ⟨A, hA, hUniform⟩ := sparseMesh_uniformBound hκ
  refine ⟨A, hA, ?_⟩
  intro L m _ t ht htL hLo hHi I J _ _ ν home probe hProbe ρ density hDensity
    overlap cellVolume base gain energy hx hSmooth hOverlap hCoarse
  obtain ⟨bound, hBound, hHeat⟩ := hUniform L ht htL hLo hHi
  refine (sparseField_sum_essSup_le volume ν (torusMeshCell L) (measurableSet_torusMeshCell L)
    (pairwise_disjoint_torusMeshCell L (NeZero.pos m)) (sparseMesh_iUnion L (NeZero.pos m))
    probe hProbe ρ density hDensity (freeTorusHeatKernel L t) (fun i ↦ sparseMeshOffset (home i))
    bound overlap cellVolume base gain energy hSmooth
    (fun i x hi a y hy ↦ hHeat (home i) a x y (hx i x hi) hy)
    (sparseMesh_offset_overlap home overlap hOverlap) hCoarse).trans ?_
  gcongr

end
end BoseEinstein
