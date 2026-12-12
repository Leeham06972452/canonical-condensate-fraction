import BoseEinstein.SparseFieldTorusGrowthMesh
import BoseEinstein.UniformRootContact

/-! Uniform translated density caps from Gaussian smoothing and coarse cell masses. -/
namespace BoseEinstein

open Filter MeasureTheory Set OAI.HardSphere
open scoped ENNReal

open private sparseField_torusDistance_add_right from BoseEinstein.SparseFieldTorusGrowthMesh
open private sparseMesh_iUnion from BoseEinstein.SparseFieldTorusSmoothingMesh
open private measurePreserving_torus_add_right from BoseEinstein.UniformRootContact

noncomputable section

private theorem meshCellHome_exists (L : SideLength) {m : ℕ} (hm : 0 < m) (x : Torus L) :
    ∃ c : Fin 3 → Fin m, x ∈ torusMeshCell L c := by
  have hx : x ∈ ⋃ c : Fin 3 → Fin m, torusMeshCell L c := by rw [sparseMesh_iUnion L hm]; trivial
  exact mem_iUnion.mp hx

set_option maxHeartbeats 2300000 in
/-- Smoothing at a healing-scale mesh gives simultaneous caps for arbitrary common
shifts. The first conclusion is for deterministic centers. The second sums the
essential suprema over translated neighborhoods of the separated reference centers. -/
theorem exists_sparseField_commonTranslateCap_of_coarse {B G D : ℝ}
    (hB : 0 ≤ B) (hG : 0 ≤ G) (hD : 0 ≤ D) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (L : SideLength) {m : ℕ} [NeZero m] {K t : ℝ},
      1 ≤ K → 4 * K < L.val → K ≤ torusMeshWidth L m → torusMeshWidth L m ≤ 2 * K →
      K ^ 2 / 4 ≤ t → t ≤ K ^ 2 →
      ∀ {I J : Type*} [Fintype I] (reference : I → Torus L)
        (_hSep : Pairwise fun i j ↦ 2 * torusMeshWidth L m < torusDistance L (reference i) (reference j))
        (ρ : J → Torus L → ℝ≥0∞) (_hρ : ∀ j, Measurable (ρ j)),
      (∀ j, ∃ bath : Fin 2 → J, ∀ᵐ x ∂(volume : Measure (Torus L)),
        ρ j x ≤ ENNReal.ofReal B + ENNReal.ofReal G *
          ∑ k : Fin 2, ∫⁻ y, freeTorusHeatKernel L t x y * ρ (bath k) y) →
      (∀ j (s : Finset (Fin 3 → Fin m)), s.card ≤ Fintype.card I →
        (∑ c ∈ s, ∫⁻ y in torusMeshCell L c, ρ j y) ≤
          (Fintype.card I : ℝ≥0∞) * ENNReal.ofReal (D * torusMeshWidth L m ^ 3)) →
      (∀ j (center : I → Torus L),
        (∀ i, torusDistance L (reference i) (center i) ≤ 3 * torusMeshWidth L m) →
        ∀ᵐ z ∂(volume : Measure (Torus L)), (∑ i, ρ j (z + center i)) ≤
          (Fintype.card I : ℝ≥0∞) * ENNReal.ofReal A) ∧
      (∀ j (probe : I → Set (Torus L)) (z : Torus L),
        (∀ i, MeasurableSet (probe i)) →
        (∀ i x, x ∈ probe i → torusDistance L (z + reference i) x ≤ 3 * torusMeshWidth L m) →
        (∑ i, essSup (ρ j) ((volume : Measure (Torus L)).restrict (probe i))) ≤
          (Fintype.card I : ℝ≥0∞) * ENNReal.ofReal A) := by
  classical
  obtain ⟨F, hF, hFree⟩ := exists_sparseField_sum_freeHeat_le (κ := 4) (by norm_num)
  obtain ⟨E, hE, hEss⟩ := exists_sparseField_sum_freeHeat_essSup_le (κ := 4) (by norm_num)
  let C := max F E
  let A := B + 2 * G * (C * D)
  have hC : 0 ≤ C := hF.trans (le_max_left _ _)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  refine ⟨A, hA, ?_⟩
  intro L m _ tK t hK hSide hWidth hWidth' htLo htHi I J _ reference hSep ρ hρ hSmooth hCoarse
  let K := tK
  let d := torusMeshWidth L m
  let N : ℝ≥0∞ := Fintype.card I
  let U := N * ENNReal.ofReal (D * d ^ 3)
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hd : 0 < d := hK₀.trans_le hWidth
  have ht : 0 < t := (by positivity : 0 < K ^ 2 / 4).trans_le htLo
  have htSide : t ≤ L.val ^ 2 := htHi.trans (pow_le_pow_left₀ hK₀.le (by linarith only [hSide, hK]) 2)
  have hSqrtLo : K / 2 ≤ Real.sqrt t := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ K / 2)]
    apply Real.sqrt_le_sqrt
    linarith only [htLo, show (K / 2) ^ 2 = K ^ 2 / 4 by ring]
  have hSqrtHi : Real.sqrt t ≤ K := (Real.sqrt_le_sqrt htHi).trans_eq (Real.sqrt_sq hK₀.le)
  have htSqrtLo : d / 4 ≤ Real.sqrt t := by linarith only [hWidth', hSqrtLo]
  have htSqrtHi : Real.sqrt t ≤ 4 * d := by linarith only [hSqrtHi, hWidth, hd]
  have hMass (X : ℝ) (hX : 0 ≤ X) :
      ENNReal.ofReal (X / d ^ 3) * U = N * ENNReal.ofReal (X * D) := by
    calc
      _ = N * (ENNReal.ofReal (X / d ^ 3) * ENNReal.ofReal (D * d ^ 3)) := by dsimp only [U]; ac_rfl
      _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ X / d ^ 3)]
        congr 2
        field_simp [hd.ne']
  have hBudget :
      N * ENNReal.ofReal B + ENNReal.ofReal G * (N * ENNReal.ofReal (C * D) +
        N * ENNReal.ofReal (C * D)) = N * ENNReal.ofReal A := by
    have hTwo : (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) := by rw [ENNReal.ofReal_ofNat]
    rw [← two_mul]
    calc
      _ = N * (ENNReal.ofReal B + ENNReal.ofReal G * 2 * ENNReal.ofReal (C * D)) := by
        rw [mul_add]
        ac_rfl
      _ = _ := by
        rw [hTwo, ← ENNReal.ofReal_mul hG, ← ENNReal.ofReal_mul (by positivity : 0 ≤ G * 2),
          ← ENNReal.ofReal_add hB (by positivity)]
        congr 2
        dsimp only [A]
        ring
  let home (z : Torus L) (i : I) := Classical.choose (meshCellHome_exists L (NeZero.pos m) (z + reference i))
  have hHome (z : Torus L) (i : I) : z + reference i ∈ torusMeshCell L (home z i) :=
    Classical.choose_spec (meshCellHome_exists L (NeZero.pos m) (z + reference i))
  have hOverlap (z : Torus L) (c : Fin 3 → Fin m) :=
    sparseField_torusMesh_homeMultiplicity_le_one L (NeZero.pos m) (home z)
      (fun i ↦ z + reference i) (hHome z) (by
        intro i j hij
        simpa only [add_comm z, sparseField_torusDistance_add_right] using hSep hij) c
  have hDist (z : Torus L) (i : I) (x : Torus L)
      (hx : torusDistance L (z + reference i) x ≤ 3 * d) :
      torusDistance L (torusMeshCenter L (home z i)) x ≤ 6 * d := by
    have h := sparseField_torusMeshCell_dist_center_le L (NeZero.pos m) (home z i) (hHome z i)
    have hTri := torusDistance_triangle L (torusMeshCenter L (home z i)) (z + reference i) x
    linarith only [h, hTri, hx, hd]
  have hCells (j : J) (s : Finset (Fin 3 → Fin m)) (hs : s.card ≤ Fintype.card I) :
      (∑ c ∈ s, ∫⁻ y in torusMeshCell L c, ρ j y) ≤ (s.card : ℝ≥0∞) * 0 + U := by
    simpa only [mul_zero, zero_add] using hCoarse j s hs
  constructor
  · intro j center hNear
    obtain ⟨bath, hBath⟩ := hSmooth j
    have hJoint : ∀ᵐ z ∂(volume : Measure (Torus L)), ∀ i : I,
        ρ j (z + center i) ≤ ENNReal.ofReal B + ENNReal.ofReal G *
          ∑ k : Fin 2, ∫⁻ y, freeTorusHeatKernel L t (z + center i) y * ρ (bath k) y := by
      exact ae_all_iff.mpr fun i ↦ (measurePreserving_torus_add_right L (center i)).quasiMeasurePreserving.ae hBath
    filter_upwards [hJoint] with z hz
    let f (i : I) (k : Fin 2) : ℝ≥0∞ := ∫⁻ y, freeTorusHeatKernel L t (z + center i) y * ρ (bath k) y
    have hConv (k : Fin 2) : (∑ i, f i k) ≤ N * ENNReal.ofReal (C * D) := by
      have H := hFree L ht htSide htSqrtLo htSqrtHi (home z) (fun i ↦ z + center i)
        (ρ (bath k)) (hρ _) 1 0 U
        (fun i ↦ hDist z i _ (by simpa only [add_comm z, sparseField_torusDistance_add_right] using hNear i))
        (hOverlap z) (hCells (bath k))
      change (∑ i, f i k) ≤ _ at H
      simp only [mul_zero, zero_add, Nat.cast_one, one_mul] at H
      exact H.trans ((hMass F hF).trans_le
        (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hD))))
    calc
      _ ≤ ∑ i, (ENNReal.ofReal B + ENNReal.ofReal G * ∑ k, f i k) :=
        Finset.sum_le_sum fun i _ ↦ hz i
      _ = N * ENNReal.ofReal B + ENNReal.ofReal G * ∑ k, ∑ i, f i k := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N]
      _ ≤ N * ENNReal.ofReal B + ENNReal.ofReal G *
          (N * ENNReal.ofReal (C * D) + N * ENNReal.ofReal (C * D)) := by
        rw [Fin.sum_univ_two]
        exact add_le_add le_rfl (mul_le_mul' le_rfl (add_le_add (hConv 0) (hConv 1)))
      _ = _ := hBudget
  · intro j probe z hProbe hNear
    obtain ⟨bath, hBath⟩ := hSmooth j
    have h := hEss L ht htSide htSqrtLo htSqrtHi volume (home z) probe hProbe (ρ j)
      (fun k ↦ ρ (bath k)) (fun k ↦ hρ (bath k)) 1 0 (ENNReal.ofReal B) (ENNReal.ofReal G)
      (fun _ ↦ U) (fun i x hx ↦ hDist z i x (hNear i x hx))
      (fun i ↦ (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).ae_le hBath)
      (hOverlap z) (fun k ↦ hCells (bath k))
    simp only [mul_zero, zero_add, Nat.cast_one, one_mul, Fin.sum_univ_two] at h
    refine h.trans ?_
    have hM : ENNReal.ofReal (E / d ^ 3) * U ≤ N * ENNReal.ofReal (C * D) :=
      (hMass E hE).trans_le
        (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) hD)))
    rw [mul_assoc, mul_add, ← hBudget]
    exact add_le_add le_rfl (mul_le_mul' le_rfl (add_le_add hM hM))

end
end BoseEinstein
