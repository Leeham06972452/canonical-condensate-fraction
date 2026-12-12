import BoseEinstein.SparseFieldCommonTranslateMeshCap
import BoseEinstein.SparseFieldHeatBroadening

/-! Common-translate smoothing on any fixed enlargement of the healing scale. -/
namespace BoseEinstein

open Filter MeasureTheory Set OAI.HardSphere
open scoped ENNReal

open private sparseField_torusDistance_add_right from BoseEinstein.SparseFieldTorusGrowthMesh
open private meshCellHome_exists from BoseEinstein.SparseFieldCommonTranslateMeshCap
open private measurePreserving_torus_add_right from BoseEinstein.UniformRootContact

noncomputable section

set_option maxHeartbeats 2600000 in
/-- The common-translate density cap extends to any fixed healing-scale
radius around the translated reference center. Only the reference centers
need to have distinct home cells. -/
theorem exists_sparseField_commonTranslateWideCap_of_coarse (R : ℝ) {B G D : ℝ}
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
      (∀ j (center : I → Torus L), (∀ i, torusDistance L (reference i) (center i) ≤ R * K) →
        ∀ᵐ z ∂(volume : Measure (Torus L)), (∑ i, ρ j (z + center i)) ≤
          (Fintype.card I : ℝ≥0∞) * ENNReal.ofReal A) ∧
      (∀ j (probe : I → Set (Torus L)) (z : Torus L),
        (∀ i, MeasurableSet (probe i)) →
        (∀ i x, x ∈ probe i → torusDistance L (z + reference i) x ≤ R * K) →
        (∑ i, essSup (ρ j) ((volume : Measure (Torus L)).restrict (probe i))) ≤
          (Fintype.card I : ℝ≥0∞) * ENNReal.ofReal A) := by
  classical
  obtain ⟨C, hC, hBroad⟩ := exists_sparseField_freeHeat_broadened R
  obtain ⟨M, hM, hMesh⟩ := exists_sparseField_sum_freeHeat_le (κ := 2) (by norm_num)
  let G' := G * C
  let A := B + 2 * G' * (M * D)
  have hG' : 0 ≤ G' := mul_nonneg hG hC
  refine ⟨A, by dsimp only [A]; positivity, ?_⟩
  intro L m _ K t hK hSide hWidth hWidth' htLo htHi I J _ reference hSep ρ hρ hSmooth hCoarse
  let d := torusMeshWidth L m
  let N : ℝ≥0∞ := Fintype.card I
  let U := N * ENNReal.ofReal (D * d ^ 3)
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hd : 0 < d := hK₀.trans_le hWidth
  have ht : 0 < t := (by positivity : 0 < K ^ 2 / 4).trans_le htLo
  have ht' : 0 < 4 * t := by positivity
  have htSide : 4 * t ≤ L.val ^ 2 := by
    have hSq := pow_le_pow_left₀ (by positivity : 0 ≤ 4 * K) hSide.le 2
    nlinarith only [htHi, hSq, sq_nonneg K]
  have htSide₀ : t ≤ L.val ^ 2 := (by linarith only [ht] : t ≤ 4 * t).trans htSide
  have hSqrtLo : K ≤ Real.sqrt (4 * t) := by
    rw [← Real.sqrt_sq hK₀.le]
    exact Real.sqrt_le_sqrt (by linarith only [htLo])
  have hSqrtHi : Real.sqrt (4 * t) ≤ 2 * K := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * K)]
    exact Real.sqrt_le_sqrt (by nlinarith only [htHi])
  have htSqrtLo : d / 2 ≤ Real.sqrt (4 * t) := by linarith only [hWidth', hSqrtLo]
  have htSqrtHi : Real.sqrt (4 * t) ≤ 2 * d := by linarith only [hWidth, hSqrtHi]
  let f (j : J) (z : Torus L) (i : I) :=
    ∫⁻ y, freeTorusHeatKernel L (4 * t) (z + reference i) y * ρ j y
  have hConv (j : J) (z : Torus L) : (∑ i, f j z i) ≤ N * ENNReal.ofReal (M * D) := by
    let home (i : I) := Classical.choose (meshCellHome_exists L (NeZero.pos m) (z + reference i))
    have hHome (i : I) : z + reference i ∈ torusMeshCell L (home i) :=
      Classical.choose_spec (meshCellHome_exists L (NeZero.pos m) (z + reference i))
    have hOverlap := sparseField_torusMesh_homeMultiplicity_le_one L (NeZero.pos m) home
      (fun i ↦ z + reference i) hHome (by
        intro i k hik
        simpa only [add_comm z, sparseField_torusDistance_add_right] using hSep hik)
    have hDist (i : I) : torusDistance L (torusMeshCenter L (home i)) (z + reference i) ≤ 6 * d := by
      have h := sparseField_torusMeshCell_dist_center_le L (NeZero.pos m) (home i) (hHome i)
      linarith only [h, hd]
    have hCells (s : Finset (Fin 3 → Fin m)) (hs : s.card ≤ Fintype.card I) :
        (∑ c ∈ s, ∫⁻ y in torusMeshCell L c, ρ j y) ≤ (s.card : ℝ≥0∞) * 0 + U := by
      simpa only [mul_zero, zero_add] using hCoarse j s hs
    have h := hMesh L ht' htSide htSqrtLo htSqrtHi home (fun i ↦ z + reference i) (ρ j) (hρ j) 1 0 U
      hDist hOverlap hCells
    have h' : (∑ i, f j z i) ≤ ENNReal.ofReal (M / d ^ 3) * U := by
      simpa only [f, mul_zero, zero_add, Nat.cast_one, one_mul] using h
    refine h'.trans_eq ?_
    calc
      ENNReal.ofReal (M / d ^ 3) * U =
          N * (ENNReal.ofReal (M / d ^ 3) * ENNReal.ofReal (D * d ^ 3)) := by dsimp only [U]; ac_rfl
      _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ M / d ^ 3)]
        congr 2
        field_simp [hd.ne']
  let envelope (bath : Fin 2 → J) (z : Torus L) (i : I) :=
    ENNReal.ofReal B + ENNReal.ofReal G' * (∑ k, f (bath k) z i)
  have hEnvelope (bath : Fin 2 → J) (z : Torus L) :
      (∑ i, envelope bath z i) ≤ N * ENNReal.ofReal A := by
    have hTwo : (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) := by rw [ENNReal.ofReal_ofNat]
    calc
      _ = N * ENNReal.ofReal B + ENNReal.ofReal G' * ∑ k : Fin 2, ∑ i, f (bath k) z i := by
        change (∑ i, (ENNReal.ofReal B + ENNReal.ofReal G' * ∑ k : Fin 2, f (bath k) z i)) = _
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N]
      _ ≤ N * ENNReal.ofReal B + ENNReal.ofReal G' * (N * ENNReal.ofReal (M * D) +
          N * ENNReal.ofReal (M * D)) := by
        rw [Fin.sum_univ_two]
        exact add_le_add le_rfl (mul_le_mul' le_rfl (add_le_add (hConv (bath 0) z) (hConv (bath 1) z)))
      _ = _ := by
        rw [← two_mul]
        calc
          _ = N * (ENNReal.ofReal B + ENNReal.ofReal G' * 2 * ENNReal.ofReal (M * D)) := by
            rw [mul_add]
            ac_rfl
          _ = _ := by
            rw [hTwo, ← ENNReal.ofReal_mul hG', ← ENNReal.ofReal_mul (by positivity : 0 ≤ G' * 2),
              ← ENNReal.ofReal_add hB (by positivity)]
            congr 2
            dsimp only [A]
            ring
  have hPoint (bath : Fin 2 → J) (z : Torus L) (i : I) (x : Torus L)
      (hx : torusDistance L (z + reference i) x ≤ R * K) :
      ENNReal.ofReal B + ENNReal.ofReal G *
          (∑ k : Fin 2, ∫⁻ y, freeTorusHeatKernel L t x y * ρ (bath k) y) ≤ envelope bath z i := by
    have hHeat (y : Torus L) : freeTorusHeatKernel L t x y ≤
        ENNReal.ofReal C * freeTorusHeatKernel L (4 * t) (z + reference i) y := by
      rw [freeTorusHeatKernel_symm L t x y, freeTorusHeatKernel_symm L (4 * t) (z + reference i) y]
      exact hBroad L hK₀ htLo htSide₀ y x (z + reference i) (by rwa [torusDistance_comm])
    have hInt (k : Fin 2) : (∫⁻ y, freeTorusHeatKernel L t x y * ρ (bath k) y) ≤
        ENNReal.ofReal C * f (bath k) z i := by
      change _ ≤ ENNReal.ofReal C * (∫⁻ y, freeTorusHeatKernel L (4 * t) (z + reference i) y * ρ (bath k) y)
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_mono fun y ↦ (mul_le_mul' (hHeat y) le_rfl).trans_eq (mul_assoc _ _ _)
    refine (add_le_add le_rfl (mul_le_mul' le_rfl (Finset.sum_le_sum fun k _ ↦ hInt k))).trans_eq ?_
    dsimp only [envelope, G']
    rw [← Finset.mul_sum, ENNReal.ofReal_mul hG, mul_assoc]
  constructor
  · intro j center hNear
    obtain ⟨bath, hBath⟩ := hSmooth j
    have hJoint : ∀ᵐ z ∂(volume : Measure (Torus L)), ∀ i : I,
        ρ j (z + center i) ≤ ENNReal.ofReal B + ENNReal.ofReal G *
          ∑ k : Fin 2, ∫⁻ y, freeTorusHeatKernel L t (z + center i) y * ρ (bath k) y :=
      ae_all_iff.mpr fun i ↦ (measurePreserving_torus_add_right L (center i)).quasiMeasurePreserving.ae hBath
    filter_upwards [hJoint] with z hz
    refine (Finset.sum_le_sum fun i _ ↦ (hz i).trans (hPoint bath z i _ ?_)).trans (hEnvelope bath z)
    simpa only [add_comm z, sparseField_torusDistance_add_right] using hNear i
  · intro j probe z hProbe hNear
    obtain ⟨bath, hBath⟩ := hSmooth j
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans (hEnvelope bath z)
    refine essSup_le_of_ae_le _ ?_ Filter.isCobounded_le_of_bot
    filter_upwards [ae_restrict_mem (hProbe i),
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).ae_le hBath] with x hx₁ hx₂
    exact hx₂.trans (hPoint bath z i x (hNear i x hx₁))

end
end BoseEinstein
