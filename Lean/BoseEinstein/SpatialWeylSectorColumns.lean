import BoseEinstein.PeriodicCartesianWeylSplit
import BoseEinstein.CartesianExponentialSectorReadout

/-! # Graded coefficient formula for the spatial Fock split -/

namespace BoseEinstein

open Function Set MeasureTheory
open scoped ENNReal InnerProductSpace
open private cartesianCutVolume from BoseEinstein.CanonicalTerminalCoherentProjection

noncomputable section

section Basis

variable {K H : ℕ → Type*} [∀ n, NormedAddCommGroup (H n)] [∀ n, InnerProductSpace ℂ (H n)]
  [∀ n, CompleteSpace (H n)] (B : ∀ n, HilbertBasis (K n) ℂ (H n))

private def gradedBasisVector (a : Σ n, K n) : lp H 2 := lp.single 2 a.1 (B a.1 a.2)

omit [∀ n, CompleteSpace (H n)] in
private theorem inner_gradedBasisVector (a : Σ n, K n) (v : lp H 2) :
    ⟪gradedBasisVector B a, v⟫_ℂ = ⟪B a.1 a.2, v a.1⟫_ℂ :=
  lp.inner_single_left _ _ _

omit [∀ n, CompleteSpace (H n)] in
private theorem orthonormal_gradedBasisVector : Orthonormal ℂ (gradedBasisVector B) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨n, i⟩ ⟨m, j⟩
  rw [inner_gradedBasisVector]
  by_cases hnm : n = m
  · subst m
    change ⟪B n i, (lp.single 2 n (B n j) : lp H 2) n⟫_ℂ = _
    rw [lp.single_apply_self, orthonormal_iff_ite.mp (B n).orthonormal]
    simp
  · change ⟪B n i, (lp.single 2 m (B m j) : lp H 2) n⟫_ℂ = _
    rw [lp.single_apply_ne _ _ _ hnm, inner_zero_right,
      ite_eq_right (fun h ↦ hnm (congrArg Sigma.fst h))]

omit [∀ n, CompleteSpace (H n)] in
private theorem gradedBasisVector_orthogonal_eq_bot :
    (Submodule.span ℂ (range (gradedBasisVector B)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro v hv
  apply lp.ext
  funext n
  change v n = 0
  apply (B n).repr.injective
  apply lp.ext
  funext j
  have h := (Submodule.mem_orthogonal _ _).mp hv (gradedBasisVector B ⟨n, j⟩)
    (Submodule.subset_span (mem_range_self (⟨n, j⟩ : Σ n, K n)))
  rw [inner_gradedBasisVector] at h
  simpa only [HilbertBasis.repr_apply_apply, inner_zero_right] using h

/-- The Hilbert basis obtained by assembling sectorwise bases in the Hilbert sum. -/
def hilbertSumGradedBasis : HilbertBasis (Σ n, K n) ℂ (lp H 2) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_gradedBasisVector B)
    (gradedBasisVector_orthogonal_eq_bot B)

@[simp] theorem hilbertSumGradedBasis_repr (v : lp H 2) (a : Σ n, K n) :
    (hilbertSumGradedBasis B).repr v a = (B a.1).repr (v a.1) a.2 := by
  simp only [HilbertBasis.repr_apply_apply, hilbertSumGradedBasis,
    HilbertBasis.coe_mkOfOrthogonalEqBot, inner_gradedBasisVector]

end Basis

theorem cartesianHalfOpenExponential_sector_smul (A : SideLength) (z : ℂ)
    (u : CartesianCutOrbital (cartesianTerminalCube A.val)) (n : ℕ) :
    (cartesianHalfOpenExponential A (z • u)).val n = z ^ n • (cartesianHalfOpenExponential A u).val n := by
  let μ := Measure.pi fun _ : Fin n ↦ cartesianCutVolume (localHalfOpenCube 0 A.val)
  let ν := Measure.pi fun _ : Fin n ↦ cartesianCutVolume (cartesianTerminalCube A.val)
  let v := cartesianFockExponential (cartesianTerminalCube A.val) u
  let w := cartesianFockExponential (cartesianTerminalCube A.val) (z • u)
  let T := (cartesianHalfOpenSymmetricEquiv A.val).symm
  have hM : μ = ν := congrArg (fun m ↦ Measure.pi fun _ : Fin n ↦ m)
    (cartesianCutVolume_halfOpen_eq_terminal A.val)
  have hS : ∀ᵐ x ∂μ, w.val n x = z ^ n • (v.val n x) := by
    rw [hM]
    have hP := Lp.coeFn_smul (z ^ n) (v.val n)
    change ∀ᵐ x ∂ν, _ at hP
    simpa only [← cartesianFockExponential_sector_smul (cartesianTerminalCube A.val),
      Pi.smul_apply, v, w] using hP
  apply Lp.ext
  filter_upwards [cartesianHalfOpenSymmetricEquiv_symm_apply_sector_ae A.val w n,
    cartesianHalfOpenSymmetricEquiv_symm_apply_sector_ae A.val v n,
    hS, Lp.coeFn_smul (z ^ n) ((T v).val n)] with x hx hy hSx hZ
  change (T w).val n x = _
  change (T w).val n x = w.val n x at hx
  change (T v).val n x = v.val n x at hy
  change (z ^ n • (T v).val n) x = (z ^ n • ⇑((T v).val n)) x at hZ
  rw [hx, hSx, hZ, Pi.smul_apply, hy]

/-- Vector-valued form of coefficient extraction for homogeneous split components. -/
theorem cartesianExponentialSector_readout_vector {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] {Q : Set (Fin 3 → ℝ)}
    (v : CartesianCutOrbital Q) (U : cartesianSymmetricFock Q →L[ℂ] F)
    (m : ℕ) (b : F)
    (h : ∀ z : ℂ, U (cartesianFockExponential Q (z • v)) = z ^ m • b) (n : ℕ) :
    U (cartesianSymmetricNumberProjection Q n (cartesianFockExponential Q v)) =
      if n = m then b else 0 := by
  apply ext_inner_left ℂ
  intro y
  have h' := cartesianExponentialSector_readout_of_monomial Q v ((innerSL ℂ y).comp U) m
    ⟪y, b⟫_ℂ (fun z ↦ by rw [ContinuousLinearMap.comp_apply, h, innerSL_apply_apply, inner_smul_right]) n
  rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply] at h'
  by_cases hn : n = m
  · simpa only [hn, ite_true] using h'
  · simpa only [hn, ite_false, inner_zero_right] using h'

variable {J : ℕ → Type*} (L A : SideLength) (hAL : A.val ≤ L.val)

private abbrev insideQ := cartesianTerminalCube A.val
private abbrev outsideQ := cartesianTerminalCube L.val \ cartesianTerminalCube A.val

private def gradedSpatialColumns (B : ∀ p, HilbertBasis (J p) ℂ (CartesianCutSector (outsideQ L A) p)) :
    cartesianSymmetricFock (cartesianTerminalCube L.val) →ₗᵢ[ℂ]
      lp (fun _ : Σ p, J p ↦ cartesianSymmetricFock (localHalfOpenCube 0 A.val)) 2 :=
  spatialWeylSplitColumns
    (cartesianOrbitalRestrict (cartesianTerminalCube_subset_of_le hAL))
    (cartesianOrbitalRestrict (show outsideQ L A ⊆ _ from sdiff_subset))
    (inner_cartesianOrbitalRestrict_add (measurableSet_cartesianTerminalCube A.val)
      (cartesianTerminalCube_subset_of_le hAL))
    (cartesianFockExponential _) (cartesianHalfOpenExponential A) (fun u ↦ (cartesianFockExponential _ u).val)
    (inner_cartesianFockExponential _) (inner_cartesianHalfOpenExponential A)
    (inner_cartesianFockExponential _) (cartesianFockExponential_dense L) (hilbertSumGradedBasis B)

/-- In a fixed global sector, a split column of exterior number `p` can
only have interior number `k` when `k + p` is the global number. -/
theorem gradedSpatialColumns_exponential_sector
    (B : ∀ p, HilbertBasis (J p) ℂ (CartesianCutSector (outsideQ L A) p))
    (u : CartesianCutOrbital (cartesianTerminalCube L.val)) (n k p : ℕ) (j : J p) :
    let I := cartesianOrbitalRestrict (cartesianTerminalCube_subset_of_le hAL)
    let O := cartesianOrbitalRestrict (show outsideQ L A ⊆ _ from sdiff_subset)
    let U := gradedSpatialColumns L A hAL B
    let v := cartesianSymmetricNumberProjection (cartesianTerminalCube L.val) n
      (cartesianFockExponential (cartesianTerminalCube L.val) u)
    (U v ⟨p, j⟩).val k = if n = k + p then
      (B p).repr ((cartesianFockExponential (outsideQ L A) (O u)).val p) j •
        (cartesianHalfOpenExponential A (I u)).val k else 0 := by
  intro I O U v
  let P := (lp.evalCLM ℂ (CartesianCutSector (localHalfOpenCube 0 A.val)) 2 k).comp
    ((cartesianSymmetricFock (localHalfOpenCube 0 A.val)).subtypeL.comp
      ((lp.evalCLM ℂ (fun _ : Σ p, J p ↦ cartesianSymmetricFock (localHalfOpenCube 0 A.val)) 2 ⟨p,j⟩).comp
        U.toContinuousLinearMap))
  let c := (B p).repr ((cartesianFockExponential (outsideQ L A) (O u)).val p) j
  let y := (cartesianHalfOpenExponential A (I u)).val k
  change P v = if n = k + p then c • y else 0
  refine cartesianExponentialSector_readout_vector u P (k + p) (c • y) (fun z ↦ ?_) n
  change (U (cartesianFockExponential (cartesianTerminalCube L.val) (z • u)) ⟨p,j⟩).val k =
    z ^ (k + p) • c • y
  have hE : U (cartesianFockExponential (cartesianTerminalCube L.val) (z • u)) =
      spatialProductColumns (hilbertSumGradedBasis B) (cartesianHalfOpenExponential A (I (z • u)))
        (cartesianFockExponential (outsideQ L A) (O (z • u))).val :=
    spatialWeylSplitColumns_apply_exponential _ _ _ _ _ _ _ _ _ _ _ _
  refine (congrArg (fun w : lp (fun _ : Σ p, J p ↦ cartesianSymmetricFock
      (localHalfOpenCube 0 A.val)) 2 ↦ (w ⟨p,j⟩).val k) hE).trans ?_
  have hCol := spatialProductColumns_apply (hilbertSumGradedBasis B)
    (cartesianHalfOpenExponential A (I (z • u)))
    (cartesianFockExponential (outsideQ L A) (O (z • u))).val ⟨p,j⟩
  refine (congrArg (fun w : cartesianSymmetricFock (localHalfOpenCube 0 A.val) ↦ w.val k) hCol).trans ?_
  have hScalar : (hilbertSumGradedBasis B).repr
      (cartesianFockExponential (outsideQ L A) (O (z • u))).val ⟨p,j⟩ = z ^ p * c := by
    rw [hilbertSumGradedBasis_repr]
    change (B p).repr ((cartesianFockExponential (outsideQ L A) (O (z • u))).val p) j = _
    rw [O.map_smul, cartesianFockExponential_sector_smul, map_smul, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul]
  have hY : (cartesianHalfOpenExponential A (I (z • u))).val k = z ^ k • y := by
    rw [I.map_smul, cartesianHalfOpenExponential_sector_smul]
  change (hilbertSumGradedBasis B).repr
      (cartesianFockExponential (outsideQ L A) (O (z • u))).val ⟨p,j⟩ •
    (cartesianHalfOpenExponential A (I (z • u))).val k = _
  rw [hScalar, hY, smul_smul, smul_smul, pow_add]
  congr 1
  ring

end
end BoseEinstein
