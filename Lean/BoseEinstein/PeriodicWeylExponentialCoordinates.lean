import BoseEinstein.CartesianFockExponential
import BoseEinstein.ScatteringTrialOccupationMultiplicity

/-!
# The exact occupation coordinates of the physical periodic exponential
-/

namespace BoseEinstein

open MeasureTheory Filter
open scoped BigOperators ComplexConjugate InnerProductSpace

noncomputable section

open private cartesianCutVolume from BoseEinstein.CanonicalTerminalCoherentProjection
open private cartesianPlaneWave cartesianTensorPower cartesianTensorPower_ae
  cartesianTorusSectorEquiv_tensorMode cartesianFockExponential_sector_ae
  from BoseEinstein.CartesianFockExponential
open private modalCartesianSector from BoseEinstein.CanonicalTerminalModalFock

/-- The Fourier amplitude of a Cartesian orbital on the normalized
periodic plane wave of the terminal chart. -/
def cartesianOrbitalMode (L : SideLength)
    (u : CartesianCutOrbital (cartesianTerminalCube L.val)) (k : Mode) : ℂ :=
  ⟪cartesianPlaneWave L k, u⟫_ℂ

private theorem inner_configurationFourierBasis_modalExponential (L : SideLength)
    (u : CartesianCutOrbital (cartesianTerminalCube L.val)) (n : ℕ)
    (k : ModeAssignment n) :
    ⟪configurationFourierBasis ⟨n, L⟩ k,
      (modalCartesianSector L n (cartesianFockExponential (cartesianTerminalCube L.val) u)).val⟫_ℂ =
      (∏ i, cartesianOrbitalMode L u (k i)) / (Real.sqrt (n.factorial : ℝ) : ℂ) := by
  let Q := cartesianTerminalCube L.val
  let U := cartesianTorusSectorEquiv L n
  let a (i : Fin n) := cartesianPlaneWave L (k i)
  let e := cartesianFockExponential Q u
  rw [← cartesianTorusSectorEquiv_tensorMode L n k]
  change ⟪U (cartesianTensorPower Q a), U (e.val n)⟫_ℂ = _
  rw [U.inner_map_map, L2.inner_def]
  have hInt : (fun X ↦ ⟪cartesianTensorPower Q a X, e.val n X⟫_ℂ)
      =ᵐ[Measure.pi (fun _ : Fin n ↦ cartesianCutVolume Q)] fun X ↦
        (∏ i, ⟪a i (X i), u (X i)⟫_ℂ) / (Real.sqrt (n.factorial : ℝ) : ℂ) := by
    filter_upwards [cartesianTensorPower_ae Q a, cartesianFockExponential_sector_ae Q u n]
      with X hA hE
    rw [hA, hE, RCLike.inner_apply, div_mul_eq_mul_div, map_prod, ← Finset.prod_mul_distrib]
    rfl
  rw [integral_congr_ae hInt, integral_div]
  congr 1
  change (∫ X : Fin n → Fin 3 → ℝ, ∏ i, ⟪a i (X i), u (X i)⟫_ℂ
    ∂Measure.pi (fun _ : Fin n ↦ cartesianCutVolume Q)) = _
  rw [integral_fintype_prod_eq_prod (f := fun i x ↦ ⟪a i x, u x⟫_ℂ)
    (μ := fun _ : Fin n ↦ cartesianCutVolume Q)]
  exact Finset.prod_congr rfl (fun i _ ↦ (L2.inner_def _ _).symm)

private theorem assignment_modeProd {n : ℕ} {a : Occupation n} (k : AssignmentFiber a)
    (z : Mode → ℂ) : (∏ i, z (k.val i)) = ∏ j ∈ a.counts.support, z j ^ a.counts j := by
  classical
  have hMap (i : Fin n) (_ : i ∈ Finset.univ) : k.val i ∈ a.counts.support :=
    mem_support_of_assignmentFiber k i
  rw [← Finset.prod_fiberwise_of_maps_to' hMap z]
  apply Finset.prod_congr rfl
  intro j _
  rw [Finset.prod_const]
  congr 1
  rw [congrArg (fun x : Occupation n ↦ x.counts j) k.property.symm, assignmentOccupation_count]
  exact (Fintype.card_subtype (fun i : Fin n ↦ k.val i = j)).symm

private theorem assignment_modeFactorials {n : ℕ} (a : Occupation n) :
    Real.sqrt (Fintype.card (AssignmentFiber a) : ℝ) *
      (∏ k ∈ a.counts.support, Real.sqrt ((a.counts k).factorial : ℝ)) =
      Real.sqrt (n.factorial : ℝ) := by
  apply (sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _)
    (Finset.prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)).1
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), ← Finset.prod_pow]
  simp_rw [Real.sq_sqrt (Nat.cast_nonneg _)]
  exact_mod_cast assignmentFiber_card_mul_occupation_factorials a

/-- The actual Cartesian position exponential in periodic occupation
coordinates is the product of the oscillator exponential coefficients,
with precisely the factorial normalization. -/
theorem cartesianModalExponential_apply (L : SideLength)
    (u : CartesianCutOrbital (cartesianTerminalCube L.val)) (a : GrandOccupation) :
    cartesianModalExponential L u a =
      ∏ k ∈ a.2.counts.support, oneModeExponentialCoefficient (cartesianOrbitalMode L u k) (a.2.counts k) := by
  classical
  rcases a with ⟨n, a⟩
  let b : Box := ⟨n, L⟩
  let z := cartesianOrbitalMode L u
  let c := (Fintype.card (AssignmentFiber a) : ℝ)
  let d := ∏ k ∈ a.counts.support, Real.sqrt ((a.counts k).factorial : ℝ)
  let P := ∏ k ∈ a.counts.support, z k ^ a.counts k
  have hc : 0 < c := Nat.cast_pos.mpr (Fintype.card_pos (α := AssignmentFiber a))
  have hd : 0 < d := Finset.prod_pos (fun _ _ ↦ Real.sqrt_pos.mpr (by positivity))
  have hEq : (Real.sqrt (n.factorial : ℝ) : ℂ) = (Real.sqrt c : ℂ) * (d : ℂ) := by
    simpa only [c, d, Complex.ofReal_mul] using congrArg Complex.ofReal (assignment_modeFactorials a).symm
  have hSq : (Real.sqrt c : ℂ) * (Real.sqrt c : ℂ) = (c : ℂ) := by
    rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt hc.le]
  unfold cartesianModalExponential
  rw [cartesianModalFockEquiv_apply, HilbertBasis.repr_apply_apply, occupationBasis_apply]
  change ⟪occupationWave b a, (modalCartesianSector L n
    (cartesianFockExponential (cartesianTerminalCube L.val) u)).val⟫_ℂ = _
  rw [occupationWave, inner_smul_left, sum_inner]
  dsimp only [b]
  have hAssign (k : AssignmentFiber a) : ⟪configurationFourierBasis ⟨n, L⟩ k.val,
      (modalCartesianSector L n (cartesianFockExponential (cartesianTerminalCube L.val) u)).val⟫_ℂ =
      P / (Real.sqrt (n.factorial : ℝ) : ℂ) := by
    rw [inner_configurationFourierBasis_modalExponential, assignment_modeProd k z]
  simp_rw [hAssign]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp only [occupationNormalization, Complex.ofReal_inv, map_inv₀, Complex.conj_ofReal,
    oneModeExponentialCoefficient, Finset.prod_div_distrib, ← Complex.ofReal_prod]
  change (Real.sqrt c : ℂ)⁻¹ * ((c : ℂ) * (P / (Real.sqrt (n.factorial : ℝ) : ℂ))) = P / (d : ℂ)
  rw [hEq, ← hSq]
  field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hc).ne', Complex.ofReal_ne_zero.mpr hd.ne']

private theorem inner_cartesianTensorPower (Q : Set (Fin 3 → ℝ)) {n : ℕ}
    (u v : Fin n → CartesianCutOrbital Q) :
    ⟪cartesianTensorPower Q u, cartesianTensorPower Q v⟫_ℂ = ∏ i, ⟪u i, v i⟫_ℂ := by
  rw [L2.inner_def]
  have h : (fun X ↦ ⟪cartesianTensorPower Q u X, cartesianTensorPower Q v X⟫_ℂ)
      =ᵐ[Measure.pi (fun _ : Fin n ↦ cartesianCutVolume Q)] fun X ↦ ∏ i, ⟪u i (X i), v i (X i)⟫_ℂ := by
    filter_upwards [cartesianTensorPower_ae Q u, cartesianTensorPower_ae Q v] with X hU hV
    rw [hU, hV, RCLike.inner_apply, map_prod, ← Finset.prod_mul_distrib]
    rfl
  rw [integral_congr_ae h,
    integral_fintype_prod_eq_prod (f := fun i x ↦ ⟪u i x, v i x⟫_ℂ)
      (μ := fun _ : Fin n ↦ cartesianCutVolume Q)]
  exact Finset.prod_congr rfl (fun i _ ↦ (L2.inner_def _ _).symm)

private theorem orthonormal_cartesianPlaneWave (L : SideLength) :
    Orthonormal ℂ (cartesianPlaneWave L) := by
  classical
  rw [orthonormal_iff_ite]
  intro k l
  let q (m : Mode) : ModeAssignment 1 := fun _ ↦ m
  have h := (cartesianTorusSectorEquiv L 1).inner_map_map
    (cartesianTensorPower (cartesianTerminalCube L.val) (fun i ↦ cartesianPlaneWave L (q k i)))
    (cartesianTensorPower (cartesianTerminalCube L.val) (fun i ↦ cartesianPlaneWave L (q l i)))
  rw [cartesianTorusSectorEquiv_tensorMode L 1 (q k), cartesianTorusSectorEquiv_tensorMode L 1 (q l),
    inner_cartesianTensorPower, orthonormal_iff_ite.mp (configurationFourierBasis ⟨1, L⟩).orthonormal] at h
  have hEq : q k = q l ↔ k = l := ⟨fun he ↦ congrFun he 0, fun he ↦ congrArg q he⟩
  simpa only [hEq, Fin.prod_univ_one] using h.symm

private theorem cartesianPlaneWave_orthogonal_eq_bot (L : SideLength) :
    (Submodule.span ℂ (Set.range (cartesianPlaneWave L)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro u hu
  have hU (k : Mode) : cartesianOrbitalMode L u k = 0 :=
    (Submodule.mem_orthogonal _ _).mp hu (cartesianPlaneWave L k) (Submodule.subset_span (Set.mem_range_self k))
  have hVec : cartesianModalExponential L u = cartesianModalExponential L 0 := by
    apply lp.ext
    funext a
    rw [cartesianModalExponential_apply, cartesianModalExponential_apply]
    refine Finset.prod_congr rfl (fun k _ ↦ ?_)
    rw [hU, cartesianOrbitalMode, inner_zero_right]
  have hNorm := inner_cartesianModalExponential L u u
  rw [hVec, inner_cartesianModalExponential, inner_zero_right, Complex.exp_zero] at hNorm
  have hExp := congrArg norm hNorm.symm
  rw [Complex.norm_exp, norm_one] at hExp
  change Real.exp (RCLike.re ⟪u, u⟫_ℂ) = 1 at hExp
  rw [← norm_sq_eq_re_inner (𝕜 := ℂ)] at hExp
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (Real.exp_injective (hExp.trans Real.exp_zero.symm)))

/-- The normalized periodic waves in the actual Cartesian orbital chart. -/
def cartesianModalOrbitalBasis (L : SideLength) :
    HilbertBasis Mode ℂ (CartesianCutOrbital (cartesianTerminalCube L.val)) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_cartesianPlaneWave L) (cartesianPlaneWave_orthogonal_eq_bot L)

theorem cartesianModalOrbitalBasis_apply (L : SideLength) (k : Mode) :
    cartesianModalOrbitalBasis L k = cartesianPlaneWave L k := by
  rw [cartesianModalOrbitalBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]

theorem cartesianModalOrbitalBasis_repr (L : SideLength)
    (u : CartesianCutOrbital (cartesianTerminalCube L.val)) (k : Mode) :
    (cartesianModalOrbitalBasis L).repr u k = cartesianOrbitalMode L u k := by
  rw [HilbertBasis.repr_apply_apply, cartesianModalOrbitalBasis_apply, cartesianOrbitalMode]

end
end BoseEinstein
