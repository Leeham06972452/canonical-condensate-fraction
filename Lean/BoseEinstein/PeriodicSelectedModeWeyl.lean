import BoseEinstein.PeriodicWeylOccupationSplit
import BoseEinstein.DisplacedThermalTrial

/-!
# The finite selected-mode displacement is the actual periodic displacement
-/

namespace BoseEinstein

open Set
open scoped BigOperators ENNReal InnerProductSpace ComplexConjugate

noncomputable section

open private continuousLinearMap_eq_of_exponential from BoseEinstein.LocalWeylCore
open private eq_of_inner_weylExponential from BoseEinstein.LocalWeylGaussianAverage
open private occupationWaveSlice_smul from BoseEinstein.LocalFockRestriction

/-- Embed a finite vector of Fourier probe amplitudes into the actual
Cartesian periodic orbital Hilbert space. -/
def selectedModeOrbital (L : SideLength) (S : Finset Mode) (α : EuclideanSpace ℂ S) :
    CartesianCutOrbital (cartesianTerminalCube L.val) :=
  ∑ j : S, α j • cartesianModalOrbitalBasis L j

/-- Read the selected Fourier coefficients of a periodic orbital. -/
def selectedModeCoordinates (L : SideLength) (S : Finset Mode)
    (u : CartesianCutOrbital (cartesianTerminalCube L.val)) : EuclideanSpace ℂ S :=
  WithLp.toLp 2 (fun j ↦ cartesianOrbitalMode L u j)

theorem cartesianOrbitalMode_selectedModeOrbital_mem (L : SideLength) (S : Finset Mode)
    (α : EuclideanSpace ℂ S) (j : S) :
    cartesianOrbitalMode L (selectedModeOrbital L S α) j = α j := by
  classical
  let B := cartesianModalOrbitalBasis L
  rw [← cartesianModalOrbitalBasis_repr L, HilbertBasis.repr_apply_apply, selectedModeOrbital, inner_sum]
  change (∑ k : S, ⟪B j, α k • B k⟫_ℂ) = _
  simp_rw [inner_smul_right, orthonormal_iff_ite.mp B.orthonormal]
  rw [Fintype.sum_eq_single j]
  · simp
  · intro k hk
    have he : (j : Mode) ≠ (k : Mode) := fun h ↦ hk (Subtype.ext h.symm)
    simp [he]

theorem cartesianOrbitalMode_selectedModeOrbital_notMem (L : SideLength) (S : Finset Mode)
    (α : EuclideanSpace ℂ S) (j : {j : Mode // j ∉ S}) :
    cartesianOrbitalMode L (selectedModeOrbital L S α) j = 0 := by
  classical
  let B := cartesianModalOrbitalBasis L
  rw [← cartesianModalOrbitalBasis_repr L, HilbertBasis.repr_apply_apply, selectedModeOrbital, inner_sum]
  change (∑ k : S, ⟪B j, α k • B k⟫_ℂ) = _
  refine Finset.sum_eq_zero (fun k _ ↦ ?_)
  have he : (j : Mode) ≠ (k : Mode) := fun h ↦ j.property (h.symm ▸ k.property)
  rw [inner_smul_right, orthonormal_iff_ite.mp B.orthonormal, ite_eq_right he, mul_zero]

theorem inner_selectedModeOrbital (L : SideLength) (S : Finset Mode) (α : EuclideanSpace ℂ S)
    (u : CartesianCutOrbital (cartesianTerminalCube L.val)) :
    ⟪selectedModeOrbital L S α, u⟫_ℂ = ⟪α, selectedModeCoordinates L S u⟫_ℂ := by
  rw [selectedModeOrbital, sum_inner, PiLp.inner_apply]
  refine Finset.sum_congr rfl (fun j _ ↦ ?_)
  rw [inner_smul_left, ← HilbertBasis.repr_apply_apply, cartesianModalOrbitalBasis_repr, RCLike.inner_apply']
  rfl

@[simp] theorem selectedModeCoordinates_selectedModeOrbital (L : SideLength) (S : Finset Mode)
    (α : EuclideanSpace ℂ S) :
    selectedModeCoordinates L S (selectedModeOrbital L S α) = α := by
  ext j
  exact cartesianOrbitalMode_selectedModeOrbital_mem L S α j

private def occupationExteriorSliceEmbed {I J : Type*} (j : J) (u : OccupationAmplitudes I) :
    OccupationAmplitudes (I × J) := by
  classical
  let f (q : I × J) := if q.2 = j then u q.1 else 0
  refine ⟨f, memℓp_gen ?_⟩
  have hRow (i : I) : HasSum (fun k : J ↦ ‖f (i, k)‖ ^ 2) (‖u i‖ ^ 2) := by
    refine (hasSum_ite_eq j (‖u i‖ ^ 2)).congr_fun (fun k ↦ ?_)
    by_cases h : k = j <;> simp [f, h]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  exact (summable_prod_of_nonneg (fun q : I × J ↦ sq_nonneg ‖f q‖)).2
    ⟨fun i ↦ (hRow i).summable,
      (hilbertSum_hasSum_norm_sq u).summable.congr (fun i ↦ (hRow i).tsum_eq.symm)⟩

open Classical in
private theorem occupationExteriorSliceEmbed_apply {I J : Type*} (j : J) (u : OccupationAmplitudes I)
    (q : I × J) : occupationExteriorSliceEmbed j u q = if q.2 = j then u q.1 else 0 := rfl

private theorem inner_occupationExteriorSliceEmbed {I J : Type*} (j : J) (u : OccupationAmplitudes I)
    (v : OccupationAmplitudes (I × J)) :
    ⟪occupationExteriorSliceEmbed j u, v⟫_ℂ = ⟪u, occupationWaveSlice v j⟫_ℂ := by
  classical
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum,
    (lp.summable_inner (𝕜 := ℂ) (occupationExteriorSliceEmbed j u) v).tsum_prod]
  refine tsum_congr (fun i ↦ ?_)
  rw [tsum_eq_single j]
  · rw [occupationExteriorSliceEmbed_apply, ite_eq_left rfl, occupationWaveSlice_apply]
  · intro k hk
    rw [occupationExteriorSliceEmbed_apply, ite_eq_right hk, inner_zero_left]

/-- Unnormalized coherent exponential on the selected-mode Fock factor. -/
def selectedModeExponential (L : SideLength) (S : Finset Mode) (α : EuclideanSpace ℂ S) :
    OccupationAmplitudes (S → ℕ) :=
  occupationWaveSlice (occupationAmplitudesReindex (selectedGrandOccupationEquiv S)
    (cartesianModalExponential L (selectedModeOrbital L S α))) 0

theorem selectedModeExponential_apply (L : SideLength) (S : Finset Mode) (α : EuclideanSpace ℂ S)
    (n : S → ℕ) :
    selectedModeExponential L S α n = ∏ j : S, oneModeExponentialCoefficient (α j) (n j) := by
  rw [selectedModeExponential, occupationWaveSlice_apply, occupationAmplitudesReindex_apply,
    cartesianModalExponential_split]
  simp only [cartesianOrbitalMode_selectedModeOrbital_mem, Finsupp.prod_zero_index, mul_one]

private theorem exteriorCoefficient_selectedModeOrbital_eq_zero (L : SideLength) (S : Finset Mode)
    (α : EuclideanSpace ℂ S) {e : ExteriorModeOccupation S} (he : e ≠ 0) :
    e.prod (fun k m ↦ oneModeExponentialCoefficient
      (cartesianOrbitalMode L (selectedModeOrbital L S α) k) m) = 0 := by
  classical
  have ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr (fun hz ↦ he (Finsupp.support_eq_empty.mp hz))
  apply Finset.prod_eq_zero hj
  change oneModeExponentialCoefficient (cartesianOrbitalMode L (selectedModeOrbital L S α) j) (e j) = 0
  rw [cartesianOrbitalMode_selectedModeOrbital_notMem, oneModeExponentialCoefficient,
    zero_pow (Finsupp.mem_support_iff.mp hj), zero_div]

private theorem selectedModeExponential_embed (L : SideLength) (S : Finset Mode) (α : EuclideanSpace ℂ S) :
    occupationExteriorSliceEmbed (0 : ExteriorModeOccupation S) (selectedModeExponential L S α) =
      occupationAmplitudesReindex (selectedGrandOccupationEquiv S)
        (cartesianModalExponential L (selectedModeOrbital L S α)) := by
  classical
  apply lp.ext
  funext q
  rcases q with ⟨n, e⟩
  rw [occupationExteriorSliceEmbed_apply, occupationAmplitudesReindex_apply, cartesianModalExponential_split]
  by_cases h : e = 0
  · subst e
    simp only [ite_true, Finsupp.prod_zero_index, mul_one, selectedModeExponential_apply,
      cartesianOrbitalMode_selectedModeOrbital_mem]
  · rw [ite_eq_right h, exteriorCoefficient_selectedModeOrbital_eq_zero L S α h, mul_zero]

theorem inner_selectedModeExponential (L : SideLength) (S : Finset Mode) (α β : EuclideanSpace ℂ S) :
    ⟪selectedModeExponential L S α, selectedModeExponential L S β⟫_ℂ = Complex.exp ⟪α, β⟫_ℂ := by
  let V := occupationAmplitudesReindex (selectedGrandOccupationEquiv S)
  change ⟪selectedModeExponential L S α,
    occupationWaveSlice (V (cartesianModalExponential L (selectedModeOrbital L S β))) 0⟫_ℂ = _
  rw [← inner_occupationExteriorSliceEmbed, selectedModeExponential_embed,
    (occupationAmplitudesReindex (selectedGrandOccupationEquiv S)).inner_map_map,
    inner_cartesianModalExponential, inner_selectedModeOrbital, selectedModeCoordinates_selectedModeOrbital]

private theorem selectedModeExponential_slice (L : SideLength) (S : Finset Mode)
    (u : CartesianCutOrbital (cartesianTerminalCube L.val)) (e : ExteriorModeOccupation S) :
    occupationWaveSlice (occupationAmplitudesReindex (selectedGrandOccupationEquiv S)
      (cartesianModalExponential L u)) e =
      (e.prod (fun k m ↦ oneModeExponentialCoefficient (cartesianOrbitalMode L u k) m)) •
        selectedModeExponential L S (selectedModeCoordinates L S u) := by
  apply lp.ext
  funext n
  rw [occupationWaveSlice_apply, occupationAmplitudesReindex_apply, cartesianModalExponential_split]
  change _ = _ * selectedModeExponential L S (selectedModeCoordinates L S u) n
  rw [selectedModeExponential_apply, mul_comm]
  rfl

theorem selectedModeExponential_dense (L : SideLength) (S : Finset Mode) :
    Dense (Submodule.span ℂ (range (selectedModeExponential L S)) : Set (OccupationAmplitudes (S → ℕ))) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, ← Submodule.orthogonal_orthogonal_eq_closure]
  have hOrth : (Submodule.span ℂ (range (selectedModeExponential L S)))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    let V := occupationAmplitudesReindex (selectedGrandOccupationEquiv S)
    let w := V.symm (occupationExteriorSliceEmbed (0 : ExteriorModeOccupation S) v)
    have hInner (u : CartesianCutOrbital (cartesianTerminalCube L.val)) :
        ⟪w, cartesianModalExponential L u⟫_ℂ = 0 := by
      rw [← V.inner_map_map, show V w = occupationExteriorSliceEmbed (0 : ExteriorModeOccupation S) v from
        V.apply_symm_apply _, inner_occupationExteriorSliceEmbed]
      change ⟪v, occupationWaveSlice (occupationAmplitudesReindex (selectedGrandOccupationEquiv S)
        (cartesianModalExponential L u)) (0 : ExteriorModeOccupation S)⟫_ℂ = 0
      rw [selectedModeExponential_slice, Finsupp.prod_zero_index, one_smul]
      rw [← inner_conj_symm v, (Submodule.mem_orthogonal _ _).mp hv _
        (Submodule.subset_span (mem_range_self _)), map_zero]
    have hw : w = 0 := by
      apply eq_of_inner_weylExponential _ (cartesianModalExponential_dense L)
      intro u
      rw [← inner_conj_symm, hInner, map_zero, inner_zero_right]
    have hE := congrArg V hw
    rw [show V w = occupationExteriorSliceEmbed (0 : ExteriorModeOccupation S) v from
      V.apply_symm_apply _, map_zero] at hE
    classical
    apply lp.ext
    funext n
    have hval := congrArg
      (fun u : OccupationAmplitudes ((S → ℕ) × ExteriorModeOccupation S) ↦ u (n, 0)) hE
    simpa only [occupationExteriorSliceEmbed_apply, ite_true, lp.coeFn_zero, Pi.zero_apply] using hval
  rw [hOrth, Submodule.bot_orthogonal_eq_top]

/-- Exact Weyl displacement on the complete selected Fourier oscillator factor. -/
def selectedModeWeyl (L : SideLength) (S : Finset Mode) (α : EuclideanSpace ℂ S) :
    OccupationAmplitudes (S → ℕ) ≃ₗᵢ[ℂ] OccupationAmplitudes (S → ℕ) :=
  weylDisplacement (selectedModeExponential L S) (inner_selectedModeExponential L S)
    (selectedModeExponential_dense L S) α

private theorem cartesianOrbitalMode_add (L : SideLength)
    (u v : CartesianCutOrbital (cartesianTerminalCube L.val)) (k : Mode) :
    cartesianOrbitalMode L (u + v) k = cartesianOrbitalMode L u k + cartesianOrbitalMode L v k :=
  inner_add_right _ _ _

/-- The actual position-space Weyl displacement by a selected Fourier
probe acts precisely as oscillator displacement on the selected factor
and the identity on the exterior occupations. -/
theorem cartesianModalWeyl_selectedModeOrbital (L : SideLength) (S : Finset Mode)
    (α : EuclideanSpace ℂ S) (u : OccupationAmplitudes GrandOccupation) :
    occupationAmplitudesReindex (selectedGrandOccupationEquiv S)
      (cartesianModalWeyl L (selectedModeOrbital L S α) u) =
        occupationUnitaryLift (selectedModeWeyl L S α)
          (occupationAmplitudesReindex (selectedGrandOccupationEquiv S) u) := by
  let V := occupationAmplitudesReindex (selectedGrandOccupationEquiv S)
  let W := cartesianModalWeyl L (selectedModeOrbital L S α)
  let Z := occupationUnitaryLift (J := ExteriorModeOccupation S) (selectedModeWeyl L S α)
  let A := W.toContinuousLinearEquiv.toContinuousLinearMap
  let B := V.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (Z.toContinuousLinearEquiv.toContinuousLinearMap.comp V.toContinuousLinearEquiv.toContinuousLinearMap)
  have hAir (v : CartesianCutOrbital (cartesianTerminalCube L.val)) :
      V (W (cartesianModalExponential L v)) = Z (V (cartesianModalExponential L v)) := by
    apply lp.ext
    funext p
    rcases p with ⟨n, e⟩
    change V (W (cartesianModalExponential L v)) (n, e) =
      Z (V (cartesianModalExponential L v)) (n, e)
    rw [← occupationWaveSlice_apply _ e n, ← occupationWaveSlice_apply (Z _) e n]
    change occupationWaveSlice (V (W (cartesianModalExponential L v))) e n =
      occupationWaveSlice (occupationUnitaryLift (selectedModeWeyl L S α) (V (cartesianModalExponential L v))) e n
    rw [occupationWaveSlice_unitaryLift]
    change occupationWaveSlice (V (W (cartesianModalExponential L v))) e n =
      selectedModeWeyl L S α (occupationWaveSlice (occupationAmplitudesReindex (selectedGrandOccupationEquiv S)
        (cartesianModalExponential L v)) e) n
    rw [selectedModeExponential_slice]
    let β := selectedModeCoordinates L S v
    let a := selectedModeOrbital L S α
    have hCoord : selectedModeCoordinates L S (a + v) = α + β := by
      ext k
      change cartesianOrbitalMode L (a + v) k = α k + cartesianOrbitalMode L v k
      rw [cartesianOrbitalMode_add, cartesianOrbitalMode_selectedModeOrbital_mem]
    have hC : weylDisplacementScalar a v = weylDisplacementScalar α β := by
      rw [weylDisplacementScalar, weylDisplacementScalar,
        inner_selectedModeOrbital, inner_selectedModeOrbital, selectedModeCoordinates_selectedModeOrbital]
    have hE (k : {k : Mode // k ∉ S}) : cartesianOrbitalMode L (a + v) k = cartesianOrbitalMode L v k := by
      rw [cartesianOrbitalMode_add, cartesianOrbitalMode_selectedModeOrbital_notMem, zero_add]
    have hW : W (cartesianModalExponential L v) =
        weylDisplacementScalar a v • cartesianModalExponential L (a + v) :=
      weylDisplacement_apply_exponential _ _ _ _ _
    have hZ : selectedModeWeyl L S α (selectedModeExponential L S β) =
        weylDisplacementScalar α β • selectedModeExponential L S (α + β) :=
      weylDisplacement_apply_exponential _ _ _ _ _
    rw [hW, map_smul, occupationWaveSlice_smul, hC]
    change (weylDisplacementScalar α β • occupationWaveSlice
      (occupationAmplitudesReindex (selectedGrandOccupationEquiv S)
        (cartesianModalExponential L (a + v))) e) n = _
    rw [selectedModeExponential_slice, hCoord, map_smul, hZ]
    simp only [hE, smul_comm (weylDisplacementScalar α β)]
  have hAB : A = B := by
    apply continuousLinearMap_eq_of_exponential (cartesianModalExponential L) (cartesianModalExponential_dense L)
    intro v
    change W (cartesianModalExponential L v) = V.symm (Z (V (cartesianModalExponential L v)))
    apply V.injective
    rw [V.apply_symm_apply]
    exact hAir v
  have hU := congrArg (fun F : OccupationAmplitudes GrandOccupation →L[ℂ]
    OccupationAmplitudes GrandOccupation ↦ V (F u)) hAB
  change V (W u) = V (V.symm (Z (V u))) at hU
  rwa [V.apply_symm_apply] at hU

end
end BoseEinstein
