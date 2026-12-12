import BoseEinstein.LocalStateCompactness

/-!
# Local Fock restriction in occupation coordinates

An occupation-space wave on a product of two sets of occupation labels has
one local wave for each exterior label. Summing the vector expectations of
these waves implements the occupation-coordinate partial trace.
-/

namespace BoseEinstein

open scoped ENNReal InnerProductSpace

noncomputable section

variable {I J : Type*}

/-- Square-summable amplitudes in a fixed occupation basis. -/
abbrev OccupationAmplitudes (I : Type*) := lp (fun _ : I ↦ ℂ) 2

private theorem hasSum_occupationAmplitudes_norm {S : Type*} (u : OccupationAmplitudes S) :
    HasSum (fun i ↦ ‖u i‖ ^ 2) (‖u‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) u

/-- The local wave at a fixed exterior occupation label. -/
def occupationWaveSlice (u : OccupationAmplitudes (I × J)) (j : J) :
    OccupationAmplitudes I :=
  ⟨fun i ↦ u (i, j), by
    apply memℓp_gen
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    exact (hasSum_occupationAmplitudes_norm u).summable.comp_injective
      (fun _ _ h ↦ congrArg Prod.fst h)⟩

@[simp] theorem occupationWaveSlice_apply (u : OccupationAmplitudes (I × J)) (j : J) (i : I) :
    occupationWaveSlice u j i = u (i, j) := rfl

/-- Exterior probabilities for the occupation-coordinate partial trace. -/
def occupationWaveSliceWeight (u : OccupationAmplitudes (I × J)) (j : J) : ℝ :=
  ‖occupationWaveSlice u j‖ ^ 2

theorem occupationWaveSliceWeight_nonneg (u : OccupationAmplitudes (I × J)) (j : J) :
    0 ≤ occupationWaveSliceWeight u j :=
  sq_nonneg _

theorem hasSum_occupationWaveSliceWeight (u : OccupationAmplitudes (I × J)) :
    HasSum (occupationWaveSliceWeight u) (‖u‖ ^ 2) := by
  have h : HasSum (fun x : J × I ↦ ‖u x.swap‖ ^ 2) (‖u‖ ^ 2) :=
    (Equiv.prodComm J I).hasSum_iff.2 (hasSum_occupationAmplitudes_norm u)
  exact h.prod_fiberwise (fun j ↦ hasSum_occupationAmplitudes_norm (occupationWaveSlice u j))

private def normalizeOccupationVector {S : Type*} (x : OccupationAmplitudes S) : OccupationAmplitudes S :=
  ((‖x‖ : ℂ)⁻¹) • x

private theorem norm_normalizeOccupationVector_le_one {S : Type*} (x : OccupationAmplitudes S) :
    ‖normalizeOccupationVector x‖ ≤ 1 := by
  rw [normalizeOccupationVector, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _)]
  by_cases hx : ‖x‖ = 0
  · simp [hx]
  · rw [inv_mul_cancel₀ hx]

private theorem weighted_inner_normalizeOccupationVector {S : Type*}
    (x : OccupationAmplitudes S) (A : OccupationAmplitudes S →L[ℂ] OccupationAmplitudes S) :
    ((‖x‖ ^ 2 : ℝ) : ℂ) * ⟪normalizeOccupationVector x, A (normalizeOccupationVector x)⟫_ℂ =
      ⟪x, A x⟫_ℂ := by
  by_cases hx : x = 0
  · simp [hx, normalizeOccupationVector]
  have hn : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hx)
  rw [normalizeOccupationVector, map_smul, inner_smul_left, inner_smul_right,
    map_inv₀, Complex.conj_ofReal, Complex.ofReal_pow]
  field_simp

/-- The local expectation of a pure joint wave after summing exterior
occupation labels. The state is normalized when the joint wave is unit. -/
def occupationReducedExpectation (u : OccupationAmplitudes (I × J)) :
    LocalExpectation (OccupationAmplitudes I) :=
  mixedLocalExpectation (occupationWaveSliceWeight u) (normalizeOccupationVector ∘ occupationWaveSlice u)

theorem occupationReducedExpectation_apply (u : OccupationAmplitudes (I × J))
    (A : OccupationAmplitudes I →L[ℂ] OccupationAmplitudes I) :
    occupationReducedExpectation u A =
      ∑' j, ⟪occupationWaveSlice u j, A (occupationWaveSlice u j)⟫_ℂ := by
  change mixedLocalExpectation (occupationWaveSliceWeight u)
    (fun j ↦ normalizeOccupationVector (occupationWaveSlice u j)) A = _
  rw [mixedLocalExpectation_apply _ _ (occupationWaveSliceWeight_nonneg u)
      (hasSum_occupationWaveSliceWeight u).summable
      (fun j ↦ norm_normalizeOccupationVector_le_one (occupationWaveSlice u j))]
  exact tsum_congr (fun j ↦ weighted_inner_normalizeOccupationVector (occupationWaveSlice u j) A)

/-- Tracing over the exterior preserves the total mass of a joint wave. -/
theorem occupationReducedExpectation_id (u : OccupationAmplitudes (I × J)) :
    occupationReducedExpectation u (ContinuousLinearMap.id ℂ (OccupationAmplitudes I)) =
      ((‖u‖ ^ 2 : ℝ) : ℂ) := by
  rw [occupationReducedExpectation_apply]
  refine (tsum_congr fun j ↦ ?_).trans
    ((hasSum_occupationWaveSliceWeight u).mapL Complex.ofRealCLM).tsum_eq
  change ⟪occupationWaveSlice u j, occupationWaveSlice u j⟫_ℂ =
    ((‖occupationWaveSlice u j‖ ^ 2 : ℝ) : ℂ)
  rw [Complex.ofReal_pow]
  exact inner_self_eq_norm_sq_to_K _


private theorem occupationLiftedWave_sq_le
    (A : OccupationAmplitudes I →L[ℂ] OccupationAmplitudes I)
    (u : OccupationAmplitudes (I × J)) (j : J) :
    ‖A (occupationWaveSlice u j)‖ ^ 2 ≤ ‖A‖ ^ 2 * occupationWaveSliceWeight u j := by
  rw [occupationWaveSliceWeight, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm _) 2

private def occupationLiftedWave
    (A : OccupationAmplitudes I →L[ℂ] OccupationAmplitudes I)
    (u : OccupationAmplitudes (I × J)) : OccupationAmplitudes (I × J) :=
  ⟨fun q ↦ A (occupationWaveSlice u q.2) q.1, by
    apply memℓp_gen
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    apply (Equiv.prodComm J I).summable_iff.1
    refine (summable_prod_of_nonneg (fun q : J × I ↦ sq_nonneg
      ‖A (occupationWaveSlice u q.1) q.2‖)).2 ⟨fun j ↦
      (hasSum_occupationAmplitudes_norm (A (occupationWaveSlice u j))).summable, ?_⟩
    simp_rw [(hasSum_occupationAmplitudes_norm (A (occupationWaveSlice u _))).tsum_eq]
    exact ((hasSum_occupationWaveSliceWeight u).summable.mul_left (‖A‖ ^ 2)).of_nonneg_of_le
      (fun _ ↦ sq_nonneg _) (occupationLiftedWave_sq_le A u)⟩

private theorem occupationWaveSlice_liftedWave
    (A : OccupationAmplitudes I →L[ℂ] OccupationAmplitudes I)
    (u : OccupationAmplitudes (I × J)) (j : J) :
    occupationWaveSlice (occupationLiftedWave A u) j = A (occupationWaveSlice u j) := by
  apply Subtype.ext
  funext i
  rfl

private theorem norm_occupationLiftedWave_le
    (A : OccupationAmplitudes I →L[ℂ] OccupationAmplitudes I)
    (u : OccupationAmplitudes (I × J)) : ‖occupationLiftedWave A u‖ ≤ ‖A‖ * ‖u‖ := by
  have hl := hasSum_occupationWaveSliceWeight (occupationLiftedWave A u)
  change HasSum (fun j ↦ ‖occupationWaveSlice (occupationLiftedWave A u) j‖ ^ 2)
    (‖occupationLiftedWave A u‖ ^ 2) at hl
  simp only [occupationWaveSlice_liftedWave] at hl
  have hr := (hasSum_occupationWaveSliceWeight u).mul_left (‖A‖ ^ 2)
  have h := hl.summable.tsum_le_tsum (occupationLiftedWave_sq_le A u) hr.summable
  rw [hl.tsum_eq, hr.tsum_eq, ← mul_pow] at h
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).1 h

private theorem occupationWaveSlice_add (u v : OccupationAmplitudes (I × J)) (j : J) :
    occupationWaveSlice (u + v) j = occupationWaveSlice u j + occupationWaveSlice v j := by
  apply Subtype.ext
  funext i
  rfl

private theorem occupationWaveSlice_smul (c : ℂ) (u : OccupationAmplitudes (I × J)) (j : J) :
    occupationWaveSlice (c • u) j = c • occupationWaveSlice u j := by
  apply Subtype.ext
  funext i
  rfl

/-- Acts on the local occupation factor and leaves each exterior occupation
label fixed. This is the realization of `A ⊗ I` on joint coordinates. -/
def occupationObservableLift (A : OccupationAmplitudes I →L[ℂ] OccupationAmplitudes I) :
    OccupationAmplitudes (I × J) →L[ℂ] OccupationAmplitudes (I × J) :=
  ({ toFun := occupationLiftedWave A
     map_add' := by
       intro u v
       apply Subtype.ext
       funext q
       change A (occupationWaveSlice (u + v) q.2) q.1 =
         A (occupationWaveSlice u q.2) q.1 + A (occupationWaveSlice v q.2) q.1
       rw [occupationWaveSlice_add, map_add]
       rfl
     map_smul' := by
       intro c u
       apply Subtype.ext
       funext q
       change A (occupationWaveSlice (c • u) q.2) q.1 = c • A (occupationWaveSlice u q.2) q.1
       rw [occupationWaveSlice_smul, map_smul]
       rfl } : OccupationAmplitudes (I × J) →ₗ[ℂ] OccupationAmplitudes (I × J)).mkContinuous
         ‖A‖ (norm_occupationLiftedWave_le A)

@[simp] theorem occupationObservableLift_apply
    (A : OccupationAmplitudes I →L[ℂ] OccupationAmplitudes I)
    (u : OccupationAmplitudes (I × J)) (q : I × J) :
    occupationObservableLift A u q = A (occupationWaveSlice u q.2) q.1 := rfl

/-- The partial trace evaluates every local observable by applying that
observable on the local factor of the original joint state. -/
theorem occupationReducedExpectation_eq_joint (u : OccupationAmplitudes (I × J))
    (A : OccupationAmplitudes I →L[ℂ] OccupationAmplitudes I) :
    occupationReducedExpectation u A = vectorExpectation u (occupationObservableLift A) := by
  rw [occupationReducedExpectation_apply, vectorExpectation_apply, lp.inner_eq_tsum]
  simp_rw [lp.inner_eq_tsum, occupationWaveSlice_apply, occupationObservableLift_apply]
  have h := lp.summable_inner (𝕜 := ℂ) u (occupationObservableLift A u)
  have hs := h.prod_symm.tsum_prod
  have hsum := (Equiv.prodComm J I).tsum_eq
    (fun q : I × J ↦ ⟪u q, occupationObservableLift A u q⟫_ℂ)
  simp only [Equiv.prodComm_apply, Prod.swap_prod_mk, occupationObservableLift_apply] at hs hsum
  exact hs.symm.trans hsum


theorem norm_occupationObservableLift_le
    (A : OccupationAmplitudes I →L[ℂ] OccupationAmplitudes I) :
    ‖occupationObservableLift (J := J) A‖ ≤ ‖A‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (norm_occupationLiftedWave_le A)

/-- Lift a bounded local observable to the joint occupation coordinates. -/
def occupationObservableLiftCLM :
    (OccupationAmplitudes I →L[ℂ] OccupationAmplitudes I) →L[ℂ]
      (OccupationAmplitudes (I × J) →L[ℂ] OccupationAmplitudes (I × J)) :=
  ({ toFun := occupationObservableLift
     map_add' := by
       intro A B
       apply ContinuousLinearMap.ext
       intro u
       apply Subtype.ext
       funext q
       rfl
     map_smul' := by
       intro c A
       apply ContinuousLinearMap.ext
       intro u
       apply Subtype.ext
       funext q
       rfl } : (OccupationAmplitudes I →L[ℂ] OccupationAmplitudes I) →ₗ[ℂ]
         (OccupationAmplitudes (I × J) →L[ℂ] OccupationAmplitudes (I × J))).mkContinuous 1
    (fun A ↦ by
      change ‖occupationObservableLift (J := J) A‖ ≤ 1 * ‖A‖
      rw [one_mul]
      exact norm_occupationObservableLift_le A)

/-- The partial trace of any bounded expectation in joint occupation
coordinates, obtained by pulling back along the lift of local observables. -/
def restrictOccupationExpectation :
    LocalExpectation (OccupationAmplitudes (I × J)) →L[ℂ]
      LocalExpectation (OccupationAmplitudes I) :=
  (ContinuousLinearMap.compL ℂ
    (OccupationAmplitudes I →L[ℂ] OccupationAmplitudes I)
    (OccupationAmplitudes (I × J) →L[ℂ] OccupationAmplitudes (I × J)) ℂ).flip
      occupationObservableLiftCLM

@[simp] theorem restrictOccupationExpectation_apply
    (ω : LocalExpectation (OccupationAmplitudes (I × J)))
    (A : OccupationAmplitudes I →L[ℂ] OccupationAmplitudes I) :
    restrictOccupationExpectation ω A = ω (occupationObservableLift A) := rfl

theorem norm_restrictOccupationExpectation_le
    (ω : LocalExpectation (OccupationAmplitudes (I × J))) :
    ‖restrictOccupationExpectation ω‖ ≤ ‖ω‖ := by
  apply ContinuousLinearMap.opNorm_le_bound (restrictOccupationExpectation ω) (norm_nonneg ω)
  intro A
  rw [restrictOccupationExpectation_apply]
  exact (ω.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (norm_occupationObservableLift_le A) (norm_nonneg _))

@[simp] theorem restrictOccupationExpectation_vector (u : OccupationAmplitudes (I × J)) :
    restrictOccupationExpectation (vectorExpectation u) = occupationReducedExpectation u := by
  apply ContinuousLinearMap.ext
  intro A
  exact (occupationReducedExpectation_eq_joint u A).symm

/-- The local expectation of a mixture is the weighted sum of the reduced
expectations of its joint waves. -/
theorem restrictOccupationExpectation_mixed_apply {S : Type*}
    (p : S → ℝ) (u : S → OccupationAmplitudes (I × J))
    (hp : ∀ i, 0 ≤ p i) (hS : Summable p) (hu : ∀ i, ‖u i‖ ≤ 1)
    (A : OccupationAmplitudes I →L[ℂ] OccupationAmplitudes I) :
    restrictOccupationExpectation (mixedLocalExpectation p u) A =
      ∑' i, (p i : ℂ) * occupationReducedExpectation (u i) A := by
  rw [restrictOccupationExpectation_apply, mixedLocalExpectation_apply p u hp hS hu]
  exact tsum_congr (fun i ↦ congrArg ((p i : ℂ) * ·) (occupationReducedExpectation_eq_joint (u i) A).symm)


/-- A local occupation reduction of a joint vector is a trace-class
expectation in the bounded-observable dual. -/
theorem occupationReducedExpectation_mem_localTraceClassSubspace
    (u : OccupationAmplitudes (I × J)) :
    occupationReducedExpectation u ∈ localTraceClassSubspace := by
  unfold occupationReducedExpectation
  exact mixedLocalExpectation_mem_localTraceClassSubspace _ _
    (occupationWaveSliceWeight_nonneg u) (hasSum_occupationWaveSliceWeight u).summable
    (fun j ↦ norm_normalizeOccupationVector_le_one (occupationWaveSlice u j))

/-- Pullback along the local observable lift preserves trace-class
expectations. -/
theorem restrictOccupationExpectation_mem_localTraceClassSubspace
    {ω : LocalExpectation (OccupationAmplitudes (I × J))}
    (hω : ω ∈ localTraceClassSubspace) :
    restrictOccupationExpectation ω ∈ localTraceClassSubspace := by
  let S : Submodule ℂ (LocalExpectation (OccupationAmplitudes (I × J))) :=
    Submodule.span ℂ (Set.range vectorExpectation)
  let T : Submodule ℂ (LocalExpectation (OccupationAmplitudes I)) := localTraceClassSubspace
  let R : LocalExpectation (OccupationAmplitudes (I × J)) →L[ℂ]
      LocalExpectation (OccupationAmplitudes I) := restrictOccupationExpectation
  have hS : S ≤ T.comap R.toLinearMap := by
    apply Submodule.span_le.2
    rintro _ ⟨u, rfl⟩
    change restrictOccupationExpectation (vectorExpectation u) ∈ localTraceClassSubspace
    rw [restrictOccupationExpectation_vector]
    exact occupationReducedExpectation_mem_localTraceClassSubspace u
  have hT : IsClosed (T : Set (LocalExpectation (OccupationAmplitudes I))) := isClosed_closure
  have hsub : (S : Set (LocalExpectation (OccupationAmplitudes (I × J)))) ⊆
      R ⁻¹' (T : Set (LocalExpectation (OccupationAmplitudes I))) := hS
  exact (closure_minimal hsub (hT.preimage R.continuous)) hω

/-- The local diagonal energy can be computed by summing local energies of
the slices, or by inserting its diagonal weights in the joint state. -/
theorem hasSum_occupationWaveSlice_energy (u : OccupationAmplitudes (I × J)) (e : I → ℝ)
    (hE : Summable (fun q : I × J ↦ e q.1 * ‖u q‖ ^ 2)) :
    HasSum (fun j ↦ ∑' i, e i * ‖occupationWaveSlice u j i‖ ^ 2)
      (∑' q : I × J, e q.1 * ‖u q‖ ^ 2) := by
  have h : HasSum (fun q : J × I ↦ e q.2 * ‖u q.swap‖ ^ 2)
      (∑' q : I × J, e q.1 * ‖u q‖ ^ 2) :=
    (Equiv.prodComm J I).hasSum_iff.2 hE.hasSum
  exact h.prod_fiberwise (fun j ↦ (h.summable.prod_factor j).hasSum)

end

end BoseEinstein
