import BoseEinstein.ExchangeFillingNativeManyChartGibbsCore
import BoseEinstein.LocalExchangeOutputMarginalPosition

/-! Bosonic normalization of the independently tagged native input and its genuine jet. -/

namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter Set MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace Topology
noncomputable section

open private waveRelabel waveRelabel_ae measurePreserving_waveRelabel
  from BoseEinstein.ExchangeFillingCoordinateRotationWave
open private inner_boundedRealMultiplication_re from BoseEinstein.LocalExchangeOutputMarginalPosition

variable {C ι : Type*} [Fintype C] [Fintype ι] [DecidableEq ι] [MeasurableSpace C]
variable {L M : SideLength}

local notation "InPoint" => ExchangeFillingManyChartInputPoint C L M
local notation "ν₁" => inputVolume C L M
local notation "ν" => Measure.pi (fun _ : ι ↦ ν₁)
local notation "Wave" => Lp ℂ 2 ν
local notation "JetSpace" => Wave × (ι × Fin 3 → Wave)

private def assignmentStabilizer (s : ι → Option C) : Finset (Equiv.Perm ι) := by
  classical
  exact Finset.univ.filter fun p ↦ s ∘ p = s

omit [MeasurableSpace C] [Fintype C] in
private theorem assignmentStabilizer_card_pos (s : ι → Option C) : 0 < (assignmentStabilizer s).card := by
  classical
  exact Finset.card_pos.2 ⟨Equiv.refl ι, by simp [assignmentStabilizer]⟩

private def symmetricNormalization (s : ι → Option C) : ℝ :=
  (Fintype.card (Equiv.Perm ι) : ℝ) * (assignmentStabilizer s).card

private def symmetricScale (s : ι → Option C) : ℂ := (((Real.sqrt (symmetricNormalization s))⁻¹ : ℝ) : ℂ)

private def symmetricSum (u : Wave) : Wave := ∑ p : Equiv.Perm ι, waveRelabel p u

omit [DecidableEq ι] in
private theorem waveRelabel_comp_input (p q : Equiv.Perm ι) (u : Wave) :
    waveRelabel p (waveRelabel q u) = waveRelabel (q.trans p) u := by
  apply Lp.ext
  filter_upwards [waveRelabel_ae p (waveRelabel q u),
    (measurePreserving_waveRelabel (μ := ν₁) p).quasiMeasurePreserving.ae (waveRelabel_ae q u),
    waveRelabel_ae (q.trans p) u] with x hp hq hr
  rw [hp, hq, hr]
  rfl

private def rightPermutation (p : Equiv.Perm ι) : Equiv.Perm (Equiv.Perm ι) :=
  ⟨fun q ↦ q.trans p, fun q ↦ q.trans p.symm, fun q ↦ by ext i; simp, fun q ↦ by ext i; simp⟩

private theorem waveRelabel_symmetricSum (p : Equiv.Perm ι) (u : Wave) :
    waveRelabel p (symmetricSum u) = symmetricSum u := by
  unfold symmetricSum
  rw [map_sum]
  simp_rw [waveRelabel_comp_input]
  exact Equiv.sum_comp (rightPermutation p) (fun q ↦ waveRelabel q u)

/-- Normalize the orbit of the ordered species assignment. -/
def symmetrizeInput (s : ι → Option C) (u : Wave) : Wave :=
  symmetricScale s • symmetricSum u

/-- The normalized representative used in the pointwise native exchange on all labels. -/
def symmetrizeInputValue (s : ι → Option C) (U : (ι → InPoint) → ℂ) (x : ι → InPoint) : ℂ :=
  symmetricScale s * ∑ p : Equiv.Perm ι, U (x ∘ p)

omit [Fintype C] [MeasurableSpace C] in
theorem symmetrizeInputValue_symmetric (s : ι → Option C) (U : (ι → InPoint) → ℂ)
    (p : Equiv.Perm ι) (x : ι → InPoint) :
    symmetrizeInputValue s U (x ∘ p) = symmetrizeInputValue s U x := by
  unfold symmetrizeInputValue
  exact congrArg (symmetricScale s * ·) (Equiv.sum_comp (rightPermutation p) (fun q ↦ U (x ∘ q)))

/-- Transport the derivatives by the same permutations as the original wave. -/
def symmetrizeInputJet (s : ι → Option C) (u : JetSpace) : JetSpace :=
  (symmetrizeInput s u.1, fun q ↦ symmetricScale s •
    ∑ p : Equiv.Perm ι, waveRelabel p (u.2 (p.symm q.1, q.2)))

theorem continuous_symmetrizeInputJet (s : ι → Option C) : Continuous (symmetrizeInputJet (L := L) (M := M) s) := by
  apply Continuous.prodMk
  · have hC (p : Equiv.Perm ι) : Continuous (fun u : JetSpace ↦ waveRelabel p u.1) :=
      (waveRelabel (μ := ν₁) p).continuous.comp continuous_fst
    exact (continuous_finsetSum Finset.univ fun p _ ↦ hC p).const_smul (symmetricScale s)
  · apply continuous_pi
    intro q
    have hC (p : Equiv.Perm ι) : Continuous (fun u : JetSpace ↦ waveRelabel p (u.2 (p.symm q.1, q.2))) :=
      (waveRelabel (μ := ν₁) p).continuous.comp ((continuous_apply (p.symm q.1, q.2)).comp continuous_snd)
    exact (continuous_finsetSum Finset.univ fun p _ ↦ hC p).const_smul (symmetricScale s)

private theorem scaledRelabelSum_ae (s : ι → Option C) (f : Equiv.Perm ι → Wave)
    (U : Equiv.Perm ι → (ι → InPoint) → ℂ) (hU : ∀ p, f p =ᵐ[ν] U p) :
    symmetricScale s • (∑ p, waveRelabel p (f p)) =ᵐ[ν]
      fun x ↦ symmetricScale s * ∑ p, U p (x ∘ p) := by
  let R := ∑ p, waveRelabel p (f p)
  have hRel : ∀ᵐ x ∂ν, ∀ p, waveRelabel p (f p) x = U p (x ∘ p) := by
    apply ae_all_iff.2
    intro p
    exact (waveRelabel_ae p (f p)).trans ((measurePreserving_waveRelabel (μ := ν₁) p).quasiMeasurePreserving.ae (hU p))
  filter_upwards [Lp.coeFn_smul (symmetricScale s) R, Lp.coeFn_finsetSum Finset.univ (fun p ↦ waveRelabel p (f p)), hRel]
    with x hScale hSum hx
  change (symmetricScale s • R) x = _
  rw [hScale, Pi.smul_apply, smul_eq_mul, hSum, Finset.sum_apply]
  congr 1
  exact Finset.sum_congr rfl fun p _ ↦ hx p

theorem symmetrizeInput_ae (s : ι → Option C) (u : Wave) (U : (ι → InPoint) → ℂ) (hU : u =ᵐ[ν] U) :
    symmetrizeInput s u =ᵐ[ν] symmetrizeInputValue s U :=
  scaledRelabelSum_ae s (fun _ ↦ u) (fun _ ↦ U) (fun _ ↦ hU)

omit [Fintype C] [Fintype ι] [MeasurableSpace C] in
private theorem inputShiftAt_comp_perm (a : ι) (j : Fin 3) (t : ℝ) (x : ι → InPoint) (p : Equiv.Perm ι) :
    inputShiftAt a j t x ∘ p = inputShiftAt (p.symm a) j t (x ∘ p) := by
  funext i
  by_cases hi : i = p.symm a
  · subst i
    simp [inputShiftAt]
  · have hn : p i ≠ a := fun h ↦ hi (p.eq_symm_apply.mpr h)
    simp [inputShiftAt, Function.update_of_ne hi, Function.update_of_ne hn]

omit [Fintype C] [MeasurableSpace C] in
private theorem hasDerivAt_symmetrizeInputValue (s : ι → Option C) (U : (ι → InPoint) → ℂ)
    (hDiff : ∀ a j, InputDirectionallyDifferentiable a j U) (a : ι) (j : Fin 3) (x : ι → InPoint) :
    HasDerivAt (fun t ↦ symmetrizeInputValue s U (inputShiftAt a j t x))
      (symmetricScale s * ∑ p : Equiv.Perm ι, inputDirectionalDerivative (p.symm a) j U (x ∘ p)) 0 := by
  have hP (p : Equiv.Perm ι) (_ : p ∈ Finset.univ) :
      HasDerivAt (fun t ↦ U (inputShiftAt a j t x ∘ p))
        (inputDirectionalDerivative (p.symm a) j U (x ∘ p)) 0 := by
    simp_rw [inputShiftAt_comp_perm]
    exact (hDiff (p.symm a) j (x ∘ p)).hasDerivAt
  exact (HasDerivAt.fun_sum hP).const_mul _

omit [Fintype C] [MeasurableSpace C] in
theorem inputDirectionallyDifferentiable_symmetrizeInputValue (s : ι → Option C) (U : (ι → InPoint) → ℂ)
    (hDiff : ∀ a j, InputDirectionallyDifferentiable a j U) (a : ι) (j : Fin 3) :
    InputDirectionallyDifferentiable a j (symmetrizeInputValue s U) :=
  fun x ↦ (hasDerivAt_symmetrizeInputValue s U hDiff a j x).differentiableAt

theorem symmetrizeInputJet_ae (s : ι → Option C) (u : JetSpace) (U : (ι → InPoint) → ℂ)
    (hDiff : ∀ a j, InputDirectionallyDifferentiable a j U)
    (hU : u.1 =ᵐ[ν] U) (hD : ∀ q, u.2 q =ᵐ[ν] inputDirectionalDerivative q.1 q.2 U) :
    (symmetrizeInputJet s u).1 =ᵐ[ν] symmetrizeInputValue s U ∧
      ∀ q, (symmetrizeInputJet s u).2 q =ᵐ[ν] inputDirectionalDerivative q.1 q.2 (symmetrizeInputValue s U) := by
  refine ⟨symmetrizeInput_ae s u.1 U hU, fun q ↦ ?_⟩
  exact (scaledRelabelSum_ae s (fun p ↦ u.2 (p.symm q.1, q.2))
    (fun p ↦ inputDirectionalDerivative (p.symm q.1) q.2 U) (fun p ↦ hD (p.symm q.1, q.2))).trans
    (Filter.EventuallyEq.of_eq (funext fun x ↦ (hasDerivAt_symmetrizeInputValue s U hDiff q.1 q.2 x).deriv.symm))

theorem measurable_symmetrizeInputValue (s : ι → Option C) {U : (ι → InPoint) → ℂ} (hU : Measurable U) :
    Measurable (symmetrizeInputValue s U) :=
  measurable_const.mul (Finset.measurable_sum _ fun p _ ↦ hU.comp
    (measurePreserving_waveRelabel (μ := ν₁) p).measurable)

omit [Fintype C] [MeasurableSpace C] in
theorem symmetrizeInputValue_fixedPhysicalNumber (s : ι → Option C) (n : ℕ)
    (U : (ι → InPoint) → ℂ) (hNum : ∀ x, localExchangePhysicalCount (inputPhysicalTag ∘ x) ≠ n → U x = 0)
    (x : ι → InPoint) (hx : localExchangePhysicalCount (inputPhysicalTag ∘ x) ≠ n) :
    symmetrizeInputValue s U x = 0 := by
  have hCount (p : Equiv.Perm ι) :
      localExchangePhysicalCount (inputPhysicalTag ∘ (x ∘ p)) = localExchangePhysicalCount (inputPhysicalTag ∘ x) :=
    Equiv.sum_comp p (fun i ↦ if inputPhysicalTag (x i) then 0 else 1)
  unfold symmetrizeInputValue
  rw [Finset.sum_eq_zero (fun p _ ↦ hNum _ (hCount p ▸ hx)), mul_zero]

/-- The native branch whose labels have precisely the indicated input species. -/
def nativeAssignmentBranch (s : ι → Option C) : Set (ι → InPoint) :=
  {x | inputTag L M ∘ x = s}

omit [DecidableEq ι] in
private theorem inner_waveRelabel_eq_zero_off_assignment (s : ι → Option C) (p : Equiv.Perm ι)
    (hp : s ∘ p ≠ s) {u v : Wave}
    (hu : ∀ᵐ x ∂ν, x ∉ nativeAssignmentBranch s → u x = 0)
    (hv : ∀ᵐ x ∂ν, x ∉ nativeAssignmentBranch s → v x = 0) :
    ⟪u, waveRelabel p v⟫_ℂ = 0 := by
  rw [L2.inner_def, ← integral_zero (ι → InPoint) ℂ]
  apply integral_congr_ae
  filter_upwards [hu, (measurePreserving_waveRelabel (μ := ν₁) p).quasiMeasurePreserving.ae hv,
    waveRelabel_ae p v] with x hu hv he
  rw [RCLike.inner_apply, he]
  by_cases hx : x ∈ nativeAssignmentBranch s
  · have hOff : x ∘ p ∉ nativeAssignmentBranch s := by
      intro hx'
      exact hp ((congrArg (· ∘ p) hx).symm.trans hx')
    rw [hv hOff, zero_mul]
  · rw [hu hx, map_zero, mul_zero]

set_option maxHeartbeats 1450000 in
/-- Normalized symmetrization preserves the true inner product of ordered branch
waves when the second wave already has the within-species bosonic symmetry. -/
theorem inner_symmetrizeInput_eq (s : ι → Option C) {u v : Wave}
    (hu : ∀ᵐ x ∂ν, x ∉ nativeAssignmentBranch s → u x = 0)
    (hv : ∀ᵐ x ∂ν, x ∉ nativeAssignmentBranch s → v x = 0)
    (hStab : ∀ p : Equiv.Perm ι, s ∘ p = s → waveRelabel p v = v) :
    ⟪symmetrizeInput s u, symmetrizeInput s v⟫_ℂ = ⟪u, v⟫_ℂ := by
  classical
  let N := symmetricNormalization s
  have hInner : ⟪symmetricSum u, symmetricSum v⟫_ℂ = (N : ℂ) * ⟪u, v⟫_ℂ := by
    have hPoint (p : Equiv.Perm ι) : ⟪waveRelabel p u, symmetricSum v⟫_ℂ = ⟪u, symmetricSum v⟫_ℂ := by
      calc
        _ = ⟪waveRelabel p u, waveRelabel p (symmetricSum v)⟫_ℂ :=
          congrArg (fun v' ↦ ⟪waveRelabel p u, v'⟫_ℂ) (waveRelabel_symmetricSum p v).symm
        _ = _ := LinearIsometry.inner_map_map _ _ _
    have hSum : ⟪u, symmetricSum v⟫_ℂ = ((assignmentStabilizer s).card : ℂ) * ⟪u, v⟫_ℂ := by
      have hTerm (p : Equiv.Perm ι) : ⟪u, waveRelabel p v⟫_ℂ = if s ∘ p = s then ⟪u, v⟫_ℂ else 0 := by
        by_cases hp : s ∘ p = s
        · simp [hStab p hp, hp]
        · simp [inner_waveRelabel_eq_zero_off_assignment s p hp hu hv, hp]
      unfold symmetricSum
      simp_rw [inner_sum, hTerm]
      rw [← Finset.sum_filter]
      simp [assignmentStabilizer, nsmul_eq_mul]
    change ⟪∑ p : Equiv.Perm ι, waveRelabel p u, symmetricSum v⟫_ℂ = _
    simp_rw [sum_inner, hPoint, hSum, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    simp only [N, symmetricNormalization, Complex.ofReal_mul, Complex.ofReal_natCast]
    ring
  have hN : 0 < N := mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr (assignmentStabilizer_card_pos s))
  have hR := Real.sqrt_pos.2 hN
  let r : ℝ := (Real.sqrt N)⁻¹
  have hNorm : r * r * N = 1 := by
    change (Real.sqrt N)⁻¹ * (Real.sqrt N)⁻¹ * N = 1
    nth_rw 3 [← Real.mul_self_sqrt hN.le]
    field_simp [hR.ne']
  change ⟪(r : ℂ) • symmetricSum u, (r : ℂ) • symmetricSum v⟫_ℂ = _
  have hConj : (starRingEnd ℂ) (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
  rw [inner_smul_left, inner_smul_right, hConj, hInner, ← mul_assoc, ← mul_assoc,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, hNorm, Complex.ofReal_one, one_mul]

omit [DecidableEq ι] in
private theorem boundedRealMultiplication_comm_inputRelabel (g : (ι → InPoint) → ℝ)
    (hg : MemLp (fun x ↦ (g x : ℂ)) ∞ ν)
    (hInv : ∀ (p : Equiv.Perm ι) x, g (x ∘ p) = g x)
    (p : Equiv.Perm ι) (u : Wave) :
    waveRelabel p (boundedRealMultiplication g hg u) = boundedRealMultiplication g hg (waveRelabel p u) := by
  apply Lp.ext
  let hp := (measurePreserving_waveRelabel (μ := ν₁) p).quasiMeasurePreserving
  filter_upwards [waveRelabel_ae p (boundedRealMultiplication g hg u),
    hp.ae (boundedRealMultiplication_ae g hg u), boundedRealMultiplication_ae g hg (waveRelabel p u),
    waveRelabel_ae p u] with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄, hInv]

/-- Every bounded permutation-invariant position observable has the same
expectation on the actual symmetrized input and its ordered branch. -/
theorem integral_symmetrizeInput_weightedPosition_eq (s : ι → Option C) (u : Wave)
    (hu : ∀ᵐ x ∂ν, x ∉ nativeAssignmentBranch s → u x = 0)
    (hStab : ∀ p : Equiv.Perm ι, s ∘ p = s → waveRelabel p u = u)
    (g : (ι → InPoint) → ℝ) (hg : MemLp (fun x ↦ (g x : ℂ)) ∞ ν)
    (hInv : ∀ (p : Equiv.Perm ι) x, g (x ∘ p) = g x) :
    (∫ x, g x * ‖symmetrizeInput s u x‖ ^ 2 ∂ν) = ∫ x, g x * ‖u x‖ ^ 2 ∂ν := by
  let P := boundedRealMultiplication g hg
  have hComm (p : Equiv.Perm ι) : waveRelabel p (P u) = P (waveRelabel p u) :=
    boundedRealMultiplication_comm_inputRelabel g hg hInv p u
  have hOff : ∀ᵐ x ∂ν, x ∉ nativeAssignmentBranch s → P u x = 0 := by
    filter_upwards [boundedRealMultiplication_ae g hg u, hu] with x hx hu hOff
    rw [hx, hu hOff, mul_zero]
  have hS (p : Equiv.Perm ι) (hp : s ∘ p = s) : waveRelabel p (P u) = P u := by
    rw [hComm, hStab p hp]
  have hSP : symmetrizeInput s (P u) = P (symmetrizeInput s u) := by
    simp only [symmetrizeInput, symmetricSum, map_smul, map_sum, hComm]
  have hInner := inner_symmetrizeInput_eq s hu hOff hS
  rw [hSP] at hInner
  exact (inner_boundedRealMultiplication_re g hg (symmetrizeInput s u)).symm.trans
    ((congrArg Complex.re hInner).trans (inner_boundedRealMultiplication_re g hg u))

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
