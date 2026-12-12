import BoseEinstein.StaticProbeHardSphereEigen
import BoseEinstein.StaticProbeBoundedPerturbationSlope
import BoseEinstein.FreeHeatGenerator

/-! The repulsive static probe semigroup on the bounded-interaction bosonic sector. -/
namespace BoseEinstein

open MeasureTheory Filter Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Topology InnerProductSpace ComplexConjugate

open private norm_staticProbePathOperator_le_one from BoseEinstein.StaticProbeHardSphereSpectrum
open private sampledBoundedStaticProbeSlope sampledBoundedStaticProbeSlopeMultiplier
  abs_sampledBoundedStaticProbeSlope_le staticProbePathOperator_sub_bounded_labelledHeat_pairing
  from BoseEinstein.StaticProbeBoundedPerturbationSlope
open private freeHeatCoefficient norm_freeHeatCoefficient_le from BoseEinstein.FreeHeatGenerator
open private positive_eigenvector_of_square dyadicTime_pos dyadicTime_succ tendsto_dyadicTime
  from BoseEinstein.StaticProbeHardSphereEigen

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The physical tilted path operator restricted to symmetric configurations. -/
def staticProbeBoundedHeat (b : Box) (v : BoundedRepulsion)
    {w : Torus b.side → ℝ} (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x)
    {t : ℝ} (ht : 0 < t) : BosonicL2 b →L[ℂ] BosonicL2 b :=
  ((staticProbePathOperator b (.bounded v) hw hw₀ ht).comp (bosonicSubmodule b).subtypeL).codRestrict
    (bosonicSubmodule b) (staticProbePathOperator_mem_bosonic b (.bounded v) hw hw₀ ht)

theorem isSelfAdjoint_staticProbeBoundedHeat (b : Box) (v : BoundedRepulsion)
    {w : Torus b.side → ℝ} (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x)
    {t : ℝ} (ht : 0 < t) : IsSelfAdjoint (staticProbeBoundedHeat b v hw hw₀ ht) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (isSelfAdjoint_staticProbePathOperator b (.bounded v) hw hw₀ ht) f.val g.val

theorem staticProbeBoundedHeat_add (b : Box) (v : BoundedRepulsion)
    {w : Torus b.side → ℝ} (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x) {C : ℝ} (hwC : ∀ x, |w x| ≤ C)
    {l r : ℝ} (hl : 0 < l) (hr : 0 < r) :
    staticProbeBoundedHeat b v hw hw₀ (add_pos hl hr) =
      (staticProbeBoundedHeat b v hw hw₀ hl).comp (staticProbeBoundedHeat b v hw hw₀ hr) := by
  apply ContinuousLinearMap.ext
  intro g
  apply Subtype.ext
  exact DFunLike.congr_fun (staticProbePathOperator_add b (.bounded v) hw hw₀ hwC hl hr) g.val

theorem norm_staticProbeBoundedHeat_le_one (b : Box) (v : BoundedRepulsion)
    {w : Torus b.side → ℝ} (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x) {t : ℝ} (ht : 0 < t) :
    ‖staticProbeBoundedHeat b v hw hw₀ ht‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro g
  change ‖staticProbePathOperator b (.bounded v) hw hw₀ ht g.val‖ ≤ 1 * ‖g.val‖
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
    (norm_staticProbePathOperator_le_one b (.bounded v) hw hw₀ ht) (norm_nonneg _))

private theorem norm_staticProbePathOperator_sub_boundedLabelledHeat_le (b : Box) (v : BoundedRepulsion)
    {w : Torus b.side → ℝ} (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x)
    {C : ℝ} (hwC : ∀ x, |w x| ≤ C) {t : ℝ} (ht : 0 < t) :
    ‖staticProbePathOperator b (.bounded v) hw hw₀ ht - labelledHeat b (.bounded v) t ht‖ ≤
      t * (b.particles * C) := by
  let D := staticProbePathOperator b (.bounded v) hw hw₀ ht - labelledHeat b (.bounded v) t ht
  let M := sampledBoundedStaticProbeSlopeMultiplier b v hw hw₀ hwC ht
  have hC : 0 ≤ C := (abs_nonneg _).trans (hwC 0)
  have hM : ‖M‖ ≤ b.particles * C :=
    norm_boundedRealMultiplication_le _ _ (mul_nonneg (Nat.cast_nonneg _) hC)
      (Eventually.of_forall (abs_sampledBoundedStaticProbeSlope_le b v hw₀ hwC ht))
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro g
  change ‖D g‖ ≤ _
  rcases eq_or_lt_of_le (norm_nonneg (D g)) with hZero | hPos
  · rw [← hZero]
    positivity
  · have hPair := staticProbePathOperator_sub_bounded_labelledHeat_pairing b v hw hw₀ hwC ht (D g) g
    rw [← inner_sub_right] at hPair
    change ⟪D g, D g⟫_ℂ / (t : ℂ) =
      ⟪samplePull b 0 0 (D g), M (samplePull b t 1 g)⟫_ℂ at hPair
    have hN := congrArg norm hPair
    simp only [norm_div, inner_self_eq_norm_sq_to_K, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg ht.le] at hN
    have h := (norm_inner_le_norm (𝕜 := ℂ) (samplePull b 0 0 (D g)) (M (samplePull b t 1 g))).trans
      (mul_le_mul_of_nonneg_left (M.le_opNorm _) (norm_nonneg _))
    rw [hN.symm, (samplePull b 0 0).norm_map, (samplePull b t 1).norm_map] at h
    apply (mul_le_mul_iff_right₀ hPos).mp
    have h' := (div_le_iff₀ ht).mp h
    calc
      ‖D g‖ * ‖D g‖ = ‖((‖D g‖ : ℝ) : ℂ)‖ ^ 2 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg (D g)), pow_two]
      _ ≤ (‖D g‖ * (‖M‖ * ‖g‖)) * t := h'
      _ ≤ (‖D g‖ * ((b.particles * C) * ‖g‖)) * t :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM (norm_nonneg _)) (norm_nonneg _)) ht.le
      _ = _ := by ring

/-- Relative to the free heat, the bounded pair and field terms cost only
their uniform potential bound times the elapsed time. -/
theorem norm_staticProbeBoundedHeat_sub_freeHeat_le (b : Box) (v : BoundedRepulsion)
    {w : Torus b.side → ℝ} (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x)
    {C D : ℝ} (hwC : ∀ x, |w x| ≤ C) (hD : 0 ≤ D)
    (hV : ∀ X, (Interaction.bounded v).pairEnergy b X ≤ D) {t : ℝ} (ht : 0 < t) :
    ‖staticProbeBoundedHeat b v hw hw₀ ht - bosonicFreeHeat b t‖ ≤ t * (b.particles * C + D) := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hwC 0)
  let A := staticProbePathOperator b (.bounded v) hw hw₀ ht
  let S := labelledHeat b (.bounded v) t ht
  let F := freeTransition b.particles b.side t
  have hA : ‖A - S‖ ≤ t * (b.particles * C) :=
    norm_staticProbePathOperator_sub_boundedLabelledHeat_le b v hw hw₀ hwC ht
  have hS : ‖S - F‖ ≤ t * D := norm_softPathTransition_sub_freeTransition_le b v ht.le hD hV
  have hBound : ‖A - F‖ ≤ t * (b.particles * C + D) := by
    rw [show A - F = (A - S) + (S - F) by abel, mul_add]
    exact (norm_add_le _ _).trans (add_le_add hA hS)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro g
  have hFree := DFunLike.congr_fun (freeTransition_subtypeL b ht.le) g
  change F g.val = (bosonicFreeHeat b t g).val at hFree
  change ‖A g.val - (bosonicFreeHeat b t g).val‖ ≤ _ * ‖g.val‖
  rw [← hFree, ← sub_apply]
  exact ((A - F).le_opNorm _).trans (mul_le_mul_of_nonneg_right hBound (norm_nonneg _))

private theorem isCompactOperator_bosonicFreeHeat_pos (b : Box) {t : ℝ} (ht : 0 < t) :
    IsCompactOperator (bosonicFreeHeat b t) := by
  let T : Temperature := ⟨t⁻¹, inv_pos.mpr ht⟩
  have h := (summable_idealBoltzmannWeights b T).tendsto_cofinite_zero
  have hEq (n : Occupation b.particles) : freeHeatCoefficient b t n =
      (boltzmannWeight (occupationKineticEnergy b.side) T n : ℂ) := by
    unfold freeHeatCoefficient boltzmannWeight
    change (Real.exp (-max 0 t * occupationKineticEnergy b.side n) : ℂ) =
      (Real.exp (-occupationKineticEnergy b.side n / (t⁻¹)) : ℂ)
    rw [max_eq_right ht.le, div_inv_eq_mul]
    congr 2
    ring
  have hW : Tendsto (freeHeatCoefficient b t) cofinite (𝓝 0) := by
    have h' := Complex.continuous_ofReal.continuousAt.tendsto.comp h
    convert h' using 1
    exact funext hEq
  let F := (occupationBasis b).repr.toContinuousLinearEquiv
  unfold bosonicFreeHeat diagonalInBasis
  exact ((isCompactOperator_diagonalLp _ zero_le_one (norm_freeHeatCoefficient_le b t) hW).comp_clm
    F.toContinuousLinearMap).clm_comp F.symm.toContinuousLinearMap

/-- The repulsive tilted heat is compact at every positive time. -/
theorem isCompactOperator_staticProbeBoundedHeat (b : Box) (v : BoundedRepulsion)
    {w : Torus b.side → ℝ} (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x) {C : ℝ} (hwC : ∀ x, |w x| ≤ C)
    {t : ℝ} (ht : 0 < t) : IsCompactOperator (staticProbeBoundedHeat b v hw hw₀ ht) := by
  let K : Set (BosonicL2 b →L[ℂ] BosonicL2 b) := { A | IsCompactOperator A }
  have hK : IsClosed K := isClosed_setOfPred_isCompactOperator
  change staticProbeBoundedHeat b v hw hw₀ ht ∈ K
  rw [← hK.closure_eq]
  have hClosure : staticProbeBoundedHeat b v hw hw₀ ht ∈ closure K := by
    apply (@Metric.mem_closure_iff (BosonicL2 b →L[ℂ] BosonicL2 b) _ K
      (staticProbeBoundedHeat b v hw hw₀ ht)).mpr
    intro ε hε
    obtain ⟨D, hD, hV⟩ := (Interaction.bounded v).pairEnergy_bounded b
    let M := b.particles * C + D
    have hM : 0 ≤ M := add_nonneg (mul_nonneg (Nat.cast_nonneg _) ((abs_nonneg _).trans (hwC 0))) hD
    let s := min (t / 2) (ε / (2 * (M + 1)))
    have hs : 0 < s := lt_min (half_pos ht) (div_pos hε (by positivity))
    have hr : 0 < t - s := sub_pos.mpr ((min_le_left _ _).trans_lt (half_lt_self ht))
    let A := staticProbeBoundedHeat b v hw hw₀ hr
    refine ⟨A.comp (bosonicFreeHeat b s), (isCompactOperator_bosonicFreeHeat_pos b hs).clm_comp A, ?_⟩
    have hadd : staticProbeBoundedHeat b v hw hw₀ ht = A.comp (staticProbeBoundedHeat b v hw hw₀ hs) := by
      have h := staticProbeBoundedHeat_add b v hw hw₀ hwC hr hs
      change (fun u : {x : ℝ // 0 < x} ↦ staticProbeBoundedHeat b v hw hw₀ u.property)
        ⟨t - s + s, add_pos hr hs⟩ = _ at h
      rwa [show (⟨t - s + s, add_pos hr hs⟩ : {x : ℝ // 0 < x}) = ⟨t, ht⟩ from Subtype.ext (sub_add_cancel t s)] at h
    rw [dist_eq_norm (staticProbeBoundedHeat b v hw hw₀ ht) (A.comp (bosonicFreeHeat b s)),
      hadd, ← ContinuousLinearMap.comp_sub]
    calc
      _ ≤ ‖A‖ * ‖staticProbeBoundedHeat b v hw hw₀ hs - bosonicFreeHeat b s‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * (s * M) := mul_le_mul (norm_staticProbeBoundedHeat_le_one b v hw hw₀ hr)
        (norm_staticProbeBoundedHeat_sub_freeHeat_le b v hw hw₀ hwC hD hV hs)
        (norm_nonneg (staticProbeBoundedHeat b v hw hw₀ hs - bosonicFreeHeat b s)) zero_le_one
      _ < ε := by
        rw [one_mul]
        have h := mul_le_mul_of_nonneg_right (show s ≤ ε / (2 * (M + 1)) from min_le_right _ _) hM
        apply h.trans_lt
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2 * (M + 1))]
        nlinarith only [mul_nonneg hε.le hM, hε]
  exact hClosure


theorem staticProbeBoundedHeat_square (b : Box) (v : BoundedRepulsion)
    {w : Torus b.side → ℝ} (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x) {C : ℝ} (hwC : ∀ x, |w x| ≤ C)
    {t : ℝ} (ht : 0 < t) : staticProbeBoundedHeat b v hw hw₀ ht =
    (staticProbeBoundedHeat b v hw hw₀ (half_pos ht)).comp (staticProbeBoundedHeat b v hw hw₀ (half_pos ht)) := by
  let A (u : {u : ℝ // 0 < u}) := staticProbeBoundedHeat b v hw hw₀ u.property
  change A ⟨t, ht⟩ = (A ⟨t / 2, half_pos ht⟩).comp (A ⟨t / 2, half_pos ht⟩)
  have h := staticProbeBoundedHeat_add b v hw hw₀ hwC (half_pos ht) (half_pos ht)
  change A ⟨t / 2 + t / 2, add_pos (half_pos ht) (half_pos ht)⟩ = _ at h
  rwa [show (⟨t / 2 + t / 2, add_pos (half_pos ht) (half_pos ht)⟩ : {u : ℝ // 0 < u}) =
    ⟨t, ht⟩ from Subtype.ext (by ring)] at h

theorem isPositive_staticProbeBoundedHeat (b : Box) (v : BoundedRepulsion)
    {w : Torus b.side → ℝ} (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x) {C : ℝ} (hwC : ∀ x, |w x| ≤ C)
    {t : ℝ} (ht : 0 < t) : (staticProbeBoundedHeat b v hw hw₀ ht).IsPositive := by
  let A := staticProbeBoundedHeat b v hw hw₀ (half_pos ht)
  have h := A.isPositive_adjoint_comp_self
  have hAdj : A.adjoint = A := isSelfAdjoint_staticProbeBoundedHeat b v hw hw₀ (half_pos ht)
  rw [hAdj] at h
  rw [staticProbeBoundedHeat_square b v hw hw₀ hwC ht]
  exact h

/-- A positive-time eigenvector evolves with its square-root eigenvalue at
half the duration. -/
theorem staticProbeBoundedHeat_apply_half_of_apply (b : Box) (v : BoundedRepulsion)
    {w : Torus b.side → ℝ} (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x) {C : ℝ} (hwC : ∀ x, |w x| ≤ C)
    {t : ℝ} (ht : 0 < t) (x : BosonicL2 b) {e : ℝ}
    (hx : staticProbeBoundedHeat b v hw hw₀ ht x = (Real.exp (-t * e) : ℂ) • x) :
    staticProbeBoundedHeat b v hw hw₀ (half_pos ht) x = (Real.exp (-(t / 2) * e) : ℂ) • x := by
  apply positive_eigenvector_of_square _ (isPositive_staticProbeBoundedHeat b v hw hw₀ hwC (half_pos ht))
    x (Real.exp_pos _).le
  rw [← ContinuousLinearMap.comp_apply, ← staticProbeBoundedHeat_square b v hw hw₀ hwC ht, hx]
  congr 1
  rw [sq, ← Real.exp_add]
  congr 2
  ring

theorem staticProbeBoundedHeat_dyadic_apply_of_apply (b : Box) (v : BoundedRepulsion)
    {w : Torus b.side → ℝ} (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x) {C : ℝ} (hwC : ∀ x, |w x| ≤ C)
    {t : ℝ} (ht : 0 < t) (x : BosonicL2 b) {e : ℝ}
    (hx : staticProbeBoundedHeat b v hw hw₀ ht x = (Real.exp (-t * e) : ℂ) • x) (n : ℕ) :
    let s := t * (1 / 2 : ℝ) ^ n
    staticProbeBoundedHeat b v hw hw₀ (dyadicTime_pos ht n) x = (Real.exp (-s * e) : ℂ) • x := by
  let A (u : {u : ℝ // 0 < u}) := staticProbeBoundedHeat b v hw hw₀ u.property
  induction n with
  | zero =>
    change A ⟨t * (1 / 2 : ℝ) ^ 0, dyadicTime_pos ht 0⟩ x = _
    rw [show (⟨t * (1 / 2 : ℝ) ^ 0, dyadicTime_pos ht 0⟩ : {u : ℝ // 0 < u}) = ⟨t, ht⟩ from
      Subtype.ext (by simp)]
    simpa only [pow_zero, mul_one] using hx
  | succ n h =>
    change A ⟨t * (1 / 2 : ℝ) ^ (n + 1), dyadicTime_pos ht (n + 1)⟩ x =
      (Real.exp (-(t * (1 / 2 : ℝ) ^ (n + 1)) * e) : ℂ) • x
    rw [show (⟨t * (1 / 2 : ℝ) ^ (n + 1), dyadicTime_pos ht (n + 1)⟩ : {u : ℝ // 0 < u}) =
      ⟨(t * (1 / 2 : ℝ) ^ n) / 2, half_pos (dyadicTime_pos ht n)⟩ from Subtype.ext (dyadicTime_succ t n)]
    rw [dyadicTime_succ]
    exact staticProbeBoundedHeat_apply_half_of_apply b v hw hw₀ hwC (dyadicTime_pos ht n) x h

theorem bosonicFreeHeat_diagonal_hasSum (b : Box) {t : ℝ} (ht : 0 ≤ t) (x : BosonicL2 b) :
    HasSum (fun i ↦ Real.exp (-t * occupationKineticEnergy b.side i) *
      ‖(occupationBasis b).repr x i‖ ^ 2) (⟪x, bosonicFreeHeat b t x⟫_ℂ).re := by
  let B := occupationBasis b
  let A := bosonicFreeHeat b t
  let L : BosonicL2 b →L[ℝ] ℝ := Complex.reCLM.comp ((innerSL ℂ x).restrictScalars ℝ)
  have h := ((B.hasSum_repr x).mapL A).mapL L
  refine h.congr_fun (fun i ↦ ?_)
  symm
  change (⟪x, A ((B.repr x i) • B i)⟫_ℂ).re = _
  rw [map_smul]
  have hEig : A (B i) = (Real.exp (-t * occupationKineticEnergy b.side i) : ℂ) • B i := by
    simp only [A, bosonicFreeHeat, B, diagonalInBasis_apply_basis, freeHeatCoefficient, max_eq_right ht]
  rw [hEig, smul_smul]
  change (⟪x, (B.repr x i * (Real.exp (-t * occupationKineticEnergy b.side i) : ℂ)) • B i⟫_ℂ).re = _
  rw [inner_smul_right (𝕜 := ℂ) x (B i)]
  let z : ℂ := B.repr x i
  have hC : ⟪x, B i⟫_ℂ = conj z := by
    unfold z
    rw [HilbertBasis.repr_apply_apply]
    exact (inner_conj_symm (𝕜 := ℂ) x (B i)).symm
  let w := Real.exp (-t * occupationKineticEnergy b.side i)
  change (z * (w : ℂ) * ⟪x, B i⟫_ℂ).re = w * ‖z‖ ^ 2
  rw [hC, mul_comm z (w : ℂ), mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.ofReal_re]

theorem abs_freeDiagonal_sub_boundedProbeDiagonal_le (b : Box) (v : BoundedRepulsion)
    {w : Torus b.side → ℝ} (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x)
    {C D : ℝ} (hwC : ∀ x, |w x| ≤ C) (hD : 0 ≤ D)
    (hV : ∀ X, (Interaction.bounded v).pairEnergy b X ≤ D) {t : ℝ} (ht : 0 < t) (x : BosonicL2 b) :
    |(⟪x, bosonicFreeHeat b t x⟫_ℂ).re - (⟪x, staticProbeBoundedHeat b v hw hw₀ ht x⟫_ℂ).re| ≤
      t * (b.particles * C + D) * ‖x‖ ^ 2 := by
  let A := staticProbeBoundedHeat b v hw hw₀ ht - bosonicFreeHeat b t
  have hSub : ⟪x, A x⟫_ℂ = ⟪x, staticProbeBoundedHeat b v hw hw₀ ht x⟫_ℂ -
      ⟪x, bosonicFreeHeat b t x⟫_ℂ :=
    inner_sub_right x (staticProbeBoundedHeat b v hw hw₀ ht x) (bosonicFreeHeat b t x)
  rw [abs_sub_comm, ← Complex.sub_re, ← hSub]
  calc
    _ ≤ ‖⟪x, A x⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖x‖ * ‖A x‖ := norm_inner_le_norm (𝕜 := ℂ) x (A x)
    _ ≤ ‖x‖ * (‖A‖ * ‖x‖) := mul_le_mul_of_nonneg_left (A.le_opNorm x) (norm_nonneg _)
    _ ≤ ‖x‖ * ((t * (b.particles * C + D)) * ‖x‖) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (norm_staticProbeBoundedHeat_sub_freeHeat_le b v hw hw₀ hwC hD hV ht)
        (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
/-- The bounded probe cannot create a positive-time kernel, since dyadic
halving reduces a hypothetical null vector to the unperturbed short-time
heat with a vanishing error. -/
theorem injective_staticProbeBoundedHeat (b : Box) (v : BoundedRepulsion)
    {w : Torus b.side → ℝ} (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x) {C : ℝ} (hwC : ∀ x, |w x| ≤ C)
    {t : ℝ} (ht : 0 < t) : Function.Injective (staticProbeBoundedHeat b v hw hw₀ ht) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  let s (n : ℕ) := t * (1 / 2 : ℝ) ^ n
  have hs0 (n : ℕ) : 0 < s n := dyadicTime_pos ht n
  have hz (n : ℕ) : staticProbeBoundedHeat b v hw hw₀ (hs0 n) x = 0 := by
    induction n with
    | zero =>
      let A (u : {u : ℝ // 0 < u}) := staticProbeBoundedHeat b v hw hw₀ u.property
      change A ⟨s 0, hs0 0⟩ x = 0
      rwa [show (⟨s 0, hs0 0⟩ : {u : ℝ // 0 < u}) = ⟨t, ht⟩ from Subtype.ext (by simp [s])]
    | succ n ih =>
      have he := positive_eigenvector_of_square (staticProbeBoundedHeat b v hw hw₀ (half_pos (hs0 n)))
        (isPositive_staticProbeBoundedHeat b v hw hw₀ hwC (half_pos (hs0 n))) x (q := 0) le_rfl (by
          rw [← ContinuousLinearMap.comp_apply, ← staticProbeBoundedHeat_square b v hw hw₀ hwC (hs0 n), ih]
          simp)
      let A (u : {u : ℝ // 0 < u}) := staticProbeBoundedHeat b v hw hw₀ u.property
      change A ⟨s (n + 1), hs0 (n + 1)⟩ x = 0
      rw [show (⟨s (n + 1), hs0 (n + 1)⟩ : {u : ℝ // 0 < u}) =
        ⟨s n / 2, half_pos (hs0 n)⟩ from Subtype.ext (dyadicTime_succ t n)]
      simpa only [Complex.ofReal_zero, zero_smul] using he
  obtain ⟨D, hD, hV⟩ := (Interaction.bounded v).pairEnergy_bounded b
  by_contra hx0
  let B := occupationBasis b
  obtain ⟨i, hi⟩ : ∃ i, B.repr x i ≠ 0 := by
    by_contra! h
    apply hx0
    apply B.repr.injective
    ext i
    simpa only [map_zero, lp.coeFn_zero, Pi.zero_apply] using h i
  let E := occupationKineticEnergy b.side i
  let P := ‖B.repr x i‖ ^ 2
  have hP : 0 < P := pow_pos (norm_pos_iff.mpr hi) 2
  have hLower (n : ℕ) : Real.exp (-t * E) * P ≤ (⟪x, bosonicFreeHeat b (s n) x⟫_ℂ).re := by
    have he := bosonicFreeHeat_diagonal_hasSum b (hs0 n).le x
    have hs : s n ≤ t := by
      change t * (1 / 2 : ℝ) ^ n ≤ t
      exact mul_le_of_le_one_right ht.le (pow_le_one₀ (by norm_num) (by norm_num))
    have hExp : Real.exp (-t * E) ≤ Real.exp (-(s n) * E) := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hs) (occupationKineticEnergy_nonneg b.side i))
    exact (mul_le_mul_of_nonneg_right hExp hP.le).trans (le_hasSum he i (fun j _ ↦ by positivity))
  have hUpper (n : ℕ) : (⟪x, bosonicFreeHeat b (s n) x⟫_ℂ).re ≤ s n * (b.particles * C + D) * ‖x‖ ^ 2 := by
    have h := abs_freeDiagonal_sub_boundedProbeDiagonal_le b v hw hw₀ hwC hD hV (hs0 n) x
    rw [hz n, inner_zero_right, Complex.zero_re, sub_zero] at h
    exact (le_abs_self _).trans h
  have hlim : Tendsto (fun n ↦ s n * (b.particles * C + D) * ‖x‖ ^ 2) atTop (𝓝 0) := by
    simpa only [zero_mul] using ((tendsto_dyadicTime t).mul_const (b.particles * C + D)).mul_const (‖x‖ ^ 2)
  exact (not_le_of_gt (mul_pos (Real.exp_pos _) hP)) (ge_of_tendsto hlim
    (Eventually.of_forall (fun n ↦ (hLower n).trans (hUpper n))))


end
end BoseEinstein

