import BoseEinstein.PeriodicSelectedHusimiCharacteristic
import BoseEinstein.CanonicalSelectedHusimiHighCovariance
import BoseEinstein.LocalStateWeylSpatialAverage
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Removing high periodic Fourier probes from actual canonical Weyl tests
-/

namespace BoseEinstein

open MeasureTheory Filter
open scoped BigOperators ENNReal InnerProductSpace ComplexConjugate Topology

noncomputable section

open private integral_norm_le_sqrt_integral_norm_sq norm_exp_imaginary_sub_le
  from BoseEinstein.LocalStateWeylSpatialAverage

variable {b : Box} {v : Interaction}

private theorem norm_periodicSectorWeylExpectation_le (b : Box) (ψ : BosonicL2 b)
    (f : CartesianCutOrbital (cartesianTerminalCube b.side.val)) :
    ‖periodicSectorWeylExpectation b ψ f‖ ≤ ‖ψ‖ ^ 2 := by
  classical
  let w := (periodicOccupationBasis b.side).repr (lp.single 2 b.particles ψ)
  change ‖⟪w, cartesianModalWeyl b.side f w⟫_ℂ‖ ≤ _
  refine (norm_inner_le_norm _ _).trans_eq ?_
  rw [(cartesianModalWeyl b.side f).norm_map]
  simp only [w, LinearIsometryEquiv.norm_map, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), pow_two]

private theorem SectorSpectralTrial.norm_periodicWeylExpectation_summand_le
    (s : SectorSpectralTrial b v) (f : CartesianCutOrbital (cartesianTerminalCube b.side.val)) (i : s.Index) :
    ‖(s.weight i : ℂ) * periodicSectorWeylExpectation b (formEmbedding b v (s.state i)) f‖ ≤ s.weight i := by
  have hi : ‖formEmbedding b v (s.state i)‖ = 1 := s.orthonormal_state.norm_eq_one i
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (s.weight_nonneg i)]
  apply mul_le_of_le_one_right (s.weight_nonneg i)
  simpa only [hi, one_pow] using norm_periodicSectorWeylExpectation_le b (formEmbedding b v (s.state i)) f

theorem SectorSpectralTrial.norm_periodicWeylExpectation_le
    (s : SectorSpectralTrial b v) (f : CartesianCutOrbital (cartesianTerminalCube b.side.val)) :
    ‖s.periodicWeylExpectation f‖ ≤ 1 := by
  let F (i : s.Index) := (s.weight i : ℂ) * periodicSectorWeylExpectation b (formEmbedding b v (s.state i)) f
  have hF := s.weight_sum.summable.of_nonneg_of_le (fun i ↦ norm_nonneg (F i))
    (s.norm_periodicWeylExpectation_summand_le f)
  exact (norm_tsum_le_tsum_norm hF).trans
    ((hF.tsum_le_tsum (s.norm_periodicWeylExpectation_summand_le f) s.weight_sum.summable).trans_eq s.weight_sum.tsum_eq)

theorem SectorSpectralTrial.continuous_periodicWeylExpectation (s : SectorSpectralTrial b v) :
    Continuous s.periodicWeylExpectation := by
  rw [continuous_iff_continuousAt]
  intro f
  have h (i : s.Index) : Continuous (fun g : CartesianCutOrbital (cartesianTerminalCube b.side.val) ↦
      (s.weight i : ℂ) * periodicSectorWeylExpectation b (formEmbedding b v (s.state i)) g) := by
    let w := (periodicOccupationBasis b.side).repr (lp.single 2 b.particles (formEmbedding b v (s.state i)))
    have hW := continuous_weylDisplacement_vector (cartesianModalExponential b.side)
      (inner_cartesianModalExponential b.side) (cartesianModalExponential_dense b.side) w
    exact continuous_const.mul (continuous_const.inner hW)
  exact tendsto_tsum_of_dominated_convergence s.weight_sum.summable
    (fun i ↦ (h i).continuousAt.tendsto)
    (Eventually.of_forall (fun g i ↦ s.norm_periodicWeylExpectation_summand_le g i))

private theorem selectedHusimiPhase_eq_im_sum {S : Finset Mode} (α : EuclideanSpace ℂ S) (z : S → ℂ) :
    selectedHusimiPhase α z =
      Complex.exp (Complex.I * (2 * (∑ j, conj (z j) * α j).im : ℝ)) := by
  rw [selectedHusimiPhase_eq, Complex.im_sum, Finset.mul_sum, Complex.ofReal_sum, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl (fun _ _ ↦ by push_cast; ring)

private theorem norm_selectedHusimiPhase_sub_le {S : Finset Mode}
    (α β : EuclideanSpace ℂ S) (z : S → ℂ) :
    ‖selectedHusimiPhase α z - selectedHusimiPhase β z‖ ≤
      2 * ‖∑ j, conj (z j) * (α - β) j‖ := by
  rw [selectedHusimiPhase_eq_im_sum, selectedHusimiPhase_eq_im_sum]
  apply (norm_exp_imaginary_sub_le _ _).trans
  rw [← mul_sub, ← Complex.sub_im, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    ← Finset.sum_sub_distrib]
  simp only [PiLp.sub_apply, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (by norm_num)

private theorem SectorSpectralTrial.norm_integral_selectedHusimiPhase_sub_le
    (s : SectorSpectralTrial b v) (hs : s.selectedHusimiWaveStationary)
    (S : Finset Mode) (α β : EuclideanSpace ℂ S) {P M : ℝ} (hP : 0 < P)
    (hM : ∀ j, ‖(α - β) j‖ ≤ M) (hZ : ∀ j : S, momentumNorm b.side j ≤ P → (α - β) j = 0) :
    ‖(∫ z, selectedHusimiPhase α z ∂s.selectedHusimiMeasure S) -
      ∫ z, selectedHusimiPhase β z ∂s.selectedHusimiMeasure S‖ ≤
      2 * Real.sqrt ((∑ j, ‖(α - β) j‖ ^ 2) + (M / P) ^ 2 * s.energy) := by
  let μ := s.selectedHusimiMeasure S
  let R (z : S → ℂ) := ∑ j, conj (z j) * (α - β) j
  have hR : MemLp R 2 μ := by
    apply memLp_finsetSum
    intro j _
    apply (memLp_two_iff_integrable_sq_norm
      (((Complex.continuous_conj.comp (continuous_apply j)).mul
        continuous_const).measurable.aestronglyMeasurable : AEStronglyMeasurable
          (fun z : S → ℂ ↦ conj (z j) * (α - β) j) μ)).mpr
    change Integrable (fun z : S → ℂ ↦ ‖conj (z j) * (α - β) j‖ ^ 2) μ
    simp_rw [norm_mul, Complex.norm_conj, mul_pow]
    exact (s.integrable_selectedHusimi_coordinate_norm_sq S j).mul_const _
  have hInt (a : EuclideanSpace ℂ S) : Integrable (selectedHusimiPhase a) μ :=
    Integrable.of_bound (continuous_selectedHusimiPhase a).aestronglyMeasurable 1
      (Eventually.of_forall (fun z ↦ (norm_selectedHusimiPhase a z).le))
  rw [← integral_sub (hInt α) (hInt β)]
  calc
    _ ≤ ∫ z, ‖selectedHusimiPhase α z - selectedHusimiPhase β z‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ z, 2 * ‖R z‖ ∂μ := integral_mono_ae ((hInt α).sub (hInt β)).norm
      ((hR.integrable (by norm_num)).norm.const_mul 2)
      (Eventually.of_forall (norm_selectedHusimiPhase_sub_le α β))
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left ((integral_norm_le_sqrt_integral_norm_sq hR).trans
        (Real.sqrt_le_sqrt (s.integral_selectedHusimi_linear_norm_sq_high_le hs S (α - β) hP hM hZ))) (by norm_num)

private theorem real_exp_neg_sub_le {a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) :
    0 ≤ Real.exp (-a) - Real.exp (-(a + d)) ∧ Real.exp (-a) - Real.exp (-(a + d)) ≤ d := by
  have h₁ : Real.exp (-(a + d)) ≤ Real.exp (-a) :=
    Real.exp_le_exp.mpr (by linarith only [hd])
  have h₂ : 0 ≤ 1 - Real.exp (-d) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hd))
  refine ⟨sub_nonneg.mpr h₁, ?_⟩
  rw [neg_add, Real.exp_add, ← mul_one_sub]
  have h₃ := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)
  have h₄ := Real.add_one_le_exp (-d)
  exact (mul_le_of_le_one_left h₂ h₃).trans (by linarith only [h₄])

/-- Compare two finite periodic probes whose difference lies above the
cutoff. The physical kinetic-energy cap enters through the exact Husimi
covariance, and the vacuum correction enters through the probe norm. -/
theorem SectorSpectralTrial.norm_periodicWeylExpectation_selected_sub_le
    (s : SectorSpectralTrial b v) (hs : s.selectedHusimiWaveStationary)
    (S : Finset Mode) (α β : EuclideanSpace ℂ S) {P M B : ℝ} (hP : 0 < P)
    (hM : ∀ j, ‖(α - β) j‖ ≤ M) (hZ : ∀ j : S, momentumNorm b.side j ≤ P → (α - β) j = 0)
    (hOrth : ⟪β, α - β⟫_ℂ = 0) (hB : ‖α‖ ^ 2 ≤ B) :
    ‖s.periodicWeylExpectation (selectedModeOrbital b.side S α) -
      s.periodicWeylExpectation (selectedModeOrbital b.side S β)‖ ≤
      Real.exp (B / 2) *
        (2 * Real.sqrt (‖α - β‖ ^ 2 + (M / P) ^ 2 * s.energy) + ‖α - β‖ ^ 2 / 2) := by
  let A := s.periodicWeylExpectation (selectedModeOrbital b.side S α)
  let D := s.periodicWeylExpectation (selectedModeOrbital b.side S β)
  let a := ‖α‖ ^ 2 / 2
  let d := ‖β‖ ^ 2 / 2
  let e := ‖α - β‖ ^ 2 / 2
  have hea : a = d + e := by
    have hNorm := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) (x := β) (y := α - β) hOrth
    rw [add_comm β (α - β), sub_add_cancel, ← pow_two, ← pow_two, ← pow_two] at hNorm
    dsimp only [a, d, e]
    linarith only [hNorm]
  have hReal (u : EuclideanSpace ℂ S) :
      Complex.exp (-⟪u, u⟫_ℂ / 2) = (Real.exp (-(‖u‖ ^ 2 / 2)) : ℂ) := by
    have hi : ⟪u, u⟫_ℂ = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
      apply Complex.ext
      · exact (norm_sq_eq_re_inner (𝕜 := ℂ) u).symm
      · exact inner_self_im (𝕜 := ℂ) u
    rw [hi, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat, neg_div]
  have hC := s.norm_integral_selectedHusimiPhase_sub_le hs S α β hP hM hZ
  rw [s.integral_selectedHusimiPhase_eq_periodicWeyl, s.integral_selectedHusimiPhase_eq_periodicWeyl,
    hReal, hReal, ← PiLp.norm_sq_eq_of_L2] at hC
  change ‖(Real.exp (-a) : ℂ) * A - (Real.exp (-d) : ℂ) * D‖ ≤ _ at hC
  have hD : ‖D‖ ≤ 1 := s.norm_periodicWeylExpectation_le _
  have hDiff := real_exp_neg_sub_le (show 0 ≤ d by dsimp only [d]; positivity)
    (show 0 ≤ e by dsimp only [e]; positivity)
  rw [← hea] at hDiff
  have hDiff' : ‖(Real.exp (-d) : ℂ) - (Real.exp (-a) : ℂ)‖ ≤ e := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg hDiff.1]
    exact hDiff.2
  have hMix : ‖(Real.exp (-a) : ℂ) * (A - D)‖ ≤
      2 * Real.sqrt (‖α - β‖ ^ 2 + (M / P) ^ 2 * s.energy) + e := by
    have heq : (Real.exp (-a) : ℂ) * (A - D) =
        ((Real.exp (-a) : ℂ) * A - (Real.exp (-d) : ℂ) * D) +
          ((Real.exp (-d) : ℂ) - (Real.exp (-a) : ℂ)) * D := by ring
    rw [heq]
    refine (norm_add_le _ _).trans (add_le_add hC ?_)
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right hDiff' (norm_nonneg _)).trans (mul_le_of_le_one_right (by dsimp only [e]; positivity) hD)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_neg] at hMix
  change ‖A - D‖ ≤ _
  refine ((inv_mul_le_iff₀ (Real.exp_pos a)).mp hMix).trans ?_
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hB (by norm_num)))
    (add_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (div_nonneg (sq_nonneg _) (by norm_num)))

/-- The orthogonal Fourier projection of the physical periodized probe
onto a finite set of normalized torus modes. -/
def selectedModeProjection (L : SideLength) (S : Finset Mode)
    (f : CartesianCutOrbital (cartesianTerminalCube L.val)) :
    CartesianCutOrbital (cartesianTerminalCube L.val) :=
  selectedModeOrbital L S (selectedModeCoordinates L S f)

private theorem tendsto_selectedModeProjection (L : SideLength)
    (f : CartesianCutOrbital (cartesianTerminalCube L.val)) :
    Tendsto (fun S : Finset Mode ↦ selectedModeProjection L S f) atTop (𝓝 f) := by
  let B := cartesianModalOrbitalBasis L
  have h := B.hasSum_repr f
  have he (S : Finset Mode) :
      selectedModeProjection L S f = ∑ k ∈ S, B.repr f k • B k := by
    rw [← Finset.sum_coe_sort S (fun k ↦ B.repr f k • B k)]
    simp only [selectedModeProjection, selectedModeOrbital, B, cartesianModalOrbitalBasis_repr]
    rfl
  exact h.congr' (Eventually.of_forall (fun S ↦ (he S).symm))

private theorem norm_selectedModeCoordinates_le (L : SideLength) (S : Finset Mode)
    (f : CartesianCutOrbital (cartesianTerminalCube L.val)) :
    ‖selectedModeCoordinates L S f‖ ≤ ‖f‖ := by
  let B := cartesianModalOrbitalBasis L
  have h := hilbertSum_hasSum_norm_sq (B.repr f)
  rw [B.repr.norm_map] at h
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  rw [PiLp.norm_sq_eq_of_L2]
  change (∑ k : S, ‖cartesianOrbitalMode L f k‖ ^ 2) ≤ _
  simp only [← cartesianModalOrbitalBasis_repr L]
  rw [Finset.sum_coe_sort S (fun k ↦ ‖B.repr f k‖ ^ 2)]
  exact sum_le_hasSum S (fun k _ ↦ sq_nonneg ‖B.repr f k‖) h

theorem cartesianOrbitalMode_selectedModeProjection_mem (L : SideLength) (S : Finset Mode)
    (f : CartesianCutOrbital (cartesianTerminalCube L.val)) (k : S) :
    cartesianOrbitalMode L (selectedModeProjection L S f) k = cartesianOrbitalMode L f k :=
  cartesianOrbitalMode_selectedModeOrbital_mem L S _ k

theorem cartesianOrbitalMode_selectedModeProjection_notMem (L : SideLength) (S : Finset Mode)
    (f : CartesianCutOrbital (cartesianTerminalCube L.val)) (k : {k : Mode // k ∉ S}) :
    cartesianOrbitalMode L (selectedModeProjection L S f) k = 0 :=
  cartesianOrbitalMode_selectedModeOrbital_notMem L S _ k

private theorem selectedModeProjection_projected (L : SideLength) {S A : Finset Mode}
    (hSA : S ⊆ A) (f : CartesianCutOrbital (cartesianTerminalCube L.val)) :
    selectedModeProjection L A (selectedModeProjection L S f) = selectedModeProjection L S f := by
  apply (cartesianModalOrbitalBasis L).repr.injective
  apply lp.ext
  funext k
  simp only [cartesianModalOrbitalBasis_repr]
  by_cases hk : k ∈ A
  · exact cartesianOrbitalMode_selectedModeProjection_mem L A _ ⟨k, hk⟩
  · rw [show cartesianOrbitalMode L (selectedModeProjection L A (selectedModeProjection L S f)) k = 0 from
      cartesianOrbitalMode_selectedModeProjection_notMem L A _ ⟨k, hk⟩,
    show cartesianOrbitalMode L (selectedModeProjection L S f) k = 0 from
      cartesianOrbitalMode_selectedModeProjection_notMem L S _ ⟨k, fun hs ↦ hk (hSA hs)⟩]

private theorem cartesianOrbitalMode_sub (L : SideLength)
    (u w : CartesianCutOrbital (cartesianTerminalCube L.val)) (k : Mode) :
    cartesianOrbitalMode L (u - w) k = cartesianOrbitalMode L u k - cartesianOrbitalMode L w k :=
  inner_sub_right _ _ _

private theorem selectedModeCoordinates_sub (L : SideLength) (S : Finset Mode)
    (u w : CartesianCutOrbital (cartesianTerminalCube L.val)) :
    selectedModeCoordinates L S (u - w) = selectedModeCoordinates L S u - selectedModeCoordinates L S w := by
  ext k
  exact cartesianOrbitalMode_sub L u w k

/-- The full physical periodic Weyl expectation can be tested on its
cutoff probe. The physical kinetic energy controls the occupation term,
and the vacuum term is the actual one-body Fourier tail. -/
theorem SectorSpectralTrial.norm_periodicWeylExpectation_lowModes_sub_le
    (s : SectorSpectralTrial b v) (hs : s.selectedHusimiWaveStationary)
    (f : CartesianCutOrbital (cartesianTerminalCube b.side.val)) {P M : ℝ} (hP : 0 < P)
    (hM₀ : 0 ≤ M) (hM : ∀ k : Mode, P < momentumNorm b.side k → ‖cartesianOrbitalMode b.side f k‖ ≤ M) :
    let f₀ := selectedModeProjection b.side (weylLowModes b.side P) f
    ‖s.periodicWeylExpectation f - s.periodicWeylExpectation f₀‖ ≤
      Real.exp (‖f‖ ^ 2 / 2) *
        (2 * Real.sqrt (‖f - f₀‖ ^ 2 + (M / P) ^ 2 * s.energy) + ‖f - f₀‖ ^ 2 / 2) := by
  let L := b.side
  let S := weylLowModes L P
  let f₀ := selectedModeProjection L S f
  let E := s.periodicWeylExpectation
  let C := Real.exp (‖f‖ ^ 2 / 2) *
    (2 * Real.sqrt (‖f - f₀‖ ^ 2 + (M / P) ^ 2 * s.energy) + ‖f - f₀‖ ^ 2 / 2)
  change ‖E f - E f₀‖ ≤ C
  have hT := s.continuous_periodicWeylExpectation.continuousAt.tendsto.comp (tendsto_selectedModeProjection L f)
  have hNorm : Tendsto (fun A : Finset Mode ↦ ‖E (selectedModeProjection L A f) - E f₀‖)
      atTop (𝓝 ‖E f - E f₀‖) := (hT.sub tendsto_const_nhds).norm
  apply le_of_tendsto hNorm
  filter_upwards [eventually_ge_atTop S] with A hSA
  let α := selectedModeCoordinates L A f
  let β := selectedModeCoordinates L A f₀
  have hβ : selectedModeOrbital L A β = f₀ := selectedModeProjection_projected L hSA f
  have hδ (k : A) : (α - β) k = cartesianOrbitalMode L (f - f₀) k :=
    (cartesianOrbitalMode_sub L f f₀ k).symm
  have hZ (k : A) (hk : momentumNorm L k ≤ P) : (α - β) k = 0 := by
    rw [hδ, cartesianOrbitalMode_sub]
    have hS : (k : Mode) ∈ S := (mem_weylLowModes L P k).mpr hk
    rw [show cartesianOrbitalMode L f₀ k = _ from
      cartesianOrbitalMode_selectedModeProjection_mem L S f ⟨k, hS⟩, sub_self]
  have hOutside (k : A) (hk : P < momentumNorm L k) : β k = 0 :=
    cartesianOrbitalMode_selectedModeProjection_notMem L S f
      ⟨k, fun hS ↦ (not_le_of_gt hk) ((mem_weylLowModes L P k).mp hS)⟩
  have hM' (k : A) : ‖(α - β) k‖ ≤ M := by
    rcases le_or_gt (momentumNorm L k) P with hk | hk
    · rw [hZ k hk, norm_zero]
      exact hM₀
    · rw [hδ, cartesianOrbitalMode_sub, show cartesianOrbitalMode L f₀ k = β k from rfl,
        hOutside k hk, sub_zero]
      exact hM k hk
  have hOrth : ⟪β, α - β⟫_ℂ = 0 := by
    rw [PiLp.inner_apply]
    refine Finset.sum_eq_zero (fun k _ ↦ ?_)
    rcases le_or_gt (momentumNorm L k) P with hk | hk
    · rw [hZ k hk, inner_zero_right]
    · rw [hOutside k hk, inner_zero_left]
  have hB : ‖α‖ ^ 2 ≤ ‖f‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_selectedModeCoordinates_le L A f) 2
  have hδNorm : ‖α - β‖ ^ 2 ≤ ‖f - f₀‖ ^ 2 := by
    change ‖selectedModeCoordinates L A f - selectedModeCoordinates L A f₀‖ ^ 2 ≤ _
    rw [← selectedModeCoordinates_sub]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_selectedModeCoordinates_le L A (f - f₀)) 2
  have h := s.norm_periodicWeylExpectation_selected_sub_le hs A α β hP hM' hZ hOrth hB
  rw [hβ] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _))
  refine add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num))
    (div_le_div_of_nonneg_right hδNorm (by norm_num))
  exact add_le_add hδNorm le_rfl

end
end BoseEinstein
