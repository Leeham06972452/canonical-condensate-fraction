import BoseEinstein.SharpScatteringCartesianCoherentLimit
import BoseEinstein.SharpScatteringAnnularLimit
import BoseEinstein.LocalEquilibriumTranslatedAmplitude

/-!
# The Cartesian shell integral of a stationary continuous field
-/

namespace BoseEinstein

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace Topology
open private cartesianCutVolume from BoseEinstein.CanonicalTerminalCoherentProjection

noncomputable section

private abbrev scatteringCartesianEquiv : Position ≃ᵐ (Fin 3 → ℝ) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toHomeomorph.toMeasurableEquiv

private theorem scatteringCartesianEquiv_measurePreserving :
    MeasurePreserving scatteringCartesianEquiv volume volume := PiLp.volume_preserving_ofLp (Fin 3)

/-- The shell support and the entire excluded ball fit inside the enlarged
Cartesian cut whenever the center is inside the partner window. -/
theorem annularScatteringCutCube_mem_of_displacement {l : ℝ} (hl : 0 < l) {x y : Fin 3 → ℝ}
    (hy : y ∈ annularScatteringPartnerCube l) (hxy : positionDisplacementNorm (x - y) ≤ 2 * l) :
    x ∈ annularScatteringCutCube l := by
  let p : Position := WithLp.toLp 2 (x - y)
  have hp : ‖p‖ ≤ 2 * l := (positionNorm_eq_displacement p).trans_le hxy
  intro d hd
  have hy' := hy d hd
  have h := abs_le.mp ((abs_position_apply_le_norm p d).trans hp)
  change 3 * l ≤ y d ∧ y d < 3 * l + 1 at hy'
  change -(2 * l) ≤ x d - y d ∧ x d - y d ≤ 2 * l at h
  simp only [mem_Ico, Pi.zero_apply, zero_add]
  exact ⟨by linarith only [hl, hy'.1, h.1], by linarith only [hl, hy'.2, h.2]⟩

/-- The Cartesian row is precisely the translated spatial shell law. -/
theorem coherentShellAverage_annularCartesianKernel_eq {l : ℝ} (hl : 0 < l)
    (ψ : ContinuousMap Position ℂ) {y : Fin 3 → ℝ} (hy : y ∈ annularScatteringPartnerCube l) :
    coherentShellAverage (cartesianCutVolume (annularScatteringCutCube l)) (annularScatteringCartesianKernel l)
      (fun x ↦ ψ (WithLp.toLp 2 x)) y =
      ∫ x, ψ x ∂(scatteringShellLaw (scatteringAnnulusRadiusMeasure (l / 2) (3 * l / 4))).map
        (fun x ↦ x + WithLp.toLp 2 y) := by
  let ν := scatteringShellLaw (scatteringAnnulusRadiusMeasure (l / 2) (3 * l / 4))
  let p : Position := WithLp.toLp 2 y
  let K := annularScatteringCartesianKernel l
  let F (x : Fin 3 → ℝ) := conj (K (x, y)) * ψ (WithLp.toLp 2 x)
  have hOut (x : Fin 3 → ℝ) (hx : x ∉ annularScatteringCutCube l) : F x = 0 := by
    have hDist := lt_of_not_ge (fun h ↦ hx (annularScatteringCutCube_mem_of_displacement hl hy h))
    have hp : WithLp.toLp 2 (x - y) ∉ ball (0 : Position) l := by
      rw [mem_ball, dist_zero_right, positionNorm_eq_displacement, not_lt]
      linarith only [hDist, hl.le]
    have hK := sharpScatteringAnnulusDensity_zero hl _ hp
    unfold F K annularScatteringCartesianKernel
    rw [hK]
    simp
  change (∫ x in annularScatteringCutCube l, F x) = ∫ x, ψ x ∂ν.map (fun x ↦ x + p)
  have hAdd : Measurable (fun x : Position ↦ x + p) := measurable_id.add_const p
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hOut, ← integral_add_right_eq_self F y,
    integral_map hAdd.aemeasurable ψ.continuous.measurable.aestronglyMeasurable]
  have hF (x : Fin 3 → ℝ) : F (x + y) = (sharpScatteringAnnulusDensity l (WithLp.toLp 2 x) : ℝ) •
      ψ (WithLp.toLp 2 x + p) := by
    simp [F, K, p, annularScatteringCartesianKernel, Complex.real_smul]
  simp_rw [hF]
  let H (x : Position) := (sharpScatteringAnnulusDensity l x : ℝ) • ψ (x + p)
  change (∫ x, H (scatteringCartesianEquiv.symm x)) = ∫ x, ψ (x + p) ∂ν
  rw [(scatteringCartesianEquiv_measurePreserving.symm scatteringCartesianEquiv).integral_comp' H,
    show ν = volume.withDensity (fun x ↦ (sharpScatteringAnnulusDensity l x : ℝ≥0∞)) from
      (sharpScatteringAnnulus_data hl).2.1,
    integral_withDensity_eq_integral_smul (measurable_sharpScatteringAnnulusDensity l)]
  simp only [H, NNReal.smul_def]

/-- The Cartesian isolation test integrates the full Euclidean exclusion
ball around each selected partner. -/
theorem annularCartesianExclusion_integral_eq {l : ℝ} (hl : 0 < l)
    (ψ : ContinuousMap Position ℂ) {y : Fin 3 → ℝ} (hy : y ∈ annularScatteringPartnerCube l) :
    (∫ x in Prod.mk y ⁻¹' annularScatteringCartesianExclusion l, ‖ψ (WithLp.toLp 2 x)‖ ^ 2
      ∂cartesianCutVolume (annularScatteringCutCube l)) =
      ∫ x in closedBall (WithLp.toLp 2 y : Position) (2 * l), ‖ψ x‖ ^ 2 := by
  let H := Prod.mk y ⁻¹' annularScatteringCartesianExclusion l
  have hH : MeasurableSet H := (measurableSet_annularScatteringCartesianExclusion l).preimage measurable_prodMk_left
  have hSub : H ⊆ annularScatteringCutCube l := by
    intro x hx
    have hx' : positionDisplacementNorm (y - x) ≤ 2 * l := hx
    have hEq : positionDisplacementNorm (y - x) = positionDisplacementNorm (x - y) := by
      rw [← positionNorm_eq_displacement (WithLp.toLp 2 (y - x)),
        ← positionNorm_eq_displacement (WithLp.toLp 2 (x - y))]
      exact norm_sub_rev (WithLp.toLp 2 y : Position) (WithLp.toLp 2 x)
    exact annularScatteringCutCube_mem_of_displacement hl hy (hEq ▸ hx')
  change (∫ x, ‖ψ (WithLp.toLp 2 x)‖ ^ 2 ∂((volume : Measure (Fin 3 → ℝ)).restrict
    (annularScatteringCutCube l)).restrict H) = _
  rw [Measure.restrict_restrict hH, inter_eq_left.2 hSub]
  have hPre : scatteringCartesianEquiv ⁻¹' H = closedBall (WithLp.toLp 2 y : Position) (2 * l) := by
    ext z
    change positionDisplacementNorm (y - WithLp.ofLp z) ≤ 2 * l ↔ dist z (WithLp.toLp 2 y : Position) ≤ 2 * l
    rw [← positionNorm_eq_displacement (WithLp.toLp 2 (y - WithLp.ofLp z)), dist_eq_norm]
    rw [show (WithLp.toLp 2 (y - WithLp.ofLp z) : Position) = WithLp.toLp 2 y - z from rfl, norm_sub_rev]
  have hP := scatteringCartesianEquiv_measurePreserving.restrict_preimage hH
  rw [hPre] at hP
  exact (hP.integral_comp scatteringCartesianEquiv.measurableEmbedding
    (fun x ↦ ‖ψ (WithLp.toLp 2 x)‖ ^ 2)).symm

theorem measurable_cartesianContinuousField :
    Measurable (fun p : ContinuousMap Position ℂ × (Fin 3 → ℝ) ↦ p.1 (WithLp.toLp 2 p.2)) := by
  have h : Continuous (fun p : ContinuousMap Position ℂ × (Fin 3 → ℝ) ↦
      p.1 ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm p.2)) := by fun_prop
  exact h.measurable

theorem integrable_annularCartesianContinuousField (l : ℝ) (ψ : ContinuousMap Position ℂ) :
    Integrable (fun x ↦ ‖ψ (WithLp.toLp 2 x)‖ ^ 2) (cartesianCutVolume (annularScatteringCutCube l)) := by
  have h : Continuous (fun x : Fin 3 → ℝ ↦ ψ (WithLp.toLp 2 x)) :=
    ψ.continuous.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.continuous
  exact ((h.norm.pow 2).continuousOn.integrableOn_compact (isCompact_localClosedCube 0 (1 + 6 * l))).mono_set
    (localHalfOpenCube_subset_closedCube 0 (1 + 6 * l))

/-- The coherent-state mixture obtained by restricting each continuous
field to the common Cartesian cut. -/
def annularContinuousFieldCoherentMixture (l : ℝ) (ρ : Measure (ContinuousMap Position ℂ)) :
    LocalExpectation (CartesianCutFock (annularScatteringCutCube l)) :=
  ∫ a, vectorExpectation (cartesianCoherentFockVector
    (measurable_cartesianContinuousField.comp measurable_prodMk_left)
    (integrable_annularCartesianContinuousField l a)) ∂ρ

set_option maxHeartbeats 3500000 in
/-- In a stationary continuous-field mixture, the coherent lower bound
from the actual Cartesian truncations is the expected origin term. -/
theorem centeredShellIntegral_le_liminf_of_cartesianTruncations {I : Type*} {filt : Filter I} [NeBot filt]
    (ρ : Measure (ContinuousMap Position ℂ)) [IsFiniteMeasure ρ]
    (hStationary : ∀ y, ρ.map (recenterContinuousField y) = ρ) {l : ℝ} (hl : 0 < l)
    {s : I → LocalExpectation (CartesianCutFock (annularScatteringCutCube l))} (G : I → ℝ≥0∞)
    (hG : ∀ N, ∀ᶠ i in filt, ENNReal.ofReal (s i (annularScatteringCartesianTruncation hl N)).re ≤ G i)
    (hs : Tendsto s filt (𝓝 (annularContinuousFieldCoherentMixture l ρ))) :
    (∫⁻ ψ : ContinuousMap Position ℂ, coherentIsolationWeight
      (scatteringShellLaw (scatteringAnnulusRadiusMeasure (l / 2) (3 * l / 4))) l ψ ∂ρ) ≤ liminf G filt := by
  let φ (ψ : ContinuousMap Position ℂ) (x : Fin 3 → ℝ) := ψ (WithLp.toLp 2 x)
  have hφ := measurable_cartesianContinuousField
  have h₂ := integrable_annularCartesianContinuousField l
  let ν := scatteringShellLaw (scatteringAnnulusRadiusMeasure (l / 2) (3 * l / 4))
  let hProb : IsProbabilityMeasure (scatteringAnnulusRadiusMeasure (l / 2) (3 * l / 4)) :=
    (sharpScatteringAnnulus_data hl).1
  let hν : IsProbabilityMeasure ν := inferInstanceAs
    (IsProbabilityMeasure (scatteringShellLaw (scatteringAnnulusRadiusMeasure (l / 2) (3 * l / 4))))
  let P := annularScatteringPartnerCube l
  let P' := scatteringCartesianEquiv ⁻¹' P
  let Q := annularScatteringCutCube l
  let μ := cartesianCutVolume Q
  have hP : MeasurableSet P := measurableSet_localHalfOpenCube _ _
  have hSub : P ⊆ Q := by
    intro y hy
    apply annularScatteringCutCube_mem_of_displacement hl hy (x := y)
    have h := positionNorm_eq_displacement (WithLp.toLp 2 (0 : Fin 3 → ℝ))
    rw [sub_self, ← h, WithLp.toLp_zero, norm_zero]
    positivity
  have hM := scatteringCartesianEquiv_measurePreserving.restrict_preimage hP
  have hPone : (volume : Measure Position) P' = 1 := by
    have hp := congrArg (fun η : Measure (Fin 3 → ℝ) ↦ η univ) hM.map_eq
    rw [Measure.map_apply hM.measurable MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ,
      Measure.restrict_apply_univ] at hp
    change (volume : Measure Position) P' = 1
    rw [hp]
    change (volume : Measure (Fin 3 → ℝ)) (localHalfOpenCube (fun _ ↦ 3 * l) 1) = 1
    rw [← Measure.restrict_apply_univ, restrict_localHalfOpenCube_eq, Measure.restrict_apply_univ,
      volume_localClosedCube _ zero_le_one, one_pow, ENNReal.ofReal_one]
  have hB := coherentCartesianShellIntegral_le_liminf_of_truncations ρ hl φ hφ h₂ hs G hG
  have hField (ψ : ContinuousMap Position ℂ) :
      (∫⁻ y in P, ENNReal.ofReal (‖φ ψ y‖ ^ 2) *
        ENNReal.ofReal (‖coherentShellAverage μ (annularScatteringCartesianKernel l) (φ ψ) y‖ ^ 2) *
        ENNReal.ofReal (Real.exp (-(∫ x in Prod.mk y ⁻¹' annularScatteringCartesianExclusion l,
          ‖φ ψ x‖ ^ 2 ∂μ))) ∂μ) = ∫⁻ x in P', coherentIsolationWeightAt ν l ψ x := by
    rw [show μ.restrict P = (volume : Measure (Fin 3 → ℝ)).restrict P by
      change ((volume : Measure (Fin 3 → ℝ)).restrict Q).restrict P = _
      rw [Measure.restrict_restrict hP, inter_eq_left.2 hSub]]
    have hPair : Measurable (fun y : Fin 3 → ℝ ↦ (ψ, scatteringCartesianEquiv.symm y)) :=
      measurable_const.prodMk scatteringCartesianEquiv.symm.measurable
    have hMeas := (measurable_coherentIsolationWeightAt ν l).comp hPair
    calc
      _ = ∫⁻ y in P, coherentIsolationWeightAt ν l ψ (WithLp.toLp 2 y) := by
        refine setLIntegral_congr_fun hP (fun y hy ↦ ?_)
        change ENNReal.ofReal (‖ψ (WithLp.toLp 2 y)‖ ^ 2) * _ * _ = _
        rw [coherentShellAverage_annularCartesianKernel_eq hl ψ hy, annularCartesianExclusion_integral_eq hl ψ hy,
          coherentIsolationWeightAt, ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (sq_nonneg _)),
          ENNReal.ofReal_mul (sq_nonneg _)]
      _ = _ := by
        change Measurable (fun y : Fin 3 → ℝ ↦ coherentIsolationWeightAt ν l ψ (WithLp.toLp 2 y)) at hMeas
        rw [← hM.lintegral_comp hMeas]
        change (∫⁻ x in P', coherentIsolationWeightAt ν l ψ (scatteringCartesianEquiv.symm (scatteringCartesianEquiv x))) = _
        simp only [MeasurableEquiv.symm_apply_apply]
  change (∫⁻ ψ, ∫⁻ y in P, ENNReal.ofReal (‖φ ψ y‖ ^ 2) *
      ENNReal.ofReal (‖coherentShellAverage μ (annularScatteringCartesianKernel l) (φ ψ) y‖ ^ 2) *
      ENNReal.ofReal (Real.exp (-(∫ x in Prod.mk y ⁻¹' annularScatteringCartesianExclusion l,
        ‖φ ψ x‖ ^ 2 ∂μ))) ∂μ ∂ρ) ≤ liminf G filt at hB
  simp_rw [hField, lintegral_coherentIsolationWeightAt_eq_volume_mul ρ ν l P' hStationary, hPone, one_mul] at hB
  exact hB

/-- Apply the two limits in order. At every fixed radius the local Fock
cutoffs pass to their stationary coherent mixture. Only after taking the
dilute limit does the shell shrink to the field value at the origin. -/
theorem quarticExpectation_le_of_cartesianScatteringLimits {I : Type*} {filt : Filter I} [NeBot filt]
    (ρ : Measure (ContinuousMap Position ℂ)) [IsFiniteMeasure ρ]
    (hStationary : ∀ y, ρ.map (recenterContinuousField y) = ρ)
    (l : ℕ → ℝ) (hl : ∀ j, 0 < l j) (hlLim : Tendsto l atTop (𝓝 0))
    (u E : I → ℝ) (hu : Tendsto u filt (𝓝 0)) {κ F C : ℝ}
    (hκ : 0 < κ) (hF : 0 ≤ F) (hE : Tendsto E filt (𝓝 F))
    (s : ∀ j, I → LocalExpectation (CartesianCutFock (annularScatteringCutCube (l j))))
    (hs : ∀ j, Tendsto (s j) filt (𝓝 (annularContinuousFieldCoherentMixture (l j) ρ)))
    (A : ℕ → I → ℝ)
    (hCut : ∀ j N, ∀ᶠ i in filt,
      ENNReal.ofReal (s j i (annularScatteringCartesianTruncation (hl j) N)).re ≤ ENNReal.ofReal (A j i))
    (hLower : ∀ j, ∀ᶠ i in filt,
      κ * A j i - C * (l j + (u i) ^ 2 / (l j) ^ 3 + (u i) ^ (3 / 16 : ℝ)) ≤ E i) :
    Integrable (fun ψ : ContinuousMap Position ℂ ↦ ‖ψ 0‖ ^ 4) ρ ∧
      κ * (∫ ψ : ContinuousMap Position ℂ, ‖ψ 0‖ ^ 4 ∂ρ) ≤ F := by
  let R (j : ℕ) := scatteringAnnulusRadiusMeasure (l j / 2) (3 * l j / 4)
  let ν (j : ℕ) := scatteringShellLaw (R j)
  let hR (j : ℕ) : IsProbabilityMeasure (R j) := (sharpScatteringAnnulus_data (hl j)).1
  let hν (j : ℕ) : IsProbabilityMeasure (ν j) := inferInstanceAs (IsProbabilityMeasure (scatteringShellLaw (R j)))
  have hνSupport (j : ℕ) : ∀ᵐ x ∂ν j, x ∈ closedBall (0 : Position) (l j) := by
    rw [show ν j = volume.withDensity (fun x ↦ (sharpScatteringAnnulusDensity (l j) x : ℝ≥0∞)) from
      (sharpScatteringAnnulus_data (hl j)).2.1]
    apply (ae_withDensity_iff (measurable_sharpScatteringAnnulusDensity (l j)).coe_nnreal_ennreal).2
    refine Eventually.of_forall fun x hx ↦ ?_
    apply ball_subset_closedBall
    by_contra h
    exact hx (by rw [sharpScatteringAnnulusDensity_zero (hl j) x h, ENNReal.coe_zero])
  have hMeas : Measurable (fun p : ContinuousMap Position ℂ × Position ↦ p.1 p.2) := by
    have h : Continuous (fun p : ContinuousMap Position ℂ × Position ↦ p.1 p.2) := by fun_prop
    exact h.measurable
  have hPow : Tendsto (fun i ↦ (u i) ^ (3 / 16 : ℝ)) filt (𝓝 0) := by
    have h := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3 / 16)).continuousAt (x := (0 : ℝ))
    simpa only [Function.comp_def, Real.zero_rpow (by norm_num : (3 / 16 : ℝ) ≠ 0)] using h.tendsto.comp hu
  refine quarticExpectation_le_of_coherentAnnularBounds ρ (fun ψ x ↦ ψ x) hlLim hνSupport (C := C)
    (Eventually.of_forall fun ψ ↦ ψ.continuous) hMeas hκ hF ?_
  intro j
  have hδ : Tendsto (fun i ↦ C * (l j + (u i) ^ 2 / (l j) ^ 3 + (u i) ^ (3 / 16 : ℝ)))
      filt (𝓝 (C * l j)) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, add_zero] using
      ((tendsto_const_nhds.add ((hu.pow 2).div_const ((l j) ^ 3))).add hPow).const_mul C
  have hA := centeredShellIntegral_le_liminf_of_cartesianTruncations ρ hStationary (hl j)
    (fun i ↦ ENNReal.ofReal (A j i)) (hCut j) (hs j)
  exact coherentIsolationWeight_le_of_energy_limit ρ (fun ψ x ↦ ψ x) (ν j) (l j) (C := C) hκ
    (A j) E _ hA hE hδ (hLower j)

end
end BoseEinstein
