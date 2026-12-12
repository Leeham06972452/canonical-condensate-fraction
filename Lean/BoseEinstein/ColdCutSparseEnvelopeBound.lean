import BoseEinstein.ColdCutPhysicalSparseBound
import BoseEinstein.SparseTorusSmoothEnvelope
import BoseEinstein.SparseFieldTimeCutBound

/-! # Transferring the tilted cut bound to the distance envelope -/

namespace BoseEinstein

open Filter MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

private theorem staticFieldHalfOccupation_mono_bounded (b : Box) {f g : Torus b.side → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hf₀ : ∀ x, 0 ≤ f x) (hfg : ∀ x, f x ≤ g x)
    {C : ℝ} (hgC : ∀ x, g x ≤ C) (ω : ConfigurationPath b.particles b.side) :
    staticFieldHalfOccupation b f ω ≤ staticFieldHalfOccupation b g ω := by
  have hI (F : Torus b.side → ℝ) (hF : Measurable F) (h₀ : ∀ x, 0 ≤ F x) (hC : ∀ x, F x ≤ C) :
      Integrable (fun u : Time ↦ ∑ i : Fin b.particles, F (ω u i)) := by
    have hm : Measurable (fun u : Time ↦ ∑ i : Fin b.particles, F (ω u i)) :=
      Finset.measurable_fun_sum _ (fun i _ ↦ hF.comp ((measurable_pi_apply i).comp ω.continuous.measurable))
    apply (integrable_const ((b.particles : ℝ) * C)).mono' hm.aestronglyMeasurable
    apply Eventually.of_forall
    intro u
    rw [Real.norm_of_nonneg (Finset.sum_nonneg (fun i _ ↦ h₀ (ω u i)))]
    calc
      _ ≤ ∑ _ : Fin b.particles, C := Finset.sum_le_sum fun i _ ↦ hC (ω u i)
      _ = _ := by simp
  exact integral_mono (hI f hf hf₀ (fun x ↦ (hfg x).trans (hgC x)))
    (hI g hg (fun x ↦ (hf₀ x).trans (hfg x)) hgC) (fun _ ↦ Finset.sum_le_sum fun i _ ↦ hfg _)

/-- Increasing the nonnegative attractive profile increases every canonical sector weight and
therefore their maximum. -/
theorem staticFieldMaxSectorRatio_mono_attractive (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T)
    (hZj : ∀ j ≤ b.particles, 0 < interactionPartitionFunction (b.withParticles j) v T)
    {f g : Torus b.side → ℝ} (hf : Measurable f) (hg : Measurable g) (hf₀ : ∀ x, 0 ≤ f x)
    (hfg : ∀ x, f x ≤ g x) {C : ℝ} (hgC : ∀ x, g x ≤ C)
    {s : ℝ} (hs : 0 ≤ s) (μ : ℝ) :
    staticFieldMaxSectorRatio b v T f s μ ≤ staticFieldMaxSectorRatio b v T g s μ := by
  obtain ⟨j, hj⟩ := exists_staticFieldActiveSector b v T f s μ
  rw [hj]
  apply le_trans _ (staticFieldSectorRatio_le_max b v T g s μ j)
  let B := b.withParticles j.val
  have hOcc (p : CanonicalLoopSample B) : canonicalStaticFieldOccupation B T f p ≤ canonicalStaticFieldOccupation B T g p := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact add_le_add (staticFieldHalfOccupation_mono_bounded B hf hg hf₀ hfg hgC _)
      (staticFieldHalfOccupation_mono_bounded B hf hg hf₀ hfg hgC _)
  have hMass : canonicalStaticFieldLoopMeasure B v T f s univ ≤ canonicalStaticFieldLoopMeasure B v T g s univ := by
    simp only [canonicalStaticFieldLoopMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    apply lintegral_mono
    intro p
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (hOcc p) (div_nonneg hs T.property.le)))
  have hFin : canonicalStaticFieldLoopMeasure B v T g s univ ≠ ∞ := by
    rw [canonicalStaticFieldLoopMeasure_univ B v T hg (fun x ↦ by
      rw [abs_of_nonneg ((hf₀ x).trans (hfg x))]
      exact hgC x) (hZj j.val (Nat.le_of_lt_succ j.isLt)) s]
    exact ENNReal.ofReal_ne_top
  unfold staticFieldSectorRatio
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hFin hMass)
    (Real.exp_nonneg _)) hZ.le

set_option maxHeartbeats 2200000 in
/-- A sparse attractive-pressure cap at the enlarged scale gives the positive canonical cut
moment for the original distance envelope. -/
theorem canonicalHardSphereCut_sparseEnvelope_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (b : Box) (a : {a : ℝ // 0 < a}) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b (.hardSphere a) T)
    (hZj : ∀ j ≤ b.particles, 0 < interactionPartitionFunction (b.withParticles j) (.hardSphere a) T)
    (μ : ℝ) (hSupport : ∀ j ≤ b.particles,
      canonicalFreeEnergy b (.hardSphere a) T - μ * ((b.particles : ℝ) - j) ≤
        canonicalFreeEnergy (b.withParticles j) (.hardSphere a) T)
    (z : ι → Torus b.side) {r C ε t mass : ℝ} (hr : 0 < r) (hC : 0 < C) (hε : 0 < ε) (ht : 0 ≤ t)
    (hBroad : ∀ x, sparseTorusEnvelopeReal b.side ((Real.pi / 2) * r) z x ≤ C / Real.exp 1)
    (hSmall : Real.exp 1 * (Real.pi / 2) ^ 2 / ε * (T.val * t * r ^ 2 + (3 * C / 4) * t ^ 2) ≤ 1 / 2)
    (hPressure : let R := (Real.pi / 2) * r
      T.val * Real.log (staticFieldMaxSectorRatio b (.hardSphere a) T
        (fun x ↦ (ε / R ^ 2) * sparseTorusEnvelopeReal b.side R z x) 1 μ) ≤ ε / R ^ 2 * mass)
    {j : ℕ} (hj : j ≤ b.particles) :
    ENNReal.ofReal (coldCutSectorFugacityRatio b (.hardSphere a) T μ j) *
      (∫⁻ X, ENNReal.ofReal (Real.exp (t * cutFieldSum (b.withParticles j)
        (sparseTorusEnvelopeReal b.side r z) X)) ∂canonicalCutLaw (b.withParticles j) (.hardSphere a) T) ≤
        ENNReal.ofReal (Real.exp (2 * Real.exp 1 * t * mass)) := by
  let L := b.side
  let B := b.withParticles j
  let v := Interaction.hardSphere a
  let R := (Real.pi / 2) * r
  let η := sparseSmoothEnvelopeCutoff L r z C
  let δ := ε * C / (Real.exp 1 * (Real.pi / 2) ^ 2)
  let K := 3 / (4 * r ^ 2)
  let τ := C * t
  let M := Real.exp 1 / C * mass
  let f (x : Torus L) := δ / r ^ 2 * η x ^ 2
  let g (x : Torus L) := ε / R ^ 2 * sparseTorusEnvelopeReal L R z x
  have hδ : 0 < δ := div_pos (mul_pos hε hC) (mul_pos (Real.exp_pos _) (sq_pos_of_pos Real.pi_div_two_pos))
  have hCap (x : Torus L) : sparseSmoothEnvelope L r z x ≤ C := by
    refine (sparseSmoothEnvelope_bounds L hr z x).2.trans ?_
    have h := mul_le_mul_of_nonneg_left (hBroad x) (Real.exp_nonneg 1)
    have hCancel : Real.exp 1 * (C / Real.exp 1) = C := by field_simp
    rwa [hCancel] at h
  have hm : Measurable η := (continuous_sparseSmoothEnvelopeCutoff L r z C).measurable
  have hη := contDiff_sparseSmoothEnvelopeCutoff L hr z hC
  have hRange := sparseSmoothEnvelopeCutoff_mem_Icc L r z hC hCap
  have hDer := sum_coldProbePartial_sparseSmoothEnvelopeCutoff_sq_le L hr z hC hCap
  have hEtaSq (x : Torus L) : η x ^ 2 = sparseSmoothEnvelope L r z x / C :=
    sparseSmoothEnvelopeCutoff_sq L r z hC.le x
  have hScale : δ / r ^ 2 * (Real.exp 1 / C) = ε / R ^ 2 := by
    dsimp only [δ, R]
    field_simp [hC.ne', hr.ne', Real.pi_ne_zero, Real.exp_ne_zero]
  have hfg (x : Torus L) : f x ≤ g x := by
    change δ / r ^ 2 * η x ^ 2 ≤ ε / R ^ 2 * sparseTorusEnvelopeReal L R z x
    rw [hEtaSq, ← hScale]
    calc
      _ ≤ δ / r ^ 2 * ((Real.exp 1 * sparseTorusEnvelopeReal L R z x) / C) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (sparseSmoothEnvelope_bounds L hr z x).2 hC.le) (div_nonneg hδ.le (sq_nonneg r))
      _ = _ := by ring
  have hf : Measurable f := (hm.pow_const 2).const_mul _
  have hGEnv : Measurable (sparseTorusEnvelopeReal L R z) := Finset.measurable_fun_sum _ fun i _ ↦
    ((measurable_torusDistance_at L (z i)).neg.div_const R).exp
  have hg : Measurable g := hGEnv.const_mul _
  have hf₀ (x : Torus L) : 0 ≤ f x := mul_nonneg (div_nonneg hδ.le (sq_nonneg r)) (sq_nonneg _)
  have hgC (x : Torus L) : g x ≤ (ε / R ^ 2) * (C / Real.exp 1) :=
    mul_le_mul_of_nonneg_left (hBroad x) (div_nonneg hε.le (sq_nonneg _))
  have hP₀ := staticFieldMaxSectorRatio_pos b v T hf (fun x ↦ by
    rw [abs_of_nonneg (hf₀ x)]
    exact (hfg x).trans (hgC x)) 1 μ hZ
  have hP := staticFieldMaxSectorRatio_mono_attractive b v T hZ hZj hf hg hf₀ hfg hgC (by norm_num : 0 ≤ (1 : ℝ)) μ
  have hPressure' : T.val * Real.log (staticFieldMaxSectorRatio b v T f 1 μ) ≤ δ / r ^ 2 * M := by
    have hCompare := (mul_le_mul_of_nonneg_left (Real.log_le_log hP₀ hP) T.property.le).trans hPressure
    change _ ≤ δ / r ^ 2 * (Real.exp 1 / C * mass)
    rw [← mul_assoc, hScale]
    exact hCompare
  have hK₀ : 0 ≤ K := by dsimp [K]; positivity
  have hτ : 0 ≤ τ := mul_nonneg hC.le ht
  have hSmall' : r ^ 2 / δ * (T.val * τ + τ ^ 2 * K) ≤ 1 / 2 := by
    convert hSmall using 1
    dsimp only [δ, τ, K]
    field_simp [hε.ne', hC.ne', hr.ne', Real.pi_ne_zero, Real.exp_ne_zero]
  have hSmooth := canonicalHardSphereCut_shiftedExp_le_sparsePressure b a T hZ hZj μ hSupport hm hη
    hRange hK₀ hDer hδ hr hτ hSmall' hPressure' hj
  have hX (X : Configuration B) :
      t * cutFieldSum B (sparseTorusEnvelopeReal L r z) X ≤
        τ * cutFieldSum B (fun x ↦ η x ^ 2) X := by
    change t * (∑ i : Fin B.particles, sparseTorusEnvelopeReal L r z (X i)) ≤
      τ * (∑ i : Fin B.particles, η (X i) ^ 2)
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [hEtaSq]
    calc
      _ ≤ t * sparseSmoothEnvelope L r z (X i) :=
        mul_le_mul_of_nonneg_left (sparseSmoothEnvelope_bounds L hr z (X i)).1 ht
      _ = _ := by dsimp only [τ]; field_simp [hC.ne']
  refine (mul_le_mul' le_rfl (lintegral_mono fun X ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (hX X)))).trans ?_
  change _ ≤ ENNReal.ofReal (Real.exp (2 * Real.exp 1 * t * mass))
  refine hSmooth.trans_eq ?_
  congr 2
  dsimp only [τ, M]
  field_simp [hC.ne']

/-- The small parameter in the envelope cut estimate is on the manuscript's time/space scale. -/
theorem sparseEnvelopeCutCost_le_half (T : Temperature) {r C ε t c : ℝ}
    (hr : 0 < r) (hC : 0 ≤ C) (hε : 0 < ε) (ht : 0 ≤ t) (hc : 0 ≤ c)
    (hCoeff : Real.exp 1 * (Real.pi / 2) ^ 2 / ε * (c + (3 * C / 4) * c ^ 2) ≤ 1 / 2)
    (hTime : t ≤ c * min 1 (T.val⁻¹ / r ^ 2)) :
    Real.exp 1 * (Real.pi / 2) ^ 2 / ε * (T.val * t * r ^ 2 + (3 * C / 4) * t ^ 2) ≤ 1 / 2 := by
  have h := timeCutCost_le_half ht (inv_pos.mpr T.property) hr
    (show 0 ≤ 3 * C / 4 by positivity) (show 0 ≤ Real.exp 1 * (Real.pi / 2) ^ 2 / ε by positivity) hc hCoeff hTime
  convert h using 1
  rw [div_inv_eq_mul]
  field_simp [hr.ne']

/-- The cut coefficient has a positive allowed constant depending only on the envelope cap
and the static field strength. -/
theorem exists_sparseEnvelopeCutSmallness {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ (Real.exp 1 * (Real.pi / 2) ^ 2 / ε) * (c + (3 * C / 4) * c ^ 2) ≤ 1 / 2 := by
  let A := Real.exp 1 * (Real.pi / 2) ^ 2 / ε
  let B := 3 * C / 4
  let D := 4 * (1 + A) * (1 + B)
  let c := D⁻¹
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hD₀ : 0 < D := by dsimp only [D]; positivity
  have hD₁ : 1 ≤ D := by
    dsimp only [D]
    nlinarith [mul_nonneg hA hB]
  have hc : 0 < c := inv_pos.mpr hD₀
  have hc₁ : c ≤ 1 := inv_le_one_of_one_le₀ hD₁
  have hSq : c ^ 2 ≤ c := by nlinarith only [mul_nonneg hc.le (sub_nonneg.mpr hc₁)]
  refine ⟨c, hc, ?_⟩
  change A * (c + B * c ^ 2) ≤ 1 / 2
  calc
    _ ≤ A * (c + B * c) := mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left hSq hB) c) hA
    _ = A * (1 + B) / D := by dsimp only [c]; ring
    _ ≤ 1 / 4 := by
      apply (div_le_iff₀ hD₀).mpr
      dsimp only [D]
      nlinarith only [hB]
    _ ≤ _ := by norm_num

end
end BoseEinstein
