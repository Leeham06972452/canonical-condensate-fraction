import BoseEinstein.ColdCutSparseEnvelopeBound

/-! # Model-independent transfer from a smooth sparse cut field -/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal

noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

set_option maxHeartbeats 2200000 in
/-- A sparse attractive-pressure cap at the enlarged scale gives the positive canonical cut
moment for the original distance envelope. -/
theorem canonicalCut_sparseEnvelope_le_of_smooth {ι : Type*} [Fintype ι] [Nonempty ι]
    (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T)
    (hZj : ∀ j ≤ b.particles, 0 < interactionPartitionFunction (b.withParticles j) v T)
    (μ : ℝ)
    (hSmoothCut : ∀ (η : Torus b.side → ℝ), Measurable η →
      ContDiff ℝ smoothOrder (coldProbeLift b.side η) →
      (∀ x, η x ∈ Icc (0 : ℝ) 1) →
      ∀ {K : ℝ}, 0 ≤ K → (∀ x, (∑ j, coldProbePartial b.side η j x ^ 2) ≤ K) →
      ∀ {ε r t mass : ℝ}, 0 < ε → 0 < r → 0 ≤ t →
      r ^ 2 / ε * (T.val * t + t ^ 2 * K) ≤ 1 / 2 →
      T.val * Real.log (staticFieldMaxSectorRatio b v T (fun x ↦ (ε / r ^ 2) * η x ^ 2) 1 μ) ≤
        ε / r ^ 2 * mass →
      ∀ {j : ℕ}, j ≤ b.particles →
        ENNReal.ofReal (coldCutSectorFugacityRatio b v T μ j) *
          (∫⁻ X, ENNReal.ofReal (Real.exp (t * cutFieldSum (b.withParticles j) (fun x ↦ η x ^ 2) X))
            ∂canonicalCutLaw (b.withParticles j) v T) ≤ ENNReal.ofReal (Real.exp (2 * t * mass)))
    (z : ι → Torus b.side) {r C ε t mass : ℝ} (hr : 0 < r) (hC : 0 < C) (hε : 0 < ε) (ht : 0 ≤ t)
    (hBroad : ∀ x, sparseTorusEnvelopeReal b.side ((Real.pi / 2) * r) z x ≤ C / Real.exp 1)
    (hSmall : Real.exp 1 * (Real.pi / 2) ^ 2 / ε * (T.val * t * r ^ 2 + (3 * C / 4) * t ^ 2) ≤ 1 / 2)
    (hPressure : let R := (Real.pi / 2) * r
      T.val * Real.log (staticFieldMaxSectorRatio b v T
        (fun x ↦ (ε / R ^ 2) * sparseTorusEnvelopeReal b.side R z x) 1 μ) ≤ ε / R ^ 2 * mass)
    {j : ℕ} (hj : j ≤ b.particles) :
    ENNReal.ofReal (coldCutSectorFugacityRatio b v T μ j) *
      (∫⁻ X, ENNReal.ofReal (Real.exp (t * cutFieldSum (b.withParticles j)
        (sparseTorusEnvelopeReal b.side r z) X)) ∂canonicalCutLaw (b.withParticles j) v T) ≤
        ENNReal.ofReal (Real.exp (2 * Real.exp 1 * t * mass)) := by
  let L := b.side
  let B := b.withParticles j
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
  have hSmooth := hSmoothCut η hm hη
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

end
end BoseEinstein

