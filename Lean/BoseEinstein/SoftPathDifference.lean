import BoseEinstein.PathMeanEnergy
import BoseEinstein.SampledPathPairing
import BoseEinstein.StrongLimits

/-!
# The bounded perturbation of the short-time generator

After subtracting the free operator and dividing by the elapsed time,
the path operator converges strongly to the negative pair potential.
The proof uses the bounded exponential remainder, the endpoint limit,
and the L² limit of the path-averaged energy.
-/

namespace BoseEinstein

open MeasureTheory Filter Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Topology

noncomputable section

/-- The normalized difference of weighted and free path operators. -/
def softPathDifferenceQuotient (b : Box) (v : BoundedRepulsion) (t : ℝ) :
    ConfigurationL2 b →L[ℂ] ConfigurationL2 b :=
  (t : ℂ)⁻¹ • (softPathTransition b v (max 0 t) (le_max_left _ _) -
    freeTransition b.particles b.side (max 0 t))

theorem softPathDifferenceQuotient_of_nonneg (b : Box) (v : BoundedRepulsion) {t : ℝ} (ht : 0 ≤ t) :
    softPathDifferenceQuotient b v t =
      (t : ℂ)⁻¹ • (softPathTransition b v t ht - freeTransition b.particles b.side t) := by
  let F (r : {r : ℝ // 0 ≤ r}) := softPathTransition b v r r.property - freeTransition b.particles b.side r
  have he : (⟨max 0 t, le_max_left _ _⟩ : {r : ℝ // 0 ≤ r}) = ⟨t, ht⟩ := Subtype.ext (max_eq_right ht)
  change (t : ℂ)⁻¹ • F ⟨max 0 t, le_max_left _ _⟩ = (t : ℂ)⁻¹ • F ⟨t, ht⟩
  rw [he]

private theorem norm_softPathDifferenceQuotient_le (b : Box) (v : BoundedRepulsion)
    {t C : ℝ} (ht : 0 < t) (hC : 0 ≤ C) (hV : ∀ X, (Interaction.bounded v).pairEnergy b X ≤ C) :
    ‖softPathDifferenceQuotient b v t‖ ≤ C := by
  rw [softPathDifferenceQuotient_of_nonneg b v ht.le, norm_smul, norm_inv,
    Complex.norm_real, Real.norm_of_nonneg ht.le]
  calc
    _ ≤ t⁻¹ * (t * C) := mul_le_mul_of_nonneg_left
      (norm_softPathTransition_sub_freeTransition_le b v ht.le hC hV) (inv_nonneg.mpr ht.le)
    _ = C := by rw [← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]

private def sampleDifferenceVector (b : Box) (v : BoundedRepulsion) (t : ℝ) (ht : 0 ≤ t)
    (g : ConfigurationL2 b) : WienerSampleL2 b :=
  (t : ℂ)⁻¹ • (samplePathPull b t
    (softPathMultiplier b v t ht (endpointPull b.particles b.side t 1 g)) - samplePull b t 1 g)

private theorem sampleDifferenceVector_ae (b : Box) (v : BoundedRepulsion) {t : ℝ} (ht : 0 ≤ t)
    (g : ConfigurationL2 b) :
    sampleDifferenceVector b v t ht g =ᵐ[wienerSampleMeasure b] fun p ↦
      (((softPathWeight b v t (sampledTrajectory b t p) - 1) / t : ℝ) : ℂ) * g (samplePosition b t 1 p) := by
  let h := samplePathPull b t (softPathMultiplier b v t ht (endpointPull b.particles b.side t 1 g))
  let k := samplePull b t 1 g
  filter_upwards [Lp.coeFn_smul (t : ℂ)⁻¹ (h - k), Lp.coeFn_sub h k,
    samplePathPull_softPathMultiplier_ae b v ht (endpointPull b.particles b.side t 1 g),
    samplePull_ae b t 1 g] with p hs hd hp hk
  change ((t : ℂ)⁻¹ • (h - k)) p = _
  rw [hs, Pi.smul_apply, smul_eq_mul, hd, Pi.sub_apply]
  change h p = _ at hp
  rw [hp, samplePathPull_endpointPull b t 1 g]
  change k p = _ at hk
  rw [hk, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one, div_eq_mul_inv]
  ring

private theorem initialAdjoint_sampleDifferenceVector (b : Box) (v : BoundedRepulsion)
    {t : ℝ} (ht : 0 ≤ t) (g : ConfigurationL2 b) :
    (samplePull b 0 0).toContinuousLinearMap.adjoint (sampleDifferenceVector b v t ht g) =
      softPathDifferenceQuotient b v t g := by
  rw [sampleDifferenceVector, map_smul, map_sub, ← samplePathPull_endpointPull b t 1 g]
  simp only [sampleInitial_adjoint_samplePathPull, softPathDifferenceQuotient_of_nonneg b v ht,
    smul_apply, sub_apply, softPathTransition, freeTransition, ContinuousLinearMap.comp_apply]
  rfl

private theorem sampleInitial_pairInteraction_ae (b : Box) (v : BoundedRepulsion) (g : ConfigurationL2 b) :
    samplePull b 0 0 (pairInteractionOperator b (.bounded v) g) =ᵐ[wienerSampleMeasure b] fun p ↦
      ((Interaction.bounded v).pairEnergy b p.2 : ℂ) * g p.2 := by
  refine (samplePull_ae b 0 0 _).trans ?_
  filter_upwards [(samplePosition_preserving b 0 0).quasiMeasurePreserving.ae
    (pairInteractionOperator_ae_eq b (.bounded v) g)] with p hp
  simpa only [samplePosition_zero_time] using hp

private theorem norm_add_sq_le_three (a b c : ℝ) :
    (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]

set_option maxHeartbeats 850000 in
private theorem tendsto_softPathDifferenceQuotient_continuousMap (b : Box) (v : BoundedRepulsion)
    (g : C(Configuration b, ℂ)) :
    Tendsto (fun t ↦ softPathDifferenceQuotient b v t (ContinuousMap.toLp 2 volume ℂ g))
      (𝓝[>] 0) (𝓝 (-pairInteractionOperator b (.bounded v) (ContinuousMap.toLp 2 volume ℂ g))) := by
  let G := ContinuousMap.toLp 2 volume ℂ g
  let V := (Interaction.bounded v).pairEnergy b
  let VG := pairInteractionOperator b (.bounded v) G
  let μ := wienerSampleMeasure b
  obtain ⟨C, hC, hV⟩ := (Interaction.bounded v).pairEnergy_bounded b
  let A (t : ℝ) (p : WienerSample b) := sampleMeanEnergy b v t p
  let E (t : ℝ) (p : WienerSample b) := ‖g (samplePosition b t 1 p) - g p.2‖ ^ 2
  let I (t : ℝ) (p : WienerSample b) := (A t p - V p.2) ^ 2
  have hg0 : samplePull b 0 0 VG =ᵐ[μ] fun p ↦ (V p.2 : ℂ) * g p.2 := by
    filter_upwards [sampleInitial_pairInteraction_ae b v G, (samplePosition_preserving b 0 0).quasiMeasurePreserving.ae
      (ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) volume g)] with p hp hg
    rw [samplePosition_zero_time] at hg
    rw [hp, hg]
  have hg1 (t : ℝ) : samplePull b t 1 G =ᵐ[μ] fun p ↦ g (samplePosition b t 1 p) :=
    (samplePull_ae b t 1 G).trans ((samplePosition_preserving b t 1).quasiMeasurePreserving.ae
      (ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) volume g))
  have hEi (t : ℝ) : Integrable (E t) μ := by
    apply (integrable_const ((2 * ‖g‖) ^ 2)).mono'
    · exact (((g.continuous.measurable.comp (samplePosition_preserving b t 1).measurable).sub
        (g.continuous.measurable.comp measurable_snd)).norm.pow_const 2).aestronglyMeasurable
    · exact Eventually.of_forall (fun p ↦ by
        unfold E
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        apply pow_le_pow_left₀ (norm_nonneg _)
        exact (norm_sub_le _ _).trans (by
          rw [two_mul]
          exact add_le_add (g.norm_coe_le_norm _) (g.norm_coe_le_norm _)))
  have hIi (t : ℝ) : Integrable (I t) μ := by
    apply (integrable_const ((2 * C) ^ 2)).mono'
    · exact (((measurable_sampleMeanEnergy b v t).sub
        (((Interaction.bounded v).measurable_pairEnergy b).comp measurable_snd)).pow_const 2).aestronglyMeasurable
    · exact Eventually.of_forall (fun p ↦ by
        unfold I
        rw [norm_pow]
        apply pow_le_pow_left₀ (norm_nonneg _)
        rw [Real.norm_eq_abs, abs_le, two_mul]
        have ha : 0 ≤ A t p := sampleMeanEnergy_nonneg b v t p
        have hb : A t p ≤ C := sampleMeanEnergy_le b v t hV p
        have hv : 0 ≤ V p.2 := (Interaction.bounded v).pairEnergy_nonneg b p.2
        have hvc : V p.2 ≤ C := hV p.2
        exact ⟨by linarith, by linarith⟩)
  have hElim : Tendsto (fun t ↦ ∫ p, E t p ∂μ) (𝓝[>] 0) (𝓝 0) := by
    have hEq (t : ℝ) : (∫ p, E t p ∂μ) = ‖samplePull b t 1 G - samplePull b 0 1 G‖ ^ 2 := by
      rw [OAI.IndicatorStrong.norm_sq_integral]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub (samplePull b t 1 G) (samplePull b 0 1 G), hg1 t, hg1 0] with p hp ht hzero
      rw [hp, Pi.sub_apply, ht, hzero, samplePosition_zero_time]
    simp_rw [hEq]
    have hc : Continuous (fun t ↦ ‖samplePull b t 1 G - samplePull b 0 1 G‖ ^ 2) :=
      ((continuous_samplePull b 1 G).sub continuous_const).norm.pow 2
    have ht := hc.continuousAt (x := (0 : ℝ))
    have hAt : Tendsto (fun t ↦ ‖samplePull b t 1 G - samplePull b 0 1 G‖ ^ 2) (𝓝 0) (𝓝 0) := by
      simpa only [ContinuousAt, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using ht
    exact hAt.mono_left nhdsWithin_le_nhds
  have hIlim : Tendsto (fun t ↦ ∫ p, I t p ∂μ) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_integral_sampleMeanEnergy_sub_sq b v).mono_left nhdsWithin_le_nhds
  let Qat (r : {r : ℝ // 0 ≤ r}) : WienerSampleL2 b :=
    sampleDifferenceVector b v r r.property G + samplePull b 0 0 VG
  let Q (t : ℝ) : WienerSampleL2 b := Qat ⟨max 0 t, le_max_left _ _⟩
  have hQpos (t : ℝ) (ht : 0 < t) : Q t = sampleDifferenceVector b v t ht.le G + samplePull b 0 0 VG := by
    have he : (⟨max 0 t, le_max_left _ _⟩ : {r : ℝ // 0 ≤ r}) = ⟨t, ht.le⟩ := Subtype.ext (max_eq_right ht.le)
    change Qat ⟨max 0 t, le_max_left _ _⟩ = Qat ⟨t, ht.le⟩
    rw [he]
  let K (t : ℝ) := (t * C ^ 2 * ‖g‖) ^ 2
  let B (t : ℝ) := 3 * (μ.real Set.univ * K t + C ^ 2 * (∫ p, E t p ∂μ) +
    ‖g‖ ^ 2 * (∫ p, I t p ∂μ))
  have hbound (t : ℝ) (ht : 0 < t) : ‖Q t‖ ^ 2 ≤ B t := by
    have hQ : Q t = sampleDifferenceVector b v t ht.le G + samplePull b 0 0 VG := hQpos t ht
    have hQae : Q t =ᵐ[μ] fun p ↦
        (((softPathWeight b v t (sampledTrajectory b t p) - 1) / t : ℝ) : ℂ) *
          g (samplePosition b t 1 p) + (V p.2 : ℂ) * g p.2 := by
      rw [hQ]
      filter_upwards [Lp.coeFn_add (sampleDifferenceVector b v t ht.le G) (samplePull b 0 0 VG),
        sampleDifferenceVector_ae b v ht.le G, hg0,
        (samplePosition_preserving b t 1).quasiMeasurePreserving.ae
          (ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) volume g)] with p hp hd hv hgp
      rw [hp, Pi.add_apply, hd, hv, hgp]
    have hpt : ∀ᵐ p ∂μ, ‖Q t p‖ ^ 2 ≤ 3 * (K t + C ^ 2 * E t p + ‖g‖ ^ 2 * I t p) := by
      filter_upwards [hQae] with p hp
      let q := (softPathWeight b v t (sampledTrajectory b t p) - 1) / t
      let g₁ := g (samplePosition b t 1 p)
      let g₀ := g p.2
      let a := A t p
      let u := t * C ^ 2 * ‖g‖
      let w := C * ‖g₁ - g₀‖
      let z := ‖g‖ * |a - V p.2|
      have hrem : |q + a| ≤ t * C ^ 2 := softPathWeight_firstOrder b v ht hV (sampledTrajectory b t p)
      have ha : 0 ≤ a := sampleMeanEnergy_nonneg b v t p
      have hb : a ≤ C := sampleMeanEnergy_le b v t hV p
      have halg : (q : ℂ) * g₁ + (V p.2 : ℂ) * g₀ =
          ((q + a : ℝ) : ℂ) * g₁ - (a : ℂ) * (g₁ - g₀) + ((V p.2 - a : ℝ) : ℂ) * g₀ := by
        push_cast
        ring
      have hu : ‖((q + a : ℝ) : ℂ) * g₁‖ ≤ u := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul hrem (g.norm_coe_le_norm _) (norm_nonneg _) (by positivity)
      have hw : ‖(a : ℂ) * (g₁ - g₀)‖ ≤ w := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha]
        exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)
      have hz : ‖((V p.2 - a : ℝ) : ℂ) * g₀‖ ≤ z := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm (V p.2) a]
        change _ ≤ ‖g‖ * |a - V p.2|
        rw [mul_comm ‖g‖]
        exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm _) (abs_nonneg _)
      have hnum : ‖Q t p‖ ≤ u + w + z := by
        rw [hp]
        change ‖(q : ℂ) * g₁ + (V p.2 : ℂ) * g₀‖ ≤ _
        rw [halg]
        exact (norm_add_le _ _).trans (add_le_add
          ((norm_sub_le _ _).trans (add_le_add hu hw)) hz)
      calc
        _ ≤ (u + w + z) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnum _
        _ ≤ 3 * (u ^ 2 + w ^ 2 + z ^ 2) := norm_add_sq_le_three _ _ _
        _ = _ := by simp only [u, w, z, K, E, I, a, g₁, g₀, mul_pow, sq_abs]
    rw [OAI.IndicatorStrong.norm_sq_integral]
    have hi : Integrable (fun p ↦ K t + C ^ 2 * E t p + ‖g‖ ^ 2 * I t p) μ :=
      ((integrable_const _).add ((hEi t).const_mul _)).add ((hIi t).const_mul _)
    refine (integral_mono_ae ((Lp.memLp (Q t)).integrable_norm_pow (by norm_num))
      (hi.const_mul 3) hpt).trans_eq ?_
    have h₁ : Integrable (fun _ : WienerSample b ↦ K t) μ := integrable_const _
    have h₂ : Integrable (fun p ↦ C ^ 2 * E t p) μ := (hEi t).const_mul _
    have h₃ : Integrable (fun p ↦ ‖g‖ ^ 2 * I t p) μ := (hIi t).const_mul _
    change (∫ p, (3 : ℝ) * (K t + C ^ 2 * E t p + ‖g‖ ^ 2 * I t p) ∂μ) = B t
    dsimp only [B]
    rw [integral_const_mul]
    congr 1
    calc
      (∫ p, K t + C ^ 2 * E t p + ‖g‖ ^ 2 * I t p ∂μ) =
          (∫ p, ((fun _ : WienerSample b ↦ K t) + (fun p : WienerSample b ↦ C ^ 2 * E t p)) p ∂μ) +
            (∫ p, ‖g‖ ^ 2 * I t p ∂μ) := integral_add (h₁.add h₂) h₃
      _ = _ := by
        simp only [Pi.add_apply]
        rw [integral_add h₁ h₂, integral_const_mul, integral_const_mul, integral_const, smul_eq_mul]
  have hK : Tendsto K (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous K := by dsimp only [K]; fun_prop
    have ht := hc.continuousAt (x := (0 : ℝ))
    exact (by simpa [ContinuousAt, K] using ht : Tendsto K (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds
  have hBlim : Tendsto B (𝓝[>] 0) (𝓝 0) := by
    have h := (hK.const_mul (μ.real Set.univ)).add (hElim.const_mul (C ^ 2)) |>.add (hIlim.const_mul (‖g‖ ^ 2))
    simpa only [B, mul_zero, add_zero] using h.const_mul 3
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hnorm : Tendsto (fun t ↦ ‖Q t‖ ^ 2) (𝓝[>] 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hBlim
      (Eventually.of_forall (fun _ ↦ sq_nonneg _)) (hpos.mono hbound)
  have hzero : Tendsto Q (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hnorm
  let J := (samplePull b 0 0).toContinuousLinearMap
  have hAdj := J.adjoint.continuous.continuousAt.tendsto.comp hzero
  have hApply (t : ℝ) (ht : 0 < t) : J.adjoint (Q t) = softPathDifferenceQuotient b v t G + VG := by
    rw [hQpos t ht, map_add]
    change (samplePull b 0 0).toContinuousLinearMap.adjoint (sampleDifferenceVector b v t ht.le G) +
      (J.adjoint.comp J) VG = _
    rw [initialAdjoint_sampleDifferenceVector b v ht.le, (samplePull b 0 0).adjoint_comp_self]
    rfl
  have hSum : Tendsto (fun t ↦ softPathDifferenceQuotient b v t G + VG) (𝓝[>] 0) (𝓝 0) := by
    have hAdj' : Tendsto (fun t ↦ J.adjoint (Q t)) (𝓝[>] 0) (𝓝 0) := by simpa only [Function.comp_def, map_zero] using hAdj
    exact hAdj'.congr' (hpos.mono hApply)
  simpa only [add_sub_cancel_right, zero_sub] using
    hSum.sub (tendsto_const_nhds (x := VG) (f := 𝓝[>] (0 : ℝ)))

theorem tendsto_softPathDifferenceQuotient (b : Box) (v : BoundedRepulsion) (g : ConfigurationL2 b) :
    Tendsto (fun t ↦ softPathDifferenceQuotient b v t g) (𝓝[>] 0)
      (𝓝 (-pairInteractionOperator b (.bounded v) g)) := by
  obtain ⟨C, hC, hV⟩ := (Interaction.bounded v).pairEnergy_bounded b
  have hd := ContinuousMap.toLp_denseRange ℂ (volume : Measure (Configuration b)) ℂ
    (show (2 : ℝ≥0∞) ≠ ∞ by norm_num)
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  apply tendsto_apply_of_dense_of_norm_le (softPathDifferenceQuotient b v) (-pairInteractionOperator b (.bounded v))
    (hpos.mono
      (fun _ ht ↦ norm_softPathDifferenceQuotient_le b v ht hC hV)) hd
  rintro _ ⟨f, rfl⟩
  exact tendsto_softPathDifferenceQuotient_continuousMap b v f

end
end BoseEinstein
