import BoseEinstein.CanonicalColdShiftedKernelCoefficient
import BoseEinstein.ColdNativeSoftSpectral

/-! # Shifted arbitrary-degree removed-arc moments for bounded repulsion -/

namespace BoseEinstein

open Filter MeasureTheory Set OAI.HardSphere OAI.HardSphere.Wiener
open scoped ComplexConjugate ENNReal InnerProductSpace

open private summable_coldDiagonalTraceTerm from BoseEinstein.CanonicalMarkedColdSpectralInterpolation
open private exists_freeTorusHeatKernel_fixedSide_bound from BoseEinstein.OpenArmCanonicalSubperiodDiameterLoss
open private measurable_coldHeatFeature from BoseEinstein.CanonicalMarkedColdHeatTraceClass
open private lintegral_boundedColdRemovedArcKernel_realRankOneProduct from BoseEinstein.ColdNativeSoftSpectral

noncomputable section

/-- The bath shift acts on the anti-normal Gibbs moment. Both endpoint
moments use the full-sector partition denominator. -/
def boundedColdSmearedProductShiftedAffineMoment (b : Box) (m k : ℕ) (v : BoundedRepulsion)
    (T : Temperature) (s χ : ℝ) (g : Fin k → ColdTorusL2 b.side) : ℝ :=
  let A := b.withParticles m
  let B := b.withParticles (m + k)
  letI : CompleteSpace (BosonicL2 A) := (isClosed_bosonicSubmodule A).isComplete.completeSpace_coe
  letI : CompleteSpace (BosonicL2 B) := (isClosed_bosonicSubmodule B).isComplete.completeSpace_coe
  let D := boundedColdSmearedAnnihilationProduct b m k g
  let θ := s / T.val⁻¹
  let Z := interactionPartitionFunction B (.bounded v) T
  (1 - θ) * ((∑' j, boltzmannWeight (boundedEigenenergy B v) T j *
      ‖D (boundedEigenbasis B v j)‖ ^ 2) / Z) +
    θ * (χ * ((∑' i, boltzmannWeight (boundedEigenenergy A v) T i *
      ‖D.adjoint (boundedEigenbasis A v i)‖ ^ 2) / Z))

theorem boundedColdSmearedProductShiftedAffineMoment_one (b : Box) (m k : ℕ) (v : BoundedRepulsion)
    (T : Temperature) (s : ℝ) (g : Fin k → ColdTorusL2 b.side) :
    boundedColdSmearedProductShiftedAffineMoment b m k v T s 1 g =
      boundedColdSmearedProductAffineMoment b m k v T s g := by
  simp only [boundedColdSmearedProductShiftedAffineMoment, boundedColdSmearedProductAffineMoment, one_mul]
  rfl

set_option maxHeartbeats 2600000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- The actual removed-arc kernel obeys the affine bound with a shifted
bath sector and the original full-sector partition denominator. -/
theorem boundedColdRemovedArcSmearedProductIntegral_le_shifted_affine (b : Box) (m k : ℕ)
    (v : BoundedRepulsion) (T : Temperature) {s : ℝ} (hs : 0 < s) (hShort : s < T.val⁻¹)
    (g : Fin k → Lp ℂ 2 (volume : Measure (Torus b.side))) (g₀ : Fin k → Torus b.side → ℂ)
    (hg : ∀ i, Measurable (g₀ i)) {M : ℝ} (hM : 0 ≤ M) (hgB : ∀ i x, ‖g₀ i x‖ ≤ M) (hgEq : ∀ i, g i =ᵐ[volume] g₀ i)
    {χ : ℝ} (hχ : 0 < χ) :
    χ ^ (s / T.val⁻¹) * (((m + k).descFactorial k : ℝ) *
      (boundedColdRemovedArcSmearedProductIntegral b m k v s (T.val⁻¹ - s) g₀).re /
        interactionPartitionFunction (b.withParticles (m + k)) (.bounded v) T) ≤
      boundedColdSmearedProductShiftedAffineMoment b m k v T s χ g := by
  let A := b.withParticles m
  let B := b.withParticles (m + k)
  let D := boundedColdSmearedAnnihilationProduct b m k g
  let r := s / T.val⁻¹
  let _ : CompleteSpace (BosonicL2 A) := (isClosed_bosonicSubmodule A).isComplete.completeSpace_coe
  let _ : CompleteSpace (BosonicL2 B) := (isClosed_bosonicSubmodule B).isComplete.completeSpace_coe
  have hA := boundedPartitionFunction_pos A v T
  have hB := boundedPartitionFunction_pos B v T
  let x := boltzmannWeight (boundedEigenenergy A v) T
  let y := boltzmannWeight (boundedEigenenergy B v) T
  have hβ : 0 < T.val⁻¹ := inv_pos.mpr T.property
  have hr : 0 ≤ r := div_nonneg hs.le hβ.le
  have hr' : r ≤ 1 := (div_le_one₀ hβ).mpr hShort.le
  have hEq := descFactorial_mul_integral_boundedColdArcSmearedProductTest_eq_trace b m k v T hs hShort g g₀ hg hM hgB hgEq hA hB
  dsimp only at hEq
  rw [← boundedColdRemovedArcSmearedProductIntegral_eq_endpointTest b m k v hs (sub_pos.mpr hShort) hg hM hgB] at hEq
  simp_rw [bufferedSpectralEntry_self_eq_ofReal] at hEq
  have hSum := tsum_coldDiagonalTraceTerm_le_shifted_affine (boundedEigenbasis A v) (boundedEigenbasis B v)
    x y (fun i ↦ (boltzmannWeight_pos (boundedEigenenergy A v) T i).le)
    (fun j ↦ (boltzmannWeight_pos (boundedEigenenergy B v) T j).le)
    (boundedBoltzmannTrace A v T).1 (boundedBoltzmannTrace B v T).1 hA hB hχ D hr hr'
  have hSumm := summable_coldDiagonalTraceTerm (boundedEigenbasis A v) (boundedEigenbasis B v) x y
    (fun i ↦ (boltzmannWeight_pos (boundedEigenenergy A v) T i).le)
    (fun j ↦ (boltzmannWeight_pos (boundedEigenenergy B v) T j).le)
    (boundedBoltzmannTrace A v T).1 (boundedBoltzmannTrace B v T).1 hA hB D hr hr'
  change ((m + k).descFactorial k : ℂ) * (boundedColdRemovedArcSmearedProductIntegral b m k v s (T.val⁻¹ - s) g₀) =
    ∑' p, ((coldDiagonalTraceTerm (boundedEigenbasis A v) (boundedEigenbasis B v) x y D r p : ℝ) : ℂ) at hEq
  have hCast := Complex.ofRealCLM.map_tsum hSumm
  change ((∑' p, coldDiagonalTraceTerm (boundedEigenbasis A v) (boundedEigenbasis B v) x y D r p : ℝ) : ℂ) =
    ∑' p, ((coldDiagonalTraceTerm (boundedEigenbasis A v) (boundedEigenbasis B v) x y D r p : ℝ) : ℂ) at hCast
  rw [← hCast] at hEq
  have hRe := congrArg Complex.re hEq
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, Complex.ofReal_re] at hRe
  rw [hRe]
  have h := div_le_div_of_nonneg_right hSum hB.le
  rw [mul_div_assoc] at h
  refine h.trans_eq ?_
  let Z := partitionFunction (boundedEigenenergy B v) T
  let N := ∑' j, y j * ‖D (boundedEigenbasis B v j)‖ ^ 2
  let K := ∑' i, x i * ‖D.adjoint (boundedEigenbasis A v i)‖ ^ 2
  change ((1 - r) * N + r * (χ * K)) / Z = (1 - r) * (N / Z) + r * (χ * (K / Z))
  ring


set_option maxHeartbeats 5000000 in
/-- Integrate the affine interpolation with the same shifted bath scalar
for every heat column of a fixed degree. -/
theorem exists_lintegral_boundedColdLocalizedHeatProduct_le_shiftedAffine
    (b : Box) (m k : ℕ) (v : BoundedRepulsion) (T : Temperature)
    (s : ℝ) (hs : 0 < s) (hShort : s < T.val⁻¹)
    {h : ℝ} (hh : 0 < h) {ψ : Torus b.side → ℝ} (hψ : Measurable ψ) (hψB : ∀ x, ψ x ≤ 1)
    {χ : ℝ} (hχ : 0 < χ) :
    let B := b.withParticles (m + k)
    let K := canonicalSubperiodRemovedArcKernel b m k (.bounded v) s (T.val⁻¹ - s)
    let Z := interactionPartitionFunction B (.bounded v) T
    ∃ g : Torus b.side → ColdTorusL2 b.side,
      (∀ z, g z =ᵐ[volume] fun x ↦ (coldLocalizedHeatFeature b.side h ψ x z : ℂ)) ∧
      ENNReal.ofReal (χ ^ (s / T.val⁻¹)) * (((B.particles.descFactorial k : ℝ≥0∞) * (ENNReal.ofReal Z)⁻¹) *
        ∫⁻ p, K p * (∏ i, coldSingletonLocalizedHeatTest b h ψ (coldSingletonEndpoint (b.withParticles k) p i))
          ∂EndpointVolume (b.withParticles k)) ≤
      ∫⁻ z : Configuration (b.withParticles k),
        ENNReal.ofReal (boundedColdSmearedProductShiftedAffineMoment b m k v T s χ (fun i ↦ g (z i))) := by
  intro B K Z
  let X := LabelledEndpoints (b.withParticles k)
  let Y := Configuration (b.withParticles k)
  let μ := EndpointVolume (b.withParticles k)
  let ν := (volume : Measure Y)
  let n := ((m + k).descFactorial k : ℝ≥0∞)
  let z₀ := (ENNReal.ofReal Z)⁻¹
  let d := ENNReal.ofReal (χ ^ (s / T.val⁻¹))
  let F (z x : Torus b.side) := coldLocalizedHeatFeature b.side h ψ x z
  let Fc (z x : Torus b.side) := (F z x : ℂ)
  have hF : Measurable (Function.uncurry F) :=
    (measurable_coldHeatFeature b.side h hψ).comp (measurable_snd.prodMk measurable_fst)
  have hF' (z : Torus b.side) : Measurable (F z) := hF.comp (measurable_const.prodMk measurable_id)
  have hFc (z : Torus b.side) : Measurable (Fc z) := Complex.continuous_ofReal.measurable.comp (hF' z)
  have hF₀ (z x : Torus b.side) : 0 ≤ F z x := mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg
  obtain ⟨C, hC, hHeat⟩ := exists_freeTorusHeatKernel_fixedSide_bound b.side hh
  have hM (z x : Torus b.side) : F z x ≤ C.toReal := by
    have hSqrt : Real.sqrt (ψ x) ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (hψB x)
    exact (mul_le_of_le_one_left ENNReal.toReal_nonneg hSqrt).trans (ENNReal.toReal_mono hC (hHeat x z))
  have hNorm (z x : Torus b.side) : ‖Fc z x‖ ≤ C.toReal := by
    change ‖(F z x : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_of_nonneg (hF₀ z x)]
    exact hM z x
  have hLp (z : Torus b.side) : MemLp (Fc z) 2 volume :=
    MemLp.of_bound (hFc z).aestronglyMeasurable C.toReal (Eventually.of_forall (hNorm z))
  let g (z : Torus b.side) := (hLp z).toLp (Fc z)
  have hg (z : Torus b.side) : g z =ᵐ[volume] Fc z := (hLp z).coeFn_toLp
  refine ⟨g, hg, ?_⟩
  let W (p : Y × X) := K p.2 * ∏ i, ENNReal.ofReal (F (p.1 i) (p.2.1 i) * F (p.1 i) (p.2.2 i))
  have hL (i : Fin k) : Measurable (fun p : Y × X ↦ (p.1 i, p.2.1 i)) :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd.fst)
  have hR (i : Fin k) : Measurable (fun p : Y × X ↦ (p.1 i, p.2.2 i)) :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd.snd)
  have hW : Measurable W :=
    ((measurable_canonicalSubperiodRemovedArcKernel b m k (.bounded v) s _).comp measurable_snd).mul
      (Finset.measurable_fun_prod _ fun i _ ↦ ((hF.comp (hL i)).mul (hF.comp (hR i))).ennreal_ofReal)
  have hSection (z : Y) : (d * (n * z₀)) * (∫⁻ p, W (z, p) ∂μ) ≤
      ENNReal.ofReal (boundedColdSmearedProductShiftedAffineMoment b m k v T s χ (fun i ↦ g (z i))) := by
    change (d * (n * z₀)) * (∫⁻ p, K p * (∏ i, ENNReal.ofReal (F (z i) (p.1 i) * F (z i) (p.2 i))) ∂μ) ≤ _
    rw [lintegral_boundedColdRemovedArcKernel_realRankOneProduct b m k v hs (sub_pos.mpr hShort)
      (fun i ↦ hF' (z i)) (fun i ↦ hF₀ (z i)) ENNReal.toReal_nonneg (fun i ↦ hM (z i))]
    let L := (boundedColdRemovedArcSmearedProductIntegral b m k v s (T.val⁻¹ - s) (fun i ↦ Fc (z i))).re
    have hZ : 0 < Z := boundedPartitionFunction_pos B v T
    have hScale : (n * z₀) * ENNReal.ofReal L = ENNReal.ofReal (((m + k).descFactorial k : ℝ) * L / Z) := by
      rw [ENNReal.ofReal_div_of_pos hZ, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      change (n * z₀) * ENNReal.ofReal L = (n * ENNReal.ofReal L) * z₀
      ac_rfl
    change (d * (n * z₀)) * ENNReal.ofReal L ≤ _
    rw [mul_assoc, hScale, ← ENNReal.ofReal_mul (Real.rpow_nonneg hχ.le _)]
    exact ENNReal.ofReal_le_ofReal (boundedColdRemovedArcSmearedProductIntegral_le_shifted_affine b m k v T hs
      hShort (fun i ↦ g (z i)) (fun i ↦ Fc (z i)) (fun i ↦ hFc (z i)) ENNReal.toReal_nonneg
      (fun i ↦ hNorm (z i)) (fun i ↦ hg (z i)) hχ)
  rw [lintegral_subperiodRemovedArcKernel_mul_localizedHeatProduct_eq_feature b m k (.bounded v) s (T.val⁻¹ - s) hh hψ]
  change d * ((n * z₀) * (∫⁻ z, ∫⁻ p, W (z, p) ∂μ ∂ν)) ≤ _
  rw [← mul_assoc, ← lintegral_const_mul _ hW.lintegral_prod_right']
  exact lintegral_mono hSection


set_option maxHeartbeats 3100000 in
/-- The coefficient used by the physical close, visitor, and irregularity
probes has a shifted Gibbs bound with the original factorial. The charge
has only a short-duration exponential while the anti-normal bath uses the
full-period compensating factor. -/
theorem exists_canonicalBoundedColdCloseKernelCoefficient_le_shiftedAffine
    (b : Box) (v : BoundedRepulsion) (T : Temperature) (k : ℕ) (hk : k ≤ b.particles)
    (s : ℝ) (hs : 0 < s) (hShort : s < T.val⁻¹) {h : ℝ} (hh : 0 < h)
    {ψ : Torus b.side → ℝ} (hψ : Measurable ψ) (hψB : ∀ x, ψ x ≤ 1)
    (μ : ℝ) (q : ℝ≥0∞) :
    let χ := Real.exp (-T.val⁻¹ * μ * k)
    ∃ g : Torus b.side → ColdTorusL2 b.side,
      (∀ z, g z =ᵐ[volume] fun x ↦ (coldLocalizedHeatFeature b.side h ψ x z : ℂ)) ∧
      canonicalColdCloseKernelCoefficient b (.bounded v) T s h ψ q k ≤
        (k.factorial : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (Real.exp (s * μ)) * q) ^ k *
          ∫⁻ z : Configuration (b.withParticles k),
            ENNReal.ofReal (boundedColdSmearedProductShiftedAffineMoment b (b.particles - k) k v T s χ (fun i ↦ g (z i))) := by
  let m := b.particles - k
  intro χ
  have hN : m + k = b.particles := Nat.sub_add_cancel hk
  have hSelf : b.withParticles b.particles = b := by cases b; rfl
  have hχ : 0 < χ := Real.exp_pos _
  obtain ⟨g, hg, hBound⟩ := exists_lintegral_boundedColdLocalizedHeatProduct_le_shiftedAffine b m k v T s hs hShort
    hh hψ hψB hχ
  dsimp only at hBound
  rw [hN, hSelf] at hBound
  refine ⟨g, hg, ?_⟩
  refine le_trans ?_ (mul_le_mul' le_rfl hBound)
  let Q := (ENNReal.ofReal (Real.exp (s * μ)) * q) ^ k
  let d := ENNReal.ofReal (χ ^ (s / T.val⁻¹))
  have hCancel : Q * d = q ^ k := coldRemovedArc_shift_charge_cancel μ s T.val⁻¹
    (inv_ne_zero T.property.ne') q k
  let n : ℝ≥0∞ := b.particles.descFactorial k
  let f : ℝ≥0∞ := (k.factorial : ℝ≥0∞)⁻¹
  let z₀ := (ENNReal.ofReal (interactionPartitionFunction b (.bounded v) T))⁻¹
  let L := ∫⁻ p, canonicalSubperiodRemovedArcKernel b m k (.bounded v) s (T.val⁻¹ - s) p *
    (∏ i, coldSingletonLocalizedHeatTest b h ψ (coldSingletonEndpoint (b.withParticles k) p i))
    ∂EndpointVolume (b.withParticles k)
  change f * ((n * z₀) * (q ^ k * L)) ≤ f * Q * (d * ((n * z₀) * L))
  apply le_of_eq
  calc
    _ = f * ((Q * d) * ((n * z₀) * L)) := by rw [hCancel]; ac_rfl
    _ = f * Q * (d * ((n * z₀) * L)) := by ac_rfl
end
end BoseEinstein
