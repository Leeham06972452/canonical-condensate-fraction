import BoseEinstein.ColdCutSparseEnvelopeBound
import BoseEinstein.ColdGraphPhysicalProbe
import BoseEinstein.ColdGraphShiftedGeometricRate

/-! # The physical Gaussian cover and its shifted degree series -/

namespace BoseEinstein

open MeasureTheory OAI.HardSphere
open scoped ENNReal
open private sqrt_coldCoverGaussianProfile from BoseEinstein.ColdGraphPhysicalProbe

noncomputable section

/-- The pressure normalization is the full-sector denominator times
the compensating bath Boltzmann factor at the number of removed labels. -/
theorem ofReal_coldCutSectorFugacityRatio_remove (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T) (μ : ℝ) {k : ℕ} (hk : k ≤ b.particles) :
    ENNReal.ofReal (coldCutSectorFugacityRatio b v T μ (b.particles - k)) =
      ENNReal.ofReal (Real.exp (-T.val⁻¹ * μ * k)) *
        ((ENNReal.ofReal (interactionPartitionFunction b v T))⁻¹ *
          ENNReal.ofReal (interactionPartitionFunction (b.withParticles (b.particles - k)) v T)) := by
  unfold coldCutSectorFugacityRatio
  rw [Nat.cast_sub hk, sub_sub_cancel_left, ENNReal.ofReal_div_of_pos hZ,
    ENNReal.ofReal_mul (Real.exp_nonneg _)]
  have hExp : μ * -(k : ℝ) / T.val = -T.val⁻¹ * μ * k := by ring
  rw [hExp, div_eq_mul_inv]
  ac_rfl

set_option maxHeartbeats 2300000 in
/-- A single pressure estimate on the physical sparse cover at the
doubled activity controls every Gaussian localized degree. The ring
mass is proportional to the physical cover cardinality times `r³`. -/
theorem canonicalColdCloseKernelCoefficient_le_shifted_sparseCover {ι : Type*} [Fintype ι] [Nonempty ι]
    (b : Box) (a : {a : ℝ // 0 < a}) (T : Temperature) (center : ι → Torus b.side)
    {s h : ℝ} (hs : 0 < s) (hShort : s < T.val⁻¹) (hh : 0 < h)
    {c K t r : ℝ} (hc : 0 < c) (hK : 0 < K) (ht : 0 < t) (hr : 0 < r) (htK : t ≤ K * r ^ 2)
    (radiusFactor μ : ℝ) (q : ℝ≥0∞)
    {θ M E : ℝ} (hθ : 0 ≤ θ) (hθSmall : θ ≤ 1 / 2) (hM : 0 ≤ M)
    (hCharge : ENNReal.ofReal (Real.exp (s * μ)) * q ≤ (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal θ)
    (hHeat : ∀ x y, freeTorusHeatKernel b.side (h + h) x y ≤ ENNReal.ofReal M)
    (hZ : 0 < interactionPartitionFunction b (.hardSphere a) T)
    (hBath : ∀ j ≤ b.particles, 0 < interactionPartitionFunction (b.withParticles j) (.hardSphere a) T)
    (hCut : ∀ j ≤ b.particles,
      let B := b.withParticles j
      let D := Real.exp (radiusFactor + 1 / (4 * ((c / 2) / K)))
      ENNReal.ofReal (coldCutSectorFugacityRatio b (.hardSphere a) T μ j) *
        (∫⁻ X, ENNReal.ofReal (Real.exp ((2 * θ * D) * cutFieldSum B
            (sparseTorusEnvelopeReal b.side r center) X)) ∂canonicalCutLaw B (.hardSphere a) T) ≤
          ENNReal.ofReal (Real.exp E)) :
    let ψ := coldCoverGaussianProfile b.side center (radiusFactor * r) c t
    let A := Real.exp (radiusFactor + 1 / (4 * ((c / 2) / K))) * ((Fintype.card ι : ℝ) * (6 * r) ^ 3)
    ∀ k ≤ b.particles, canonicalColdCloseKernelCoefficient b (.hardSphere a) T s h ψ q k ≤
      ((2 : ℝ≥0∞)⁻¹) ^ k * ENNReal.ofReal (Real.exp (θ * M * A + 2 * (θ * M) * (θ * A) + E)) := by
  intro ψ A k hk
  let D := Real.exp (radiusFactor + 1 / (4 * ((c / 2) / K)))
  let B := b.withParticles (b.particles - k)
  let v := Interaction.hardSphere a
  have hD : 0 ≤ D := Real.exp_nonneg _
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hψ : Measurable ψ := measurable_coldCoverGaussianProfile b.side center (radiusFactor * r) c t
  have hψB : ∀ x, ψ x ≤ 1 := coldCoverGaussianProfile_le_one b.side center (radiusFactor * r) hc.le ht.le
  have hMass : (∫⁻ x, ENNReal.ofReal (Real.sqrt (ψ x))) ≤ ENNReal.ofReal A := by
    simp_rw [ψ, sqrt_coldCoverGaussianProfile]
    rw [ENNReal.ofReal_mul hD, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    exact lintegral_coldCoverGaussian_le b.side center (half_pos hc) hK ht hr htK radiusFactor
  have hFullOne : coldCutSectorFugacityRatio b (.hardSphere a) T μ b.particles = 1 := by
    have hSelf : b.withParticles b.particles = b := by cases b; rfl
    rw [coldCutSectorFugacityRatio, hSelf, sub_self, mul_zero, zero_div, Real.exp_zero, one_mul, div_self hZ.ne']
  have hCutFull := hCut b.particles le_rfl
  have hFull (n : ℕ) (hn : n = b.particles) :
      (∫⁻ X, ENNReal.ofReal (Real.exp ((2 * θ * D) * cutFieldSum (b.withParticles n)
          (sparseTorusEnvelopeReal b.side r center) X)) ∂canonicalCutLaw (b.withParticles n) v T) ≤
        ENNReal.ofReal (Real.exp E) := by
    subst n
    simpa only [hFullOne, ENNReal.ofReal_one, one_mul] using hCutFull
  have hCutN : (∫⁻ X, ENNReal.ofReal (Real.exp (θ * cutFieldSum b (fun x ↦ Real.sqrt (ψ x)) X))
      ∂canonicalCutLaw b v T) ≤ ENNReal.ofReal (Real.exp E) := by
    refine le_trans ?_ (hFull b.particles rfl)
    exact le_trans (lintegral_mono fun X ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith) (Finset.sum_nonneg (fun _ _ ↦ Real.sqrt_nonneg _)))))
      (canonicalCut_coldCoverGaussian_le_sparseEnvelope b v T center hc hK ht hr (by positivity : 0 ≤ 2 * θ)
        htK radiusFactor)
  have hCutA : (ENNReal.ofReal (Real.exp (-T.val⁻¹ * μ * k)) *
      ((ENNReal.ofReal (interactionPartitionFunction b v T))⁻¹ * ENNReal.ofReal (interactionPartitionFunction B v T))) *
      (∫⁻ X, ENNReal.ofReal (Real.exp ((2 * θ) * cutFieldSum B (fun x ↦ Real.sqrt (ψ x)) X))
        ∂canonicalCutLaw B v T) ≤ ENNReal.ofReal (Real.exp E) := by
    rw [← ofReal_coldCutSectorFugacityRatio_remove b v T hZ μ hk]
    exact (mul_le_mul' le_rfl (canonicalCut_coldCoverGaussian_le_sparseEnvelope B v T center
      hc hK ht hr (by positivity : 0 ≤ 2 * θ) htK radiusFactor)).trans (hCut _ (Nat.sub_le _ _))
  have hBound := canonicalColdCloseKernelCoefficient_le_shifted_geometric b a T k hk hs hShort hh hψ hψB μ q
    hθ hθSmall hM hA hCharge hHeat hMass hZ (hBath _ (Nat.sub_le _ _)) hCutN hCutA
  have hRing₀ : 0 ≤ θ * M * A + 2 * (θ * M) * (θ * A) := by positivity
  rw [max_eq_right (le_add_of_nonneg_left hRing₀)] at hBound
  exact hBound

/-- The smooth sparse-field estimate supplies the cut hypothesis of
every localized kernel degree from one enlarged-scale pressure cap. -/
theorem canonicalColdCloseKernelCoefficient_le_shifted_sparsePressure {ι : Type*} [Fintype ι] [Nonempty ι]
    (b : Box) (a : {a : ℝ // 0 < a}) (T : Temperature) (center : ι → Torus b.side)
    {s h : ℝ} (hs : 0 < s) (hShort : s < T.val⁻¹) (hh : 0 < h)
    {c K t r : ℝ} (hc : 0 < c) (hK : 0 < K) (ht : 0 < t) (hr : 0 < r) (htK : t ≤ K * r ^ 2)
    (radiusFactor μ : ℝ) (q : ℝ≥0∞)
    {θ M C ε mass : ℝ} (hθ : 0 ≤ θ) (hθSmall : θ ≤ 1 / 2) (hM : 0 ≤ M) (hC : 0 < C) (hε : 0 < ε)
    (hCharge : ENNReal.ofReal (Real.exp (s * μ)) * q ≤ (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal θ)
    (hHeat : ∀ x y, freeTorusHeatKernel b.side (h + h) x y ≤ ENNReal.ofReal M)
    (hZ : 0 < interactionPartitionFunction b (.hardSphere a) T)
    (hBath : ∀ j ≤ b.particles, 0 < interactionPartitionFunction (b.withParticles j) (.hardSphere a) T)
    (hSupport : ∀ j ≤ b.particles,
      canonicalFreeEnergy b (.hardSphere a) T - μ * ((b.particles : ℝ) - j) ≤
        canonicalFreeEnergy (b.withParticles j) (.hardSphere a) T)
    (hBroad : ∀ x, sparseTorusEnvelopeReal b.side ((Real.pi / 2) * r) center x ≤ C / Real.exp 1)
    (hSmall : let τ := 2 * θ * Real.exp (radiusFactor + 1 / (4 * ((c / 2) / K)))
      Real.exp 1 * (Real.pi / 2) ^ 2 / ε * (T.val * τ * r ^ 2 + (3 * C / 4) * τ ^ 2) ≤ 1 / 2)
    (hPressure : let R := (Real.pi / 2) * r
      T.val * Real.log (staticFieldMaxSectorRatio b (.hardSphere a) T
        (fun x ↦ (ε / R ^ 2) * sparseTorusEnvelopeReal b.side R center x) 1 μ) ≤ ε / R ^ 2 * mass) :
    let ψ := coldCoverGaussianProfile b.side center (radiusFactor * r) c t
    let D := Real.exp (radiusFactor + 1 / (4 * ((c / 2) / K)))
    let A := D * ((Fintype.card ι : ℝ) * (6 * r) ^ 3)
    let Y := θ * M * A + 2 * (θ * M) * (θ * A) + 2 * Real.exp 1 * (2 * θ * D) * mass
    ∀ k ≤ b.particles, canonicalColdCloseKernelCoefficient b (.hardSphere a) T s h ψ q k ≤
      ((2 : ℝ≥0∞)⁻¹) ^ k * ENNReal.ofReal (Real.exp Y) := by
  intro ψ D A Y
  exact canonicalColdCloseKernelCoefficient_le_shifted_sparseCover b a T center hs hShort hh hc hK ht hr htK
    radiusFactor μ q hθ hθSmall hM hCharge hHeat hZ hBath (fun j hj ↦
      canonicalHardSphereCut_sparseEnvelope_le b a T hZ hBath μ hSupport center hr hC hε
        (by dsimp [D]; positivity : 0 ≤ 2 * θ * D) hBroad hSmall hPressure hj)

/-- An actual nonnegative score with the localized singleton bridge
majorant has the same degree bound as the physical removed-arc kernel. -/
theorem canonicalNativeColdUnorderedScoreCoefficient_le_closeKernel
    (b : Box) (v : Interaction) (T : Temperature) (α : Set.Icc (0 : ℝ) 1)
    {s : ℝ} (hs : 0 < s) (hShort : s < T.val⁻¹ / 2)
    {F : ConfigurationPath 1 b.side → ℝ} (hF : Measurable F)
    (h : ℝ) {ψ : Torus b.side → ℝ} (hψ : Measurable ψ) (q : ℝ≥0∞)
    (hBridge : ∀ p, bridgeEndpointKernel (b.withParticles 1) s
      (fun ω ↦ ENNReal.ofReal (Real.exp (F ω) - 1)) p ≤ q * coldSingletonLocalizedHeatTest b h ψ p)
    (k : ℕ) (hk : k ≤ b.particles) :
    canonicalNativeColdUnorderedScoreCoefficient b v T α s hs hShort k F ≤
      canonicalColdCloseKernelCoefficient b v T s h ψ q k := by
  let U := coldSingletonLocalizedHeatTest b h ψ
  have hN := Nat.sub_add_cancel hk
  have hMajor := canonicalNativeColdUnorderedScoreCoefficient_le_endpointMajorant b (b.particles - k) k v T α s
    hs hShort hF (fun p ↦ q * U p) hBridge
  dsimp only at hMajor
  rw [hN] at hMajor
  refine hMajor.trans_eq ?_
  congr 2
  simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← mul_assoc]
  simp_rw [show ∀ p : LabelledEndpoints (b.withParticles k),
    canonicalSubperiodRemovedArcKernel b (b.particles - k) k v s (T.val⁻¹ - s) p * q ^ k *
      (∏ i, U (coldSingletonEndpoint (b.withParticles k) p i)) =
      q ^ k * (canonicalSubperiodRemovedArcKernel b (b.particles - k) k v s (T.val⁻¹ - s) p *
        (∏ i, U (coldSingletonEndpoint (b.withParticles k) p i))) from fun _ ↦ by ac_rfl]
  have hEnd (i : Fin k) : Measurable (fun p : LabelledEndpoints (b.withParticles k) ↦
      coldSingletonEndpoint (b.withParticles k) p i) :=
    (measurable_pi_iff.mpr fun _ ↦ (measurable_pi_apply i).comp measurable_fst).prodMk
      (measurable_pi_iff.mpr fun _ ↦ (measurable_pi_apply i).comp measurable_snd)
  have hIntegrand := (measurable_canonicalSubperiodRemovedArcKernel b (b.particles - k) k v s (T.val⁻¹ - s)).mul
    (Finset.measurable_fun_prod (Finset.univ : Finset (Fin k)) fun i _ ↦
      (measurable_coldSingletonLocalizedHeatTest b h hψ).comp (hEnd i))
  exact lintegral_const_mul _ hIntegrand

/-- Summing the physical score expansion costs at most a factor of two
over the geometric coefficient bound. -/
theorem lintegral_canonicalNativeColdArcScore_le_of_closeKernelGeometric
    (b : Box) (v : Interaction) (T : Temperature) (α : Set.Icc (0 : ℝ) 1)
    {s : ℝ} (hs : 0 < s) (hShort : s < T.val⁻¹ / 2)
    {F : ConfigurationPath 1 b.side → ℝ} (hF : Measurable F) (hF₀ : ∀ ω, 0 ≤ F ω)
    (h : ℝ) {ψ : Torus b.side → ℝ} (hψ : Measurable ψ) (q : ℝ≥0∞)
    (hBridge : ∀ p, bridgeEndpointKernel (b.withParticles 1) s
      (fun ω ↦ ENNReal.ofReal (Real.exp (F ω) - 1)) p ≤ q * coldSingletonLocalizedHeatTest b h ψ p)
    (Y : ℝ) (hDegree : ∀ k ≤ b.particles, canonicalColdCloseKernelCoefficient b v T s h ψ q k ≤
      ((2 : ℝ≥0∞)⁻¹) ^ k * ENNReal.ofReal (Real.exp Y)) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (canonicalColdArcTotalScore b F ω))
      ∂(freePathLaw b.particles b.side s).withDensity (canonicalSubperiodArcDensity b v T s)) ≤
        ENNReal.ofReal (Real.exp (Y + Real.log 2)) :=
  lintegral_canonicalSubperiodArcDensity_expScore_le_of_geometricCoefficients b v T α s hs hShort hF hF₀ Y
    (fun k hk ↦ (canonicalNativeColdUnorderedScoreCoefficient_le_closeKernel b v T α hs hShort hF h hψ q
      hBridge k hk).trans (hDegree k hk))

end
end BoseEinstein
