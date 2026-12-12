import BoseEinstein.SparseFieldHardSphereQuarterBalancedCaps
import BoseEinstein.SparseFieldCommonTranslateWideCap

/-! The exact tilted hard-sphere density on fixed multiples of the coarse cubes. -/
namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting OAI.HardSphere OAI.PeriodicCutoff
open scoped ENNReal

open private measurable_wholePeriodCutDensity from BoseEinstein.SparseFieldWholePeriodDensitySmoothing

noncomputable section

/-- Both readouts hold at the given fixed physical distance from each reference center. -/
def SparseProbeQuarterWideDensityCaps (b : Box) (a : SideLength) (T : Temperature)
    {n : ℕ} (S : Finset (Child n)) (ε μ distance : ℝ)
    {I : Type*} [Fintype I] (reference : I → Torus b.side) (A : ℝ) : Prop :=
  let v := Interaction.hardSphere a
  let w := sparseProbeQuarterField b.side S ε
  let q := staticFieldSectorWeight b v T w (-1) μ
  let ρ (j : Fin (b.particles + 1)) (x : Torus b.side) := ENNReal.ofReal (q j) *
    canonicalStaticFieldCutOneBodyDensity (b.withParticles j) v T w (-1) x
  (∀ j (center : I → Torus b.side), (∀ i, torusDistance b.side (reference i) (center i) ≤ distance) →
    ∀ᵐ z ∂(volume : Measure (Torus b.side)), (∑ i, ρ j (z + center i)) ≤
      (Fintype.card I : ℝ≥0∞) * ENNReal.ofReal A) ∧
  (∀ j (probe : I → Set (Torus b.side)) (z : Torus b.side),
    (∀ i, MeasurableSet (probe i)) →
    (∀ i x, x ∈ probe i → torusDistance b.side (z + reference i) x ≤ distance) →
    (∑ i, essSup (ρ j) ((volume : Measure (Torus b.side)).restrict (probe i))) ≤
      (Fintype.card I : ℝ≥0∞) * ENNReal.ofReal A)

set_option maxHeartbeats 2500000 in
/-- The coarse mass and the weighted exact quarter-field energy give the uniform
translation cap on any fixed enlargement of the healing scale. -/
theorem exists_hardSphereQuarter_commonTranslateWideCap (M R : ℝ) (hM : 0 ≤ M)
    {D e : ℝ} (hD : 0 ≤ D) (he : 0 ≤ e) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (b : Box) (a : SideLength) (T : Temperature)
      (_hZ : 0 < interactionPartitionFunction b (.hardSphere a) T)
      {m n : ℕ} [NeZero m] (_hn : 0 < n) (S : Finset (Child n)) {K u ε μ : ℝ},
      1 ≤ K → 1 ≤ T.val⁻¹ → 4 * K < b.side.val →
      K ≤ torusMeshWidth b.side m → torusMeshWidth b.side m ≤ 2 * K →
      0 < u → u * K ^ 2 = 1 → 0 ≤ ε → 0 ≤ μ → μ * K ^ 2 ≤ M →
      (∀ j : Fin (b.particles + 1),
        canonicalFreeEnergy b (.hardSphere a) T - μ * ((b.particles : ℝ) - j.val) ≤
          canonicalFreeEnergy (b.withParticles j) (.hardSphere a) T) →
      ∀ {I : Type*} [Fintype I] (reference : I → Torus b.side),
      (Pairwise fun i j ↦ 2 * torusMeshWidth b.side m < torusDistance b.side (reference i) (reference j)) →
      ε * b.density * (S.card : ℝ) * torusMeshWidth b.side n / 64 + T.val * Real.exp (-1) ≤
        e * (Fintype.card I : ℝ) * K →
      SparseProbeQuarterCoarseMass b a T S ε μ u D m →
      SparseProbeQuarterWideDensityCaps b a T S ε μ (R * K) reference A := by
  obtain ⟨B, G, hB, hG, hSmoothing⟩ := exists_hardSphereRepulsiveGaussianBound M hM
  obtain ⟨A, hA, hMesh⟩ := exists_sparseField_commonTranslateWideCap_of_coarse R hB hG
    (D := D * (1 + e)) (by positivity)
  refine ⟨A, hA, ?_⟩
  intro b a T hZ m n _ hn S K u ε μ hK hβ hSide hWidth hWidth' hu huK hε hμ hμK hSupport
    I _ reference hSep hCost hCoarse
  let v := Interaction.hardSphere a
  let w := sparseProbeQuarterField b.side S ε
  let q := staticFieldSectorWeight b v T w (-1) μ
  let E := staticFieldSectorExcess b v T w (-1) μ
  let ρ (j : Fin (b.particles + 1)) (x : Torus b.side) := ENNReal.ofReal (q j) *
    canonicalStaticFieldCutOneBodyDensity (b.withParticles j) v T w (-1) x
  let d := torusMeshWidth b.side m
  let h := (Fintype.card I : ℝ)
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hd : 0 < d := hK₀.trans_le hWidth
  have hw : Measurable w := sparseProbeQuarterField_measurable b.side S ε
  obtain ⟨l, hLo, hHi, hSmooth⟩ := hSmoothing b a T hZ hK hβ hSide hμ hμK hw
    (sparseProbeQuarterField_ae_continuousAt b.side S ε) (sparseProbeQuarterField_nonneg b.side S hε)
    (sparseProbeQuarterField_le b.side S hε)
  have hρ (j : Fin (b.particles + 1)) : Measurable (ρ j) :=
    (measurable_wholePeriodCutDensity (b.withParticles j) v T hw).const_mul _
  have hScale : u * K ^ 3 = K := by rw [pow_succ, ← mul_assoc, huK, one_mul]
  have hEnergy (j : Fin (b.particles + 1)) : D * (q j * E j / u) ≤ D * (e * h * d ^ 3) := by
    refine mul_le_mul_of_nonneg_left ((div_le_iff₀ hu).mpr ?_) hD
    have hCostBound : q j * E j ≤ e * h * K :=
      (staticFieldSectorWeight_mul_excess_le_quarterField b v T hn S hε μ hZ hSupport j).2.trans hCost
    have hComp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hK₀.le hWidth 3)
      (mul_nonneg (mul_nonneg he (Nat.cast_nonneg (Fintype.card I))) hu.le)
    have hEq : e * h * K = (e * h * u) * K ^ 3 := by rw [mul_assoc (e * h) u, hScale]
    rw [show e * h * d ^ 3 * u = (e * h * u) * d ^ 3 by ring]
    exact hCostBound.trans (hEq.trans_le hComp)
  refine hMesh b.side hK hSide hWidth hWidth' hLo hHi reference hSep ρ hρ hSmooth ?_
  intro j s hs
  have hCard : (s.card : ℝ≥0∞) ≤ (Fintype.card I : ℝ≥0∞) := by exact_mod_cast hs
  refine ((hCoarse j s).trans (add_le_add (mul_le_mul' hCard (le_rfl (a := ENNReal.ofReal (D * d ^ 3))))
    (ENNReal.ofReal_le_ofReal (hEnergy j)))).trans_eq ?_
  rw [← ENNReal.ofReal_natCast (Fintype.card I)]
  change ENNReal.ofReal h * ENNReal.ofReal (D * d ^ 3) + ENNReal.ofReal (D * (e * h * d ^ 3)) =
    ENNReal.ofReal h * ENNReal.ofReal (D * (1 + e) * d ^ 3)
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ h), ← ENNReal.ofReal_mul (by positivity : 0 ≤ h),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

set_option maxHeartbeats 2500000 in
/-- The physical wide cap with constants uniform over balanced lists and all
actual sectors, conditional on the native coarse comparison outputs. -/
theorem exists_hardSphereQuarter_balanced_wideDensityCaps_of_comparisonAuxiliary
    (radius : ℝ) {β₀ D M R C ε₀ ν : ℝ} (hβ₀ : 0 < β₀) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hR : 0 ≤ R) (hC : 0 ≤ C) (hε₀ : 0 ≤ ε₀) (hν : ν ≤ 1) :
    ∃ l₀ u₀ A : ℝ, 0 < l₀ ∧ l₀ < 1 ∧ 0 < u₀ ∧ 0 ≤ A ∧
      ∀ (b : Box) (a H : SideLength) (T : Temperature)
        (_hZ : 0 < interactionPartitionFunction b (.hardSphere a) T)
        {n m : ℕ} [NeZero m] (_hn : 0 < n) (S : Finset (Child n)) {ε μ u K : ℝ}
        (_hH : H.val = 24 * K) (hu : 0 < u),
      u ≤ u₀ → u ≤ (l₀ / 2) ^ 2 → u / 2 ≤ l₀ / 4 → u ≤ a.val →
      1 ≤ T.val⁻¹ → β₀ ≤ T.val⁻¹ / rescaledKineticCoefficient → 4 * K < b.side.val →
      1 ≤ K → K ≤ torusMeshWidth b.side m → torusMeshWidth b.side m ≤ 2 * K → u * K ^ 2 = 1 →
      0 ≤ μ → μ * K ^ 2 ≤ M → 0 ≤ ε → ε ≤ ε₀ →
      b.density ≤ R → torusMeshWidth b.side n ≤ K →
      (∀ j : Fin (b.particles + 1),
        canonicalFreeEnergy b (.hardSphere a) T - μ * ((b.particles : ℝ) - j.val) ≤
          canonicalFreeEnergy (b.withParticles j) (.hardSphere a) T) →
      ∀ {I : Type*} [Fintype I] [Nonempty I] (reference : I → Torus b.side),
        (Pairwise fun i j ↦ 2 * torusMeshWidth b.side m < torusDistance b.side (reference i) (reference j)) →
      (S.card : ℝ) ≤ (Fintype.card I : ℝ) * C * (K / torusMeshWidth b.side n) ^ ν →
      let w := sparseProbeQuarterField b.side S ε
      let E := staticFieldSectorExcess b (.hardSphere a) T w (-1) μ
      (∀ (j : Fin (b.particles + 1)) (U : SectorSpectralTrial (b.withParticles j) (.hardSphere a)),
        0 < j.val →
        E j = U.energy - T.val * U.entropy - canonicalFreeEnergy b (.hardSphere a) T +
          μ * ((b.particles : ℝ) - j.val) →
        HardSphereCoarseComparisonAuxiliary U H (T.val⁻¹ / rescaledKineticCoefficient) K l₀ D (E j) m hu) →
      SparseProbeQuarterWideDensityCaps b a T S ε μ (radius * K) reference A := by
  obtain ⟨l₀, D', u₀, hl₀, hl₁, hD', hu₀, hCount⟩ :=
    exists_sparseProbeQuarterCoarseMass_of_comparisonAuxiliary hβ₀ hD
  let e := ε₀ * R * C / 64 + 1
  obtain ⟨A, hA, hCap⟩ := exists_hardSphereQuarter_commonTranslateWideCap M radius hM hD' (e := e) (by positivity)
  refine ⟨l₀, u₀, A, hl₀, hl₁, hu₀, hA, ?_⟩
  intro b a H T hZ n m _ hn S ε μ u K hH hu hu' hul hRad ha hβ hβ' hSide hK hWidth hWidth' hScale
    hμ hμK hε hε' hρ hRadK hSupport I _ _ reference hSep hCard w E hAux
  have hScale' : u * K ^ 3 = K := by rw [pow_succ, ← mul_assoc, hScale, one_mul]
  have hh : (1 : ℝ) ≤ (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos (α := I)
  have hCost := quarterFieldCost_le_coarseEnergy_of_balanced b T hn S hε hε' hν hR hC
    hK hh hRadK hβ hρ hCard
  exact hCap b a T hZ hn S hK hβ hSide hWidth hWidth' hu hScale hε hμ hμK hSupport
    reference hSep hCost
    (hCount b a H T hZ S hε hH hu hu' hul hRad ha hβ' hK hWidth hWidth' hScale' hSupport hAux)

/-- Every point in a concentric triple cube is within three original side
lengths of its center in the periodic Euclidean metric. -/
theorem torusDistance_le_threeSide_of_mem_tripleCube (L : SideLength) (center : Torus L)
    {H : ℝ} (hH : 0 ≤ H) {x : Torus L} (hx : x ∈ box L.val (3 * H / 2) center) :
    torusDistance L center x ≤ 3 * H := by
  have hCoord (i : Fin 3) : dist (center i) (x i) ≤ 3 * H / 2 := by
    rw [dist_comm]
    exact Metric.mem_closedBall.mp (mem_univ_pi.mp hx i)
  rw [torusDistance]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ ∑ _i : Fin 3, (3 * H / 2) ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ dist_nonneg (hCoord i) 2
    _ ≤ _ := by rw [Fin.sum_univ_three]; nlinarith only [sq_nonneg H]

/-- Literal summed essential supremum over common translates of the
concentric triple coarse cubes. -/
theorem SparseProbeQuarterWideDensityCaps.sum_essSup_tripleCubes
    {b : Box} {a : SideLength} {T : Temperature} {n : ℕ} {S : Finset (Child n)}
    {ε μ distance A : ℝ} {I : Type*} [Fintype I] {reference : I → Torus b.side}
    (h : SparseProbeQuarterWideDensityCaps b a T S ε μ distance reference A)
    {H : ℝ} (hH : 0 ≤ H) (hRoom : 3 * H ≤ distance)
    (j : Fin (b.particles + 1)) (z : Torus b.side) :
    let v := Interaction.hardSphere a
    let w := sparseProbeQuarterField b.side S ε
    let q := staticFieldSectorWeight b v T w (-1) μ
    let ρ (x : Torus b.side) := ENNReal.ofReal (q j) *
      canonicalStaticFieldCutOneBodyDensity (b.withParticles j) v T w (-1) x
    (∑ i, essSup ρ ((volume : Measure (Torus b.side)).restrict
      (box b.side.val (3 * H / 2) (z + reference i)))) ≤
      (Fintype.card I : ℝ≥0∞) * ENNReal.ofReal A := by
  intro v w q ρ
  let probe (i : I) := box b.side.val (3 * H / 2) (z + reference i)
  exact h.2 j probe z (fun _ ↦ MeasurableSet.univ_pi fun _ ↦ Metric.isClosed_closedBall.measurableSet)
    (fun i x hx ↦ (torusDistance_le_threeSide_of_mem_tripleCube b.side (z + reference i) hH hx).trans hRoom)

end
end BoseEinstein
