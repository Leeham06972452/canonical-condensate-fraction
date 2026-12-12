import BoseEinstein.SparseFieldHardSphereQuarterWideCaps
import BoseEinstein.SparseFieldBoundedColdRepulsiveUniform

/-! Uniform translated caps for the physical bounded-repulsion quarter field. -/

namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting OAI.HardSphere
open scoped ENNReal

open private measurable_wholePeriodCutDensity from BoseEinstein.SparseFieldWholePeriodDensitySmoothing

noncomputable section

set_option maxHeartbeats 2000000 in
/-- The bounded-repulsion density has one common healing-scale smoothing time for all
repulsively tilted sectors, whether the period is shorter or longer than the healing time. -/
theorem exists_boundedRepulsiveGaussianBound (M : ℝ) :
    ∃ B G : ℝ, 0 ≤ B ∧ 0 ≤ G ∧
      ∀ (b : Box) (a : BoundedRepulsion) (T : Temperature)
        (_hZ : 0 < interactionPartitionFunction b (.bounded a) T) {K μ : ℝ},
        1 ≤ K → 1 ≤ T.val⁻¹ → 4 * K < b.side.val → 0 ≤ μ → μ * K ^ 2 ≤ M →
        ∀ {w : Torus b.side → ℝ}, Measurable w → (∀ᵐ x ∂volume, ContinuousAt w x) →
          (∀ x, 0 ≤ w x) → ∀ {C : ℝ}, (∀ x, w x ≤ C) →
        let q := staticFieldSectorWeight b (.bounded a) T w (-1) μ
        let ρ (j : Fin (b.particles + 1)) (x : Torus b.side) := ENNReal.ofReal (q j) *
          canonicalStaticFieldCutOneBodyDensity (b.withParticles j) (.bounded a) T w (-1) x
        ∃ l : ℝ, K ^ 2 / 4 ≤ l ∧ l ≤ K ^ 2 ∧
          ∀ j : Fin (b.particles + 1), ∃ bath : Fin 2 → Fin (b.particles + 1), ∀ᵐ x ∂volume,
            ρ j x ≤ ENNReal.ofReal B + ENNReal.ofReal G *
              ∑ k : Fin 2, ∫⁻ y, freeTorusHeatKernel b.side l x y * ρ (bath k) y := by
  obtain ⟨B₁, G₁, hB₁, hG₁, hWhole⟩ := exists_wholePeriodRepulsiveGaussianBound M
  obtain ⟨B₂, G₂, hB₂, hG₂, hDyadic⟩ := exists_boundedColdRepulsiveGaussianSmoothing_of_charge M
  refine ⟨max B₁ B₂, max G₁ G₂, hB₁.trans (le_max_left _ _), hG₁.trans (le_max_left _ _), ?_⟩
  intro b a T hZ K μ hK hβ hSide hμ hμK w hw hwc hw₀ C hwC q ρ
  by_cases hTime : T.val⁻¹ ≤ K ^ 2
  · obtain ⟨l, hlo, hhi, h⟩ := hWhole b (.bounded a) T hZ hK hβ hTime hSide hμ hμK hw hw₀ hwC
    refine ⟨l, by linarith only [hlo, sq_nonneg K], hhi, fun j ↦ ?_⟩
    obtain ⟨bath, hbath⟩ := h j
    exact ⟨bath, hbath.mono fun x hx ↦ hx.trans
      (add_le_add (ENNReal.ofReal_le_ofReal (le_max_left _ _))
        (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl))⟩
  · obtain ⟨l, hlo, hhi, h⟩ := hDyadic b a T hK (le_of_not_ge hTime) hSide μ hμ hμK hw hwc hw₀ hwC
    refine ⟨l, hlo, hhi, fun j ↦ ?_⟩
    obtain ⟨bath, hbath⟩ := h j
    exact ⟨bath, hbath.mono fun x hx ↦ hx.trans
      (add_le_add (ENNReal.ofReal_le_ofReal (le_max_right _ _))
        (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _)) le_rfl))⟩


/-- The coarse count hypothesis is on the actual weighted density and excess,
with the field and its Gibbs normalization fixed. -/
def BoundedQuarterCoarseMass (b : Box) (a : BoundedRepulsion) (T : Temperature)
    {n : ℕ} (S : Finset (Child n)) (ε μ u D : ℝ) (m : ℕ) : Prop :=
  let w := sparseProbeQuarterField b.side S ε
  let q := staticFieldSectorWeight b (.bounded a) T w (-1) μ
  let E := staticFieldSectorExcess b (.bounded a) T w (-1) μ
  ∀ (j : Fin (b.particles + 1)) (s : Finset (Child m)),
    (∑ c ∈ s, ∫⁻ y in torusMeshCell b.side c, ENNReal.ofReal (q j) *
      canonicalStaticFieldCutOneBodyDensity (b.withParticles j) (.bounded a) T w (-1) y) ≤
      (s.card : ℝ≥0∞) * ENNReal.ofReal (D * torusMeshWidth b.side m ^ 3) +
        ENNReal.ofReal (D * (q j * E j / u))

/-- Both readouts hold at the given fixed physical distance from each reference center. -/
def BoundedQuarterWideDensityCaps (b : Box) (a : BoundedRepulsion) (T : Temperature)
    {n : ℕ} (S : Finset (Child n)) (ε μ distance : ℝ)
    {I : Type*} [Fintype I] (reference : I → Torus b.side) (A : ℝ) : Prop :=
  let v := Interaction.bounded a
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
theorem exists_boundedQuarter_commonTranslateWideCap (M R : ℝ)
    {D e : ℝ} (hD : 0 ≤ D) (he : 0 ≤ e) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (b : Box) (a : BoundedRepulsion) (T : Temperature)
      (_hZ : 0 < interactionPartitionFunction b (.bounded a) T)
      {m n : ℕ} [NeZero m] (_hn : 0 < n) (S : Finset (Child n)) {K u ε μ : ℝ},
      1 ≤ K → 1 ≤ T.val⁻¹ → 4 * K < b.side.val →
      K ≤ torusMeshWidth b.side m → torusMeshWidth b.side m ≤ 2 * K →
      0 < u → u * K ^ 2 = 1 → 0 ≤ ε → 0 ≤ μ → μ * K ^ 2 ≤ M →
      (∀ j : Fin (b.particles + 1),
        canonicalFreeEnergy b (.bounded a) T - μ * ((b.particles : ℝ) - j.val) ≤
          canonicalFreeEnergy (b.withParticles j) (.bounded a) T) →
      ∀ {I : Type*} [Fintype I] (reference : I → Torus b.side),
      (Pairwise fun i j ↦ 2 * torusMeshWidth b.side m < torusDistance b.side (reference i) (reference j)) →
      ε * b.density * (S.card : ℝ) * torusMeshWidth b.side n / 64 + T.val * Real.exp (-1) ≤
        e * (Fintype.card I : ℝ) * K →
      BoundedQuarterCoarseMass b a T S ε μ u D m →
      BoundedQuarterWideDensityCaps b a T S ε μ (R * K) reference A := by
  obtain ⟨B, G, hB, hG, hSmoothing⟩ := exists_boundedRepulsiveGaussianBound M
  obtain ⟨A, hA, hMesh⟩ := exists_sparseField_commonTranslateWideCap_of_coarse R hB hG
    (D := D * (1 + e)) (by positivity)
  refine ⟨A, hA, ?_⟩
  intro b a T hZ m n _ hn S K u ε μ hK hβ hSide hWidth hWidth' hu huK hε hμ hμK hSupport
    I _ reference hSep hCost hCoarse
  let v := Interaction.bounded a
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

end
end BoseEinstein
