import BoseEinstein.SparseFieldHardSphereRepulsiveSmoothing
import BoseEinstein.SparseFieldCommonTranslateMeshCap
import BoseEinstein.StaticProbeQuarterField

/-! The physical repulsive quarter-cell field on separated coarse cubes. -/
namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting OAI.HardSphere
open scoped ENNReal

noncomputable section

/-- The exact quarter-cell field includes its inverse-square coupling. -/
def sparseProbeQuarterField (L : SideLength) {n : ℕ} (S : Finset (Child n)) (ε : ℝ) :
    Torus L → ℝ :=
  let r := torusMeshWidth L n
  (coldProbeHalfRegion L S (torusMeshCenter L) (r / 4)).indicator (fun _ ↦ ε / r ^ 2)

theorem sparseProbeQuarterField_measurable (L : SideLength) {n : ℕ}
    (S : Finset (Child n)) (ε : ℝ) : Measurable (sparseProbeQuarterField L S ε) :=
  measurable_const.indicator (measurableSet_coldProbeHalfRegion _ _ _ _)

theorem sparseProbeQuarterField_nonneg (L : SideLength) {n : ℕ}
    (S : Finset (Child n)) {ε : ℝ} (hε : 0 ≤ ε) (x : Torus L) : 0 ≤ sparseProbeQuarterField L S ε x :=
  Set.indicator_nonneg (fun _ _ ↦ div_nonneg hε (sq_nonneg _)) x

theorem sparseProbeQuarterField_le (L : SideLength) {n : ℕ}
    (S : Finset (Child n)) {ε : ℝ} (hε : 0 ≤ ε) (x : Torus L) :
    sparseProbeQuarterField L S ε x ≤ ε / (torusMeshWidth L n) ^ 2 := by
  unfold sparseProbeQuarterField
  by_cases hx : x ∈ coldProbeHalfRegion L S (torusMeshCenter L) (torusMeshWidth L n / 4)
  · rw [indicator_of_mem hx]
  · rw [indicator_of_notMem hx]
    exact div_nonneg hε (sq_nonneg _)

theorem sparseProbeQuarterField_ae_continuousAt (L : SideLength) {n : ℕ}
    (S : Finset (Child n)) (ε : ℝ) :
    ∀ᵐ x ∂(volume : Measure (Torus L)), ContinuousAt (sparseProbeQuarterField L S ε) x :=
  ae_continuousAt_coldProbeHalfRegionIndicator _ _ _ _ _

theorem sparseProbeQuarterField_integral (L : SideLength) {n : ℕ}
    (hn : 0 < n) (S : Finset (Child n)) (ε : ℝ) :
    (∫ x, sparseProbeQuarterField L S ε x) = ε * (S.card : ℝ) * torusMeshWidth L n / 64 := by
  let r := torusMeshWidth L n
  let U := coldProbeHalfRegion L S (torusMeshCenter L) (r / 4)
  have hr : 0 < r := div_pos L.property (Nat.cast_pos.mpr hn)
  change (∫ x, U.indicator (fun _ ↦ ε / r ^ 2) x) = ε * (S.card : ℝ) * r / 64
  rw [integral_indicator (measurableSet_coldProbeHalfRegion _ _ _ _), integral_const]
  simp only [smul_eq_mul, measureReal_def, Measure.restrict_apply_univ]
  have hU : (volume : Measure (Torus L)).real U = (S.card : ℝ) * (r / 4) ^ 3 :=
    volume_real_coldProbeQuarterCells L hn S
  rw [← measureReal_def, hU]
  field_simp [hr.ne']
  ring

/-- The coarse count hypothesis is on the actual weighted density and excess,
with the field and its Gibbs normalization fixed. -/
def SparseProbeQuarterCoarseMass (b : Box) (a : SideLength) (T : Temperature)
    {n : ℕ} (S : Finset (Child n)) (ε μ u D : ℝ) (m : ℕ) : Prop :=
  let w := sparseProbeQuarterField b.side S ε
  let q := staticFieldSectorWeight b (.hardSphere a) T w (-1) μ
  let E := staticFieldSectorExcess b (.hardSphere a) T w (-1) μ
  ∀ (j : Fin (b.particles + 1)) (s : Finset (Child m)),
    (∑ c ∈ s, ∫⁻ y in torusMeshCell b.side c, ENNReal.ofReal (q j) *
      canonicalStaticFieldCutOneBodyDensity (b.withParticles j) (.hardSphere a) T w (-1) y) ≤
      (s.card : ℝ≥0∞) * ENNReal.ofReal (D * torusMeshWidth b.side m ^ 3) +
        ENNReal.ofReal (D * (q j * E j / u))

set_option maxHeartbeats 2900000 in
/-- The physical quarter field has a uniform common-translate cap in every tilted sector.
The same constant controls the sum of essential suprema over common translates
of the enlarged coarse cubes. -/
theorem exists_hardSphereQuarter_commonTranslateCap (M : ℝ) (hM : 0 ≤ M)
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
      let w := sparseProbeQuarterField b.side S ε
      let q := staticFieldSectorWeight b (.hardSphere a) T w (-1) μ
      let ρ (j : Fin (b.particles + 1)) (x : Torus b.side) := ENNReal.ofReal (q j) *
        canonicalStaticFieldCutOneBodyDensity (b.withParticles j) (.hardSphere a) T w (-1) x
      (∀ j (center : I → Torus b.side),
        (∀ i, torusDistance b.side (reference i) (center i) ≤ 3 * torusMeshWidth b.side m) →
        ∀ᵐ z ∂(volume : Measure (Torus b.side)), (∑ i, ρ j (z + center i)) ≤
          (Fintype.card I : ℝ≥0∞) * ENNReal.ofReal A) ∧
      (∀ j (probe : I → Set (Torus b.side)) (z : Torus b.side),
        (∀ i, MeasurableSet (probe i)) →
        (∀ i x, x ∈ probe i → torusDistance b.side (z + reference i) x ≤ 3 * torusMeshWidth b.side m) →
        (∑ i, essSup (ρ j) ((volume : Measure (Torus b.side)).restrict (probe i))) ≤
          (Fintype.card I : ℝ≥0∞) * ENNReal.ofReal A) := by
  obtain ⟨B, G, hB, hG, hSmoothing⟩ := exists_hardSphereRepulsiveGaussianBound M hM
  obtain ⟨A, hA, hMesh⟩ := exists_sparseField_commonTranslateCap_of_coarse hB hG
    (D := D * (1 + e)) (by positivity)
  refine ⟨A, hA, ?_⟩
  intro b a T hZ m n _ hn S K u ε μ hK hβ hSide hWidth hWidth' hu huK hε hμ hμK hSupport
    I _ reference hSep hCost hCoarse w q ρ
  let v := Interaction.hardSphere a
  let d := torusMeshWidth b.side m
  let h := (Fintype.card I : ℝ)
  let E := staticFieldSectorExcess b v T w (-1) μ
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hd : 0 < d := hK₀.trans_le hWidth
  have hw : Measurable w := sparseProbeQuarterField_measurable b.side S ε
  have hw₀ : ∀ x, 0 ≤ w x := sparseProbeQuarterField_nonneg b.side S hε
  have hwC : ∀ x, w x ≤ ε / (torusMeshWidth b.side n) ^ 2 := sparseProbeQuarterField_le b.side S hε
  have hwAbs (x : Torus b.side) : |w x| ≤ ε / (torusMeshWidth b.side n) ^ 2 :=
    (abs_of_nonneg (hw₀ x)).trans_le (hwC x)
  obtain ⟨l, hLo, hHi, hSmooth⟩ := hSmoothing b a T hZ hK hβ hSide hμ hμK hw
    (sparseProbeQuarterField_ae_continuousAt b.side S ε) hw₀ hwC
  have hρ (j : Fin (b.particles + 1)) : Measurable (ρ j) := by
    have h : Measurable (canonicalStaticFieldCutOneBodyDensity (b.withParticles j) v T w (-1)) :=
      Finset.measurable_fun_sum _ fun k _ ↦
      ((measurable_canonicalStaticFieldCutConfigurationDensity (b.withParticles j) v T hw (-1)).comp
        (splitRootConfiguration (b.withParticles j) k).symm.measurable).lintegral_prod_right'
    exact h.const_mul _
  have hCostBound (j : Fin (b.particles + 1)) : q j * E j ≤ e * h * K := by
    refine (staticFieldSectorWeight_mul_excess_le_density b v T hw hwAbs zero_le_one hw₀ μ j hZ hSupport).trans ?_
    rw [one_mul, show (∫ x, w x) = _ from sparseProbeQuarterField_integral b.side hn S ε]
    convert hCost using 1
    ring
  have hScale : u * K ^ 3 = K := by rw [pow_succ, ← mul_assoc, huK, one_mul]
  have hEnergy (j : Fin (b.particles + 1)) : D * (q j * E j / u) ≤ D * (e * h * d ^ 3) := by
    refine mul_le_mul_of_nonneg_left ((div_le_iff₀ hu).mpr ?_) hD
    have hComp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hK₀.le hWidth 3)
      (mul_nonneg (mul_nonneg he (Nat.cast_nonneg (Fintype.card I))) hu.le)
    have hEq : e * h * K = (e * h * u) * K ^ 3 := by rw [mul_assoc (e * h) u, hScale]
    rw [show e * h * d ^ 3 * u = (e * h * u) * d ^ 3 by ring]
    exact (hCostBound j).trans (hEq.trans_le hComp)
  refine hMesh b.side hK hSide hWidth hWidth' hLo hHi reference hSep ρ hρ hSmooth ?_
  intro j s hs
  have hCard : (s.card : ℝ≥0∞) ≤ (Fintype.card I : ℝ≥0∞) := by exact_mod_cast hs
  have hBound := (hCoarse j s).trans (add_le_add
    (mul_le_mul' hCard (le_rfl (a := ENNReal.ofReal (D * d ^ 3)))) (ENNReal.ofReal_le_ofReal (hEnergy j)))
  refine hBound.trans_eq ?_
  rw [← ENNReal.ofReal_natCast (Fintype.card I)]
  change ENNReal.ofReal h * ENNReal.ofReal (D * d ^ 3) + ENNReal.ofReal (D * (e * h * d ^ 3)) =
    ENNReal.ofReal h * ENNReal.ofReal (D * (1 + e) * d ^ 3)
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ h), ← ENNReal.ofReal_mul (by positivity : 0 ≤ h),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end
end BoseEinstein
