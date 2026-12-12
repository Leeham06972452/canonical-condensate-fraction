import BoseEinstein.WarmSparseWholePeriodSmoothing
import BoseEinstein.SparseFieldBoundedQuarterWideCaps
import BoseEinstein.SparseFieldHardSphereQuarterWideCaps

/-! Uniform repulsive quarter-field caps at any positive warm clock. -/

namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting OAI.HardSphere
open scoped ENNReal
open private measurable_wholePeriodCutDensity from BoseEinstein.SparseFieldWholePeriodDensitySmoothing
open private sparseField_torusDistance_add_right from BoseEinstein.SparseFieldTorusGrowthMesh
open private quarterField_scaledCost_le from BoseEinstein.SparseFieldQuarterWeightedEnergy

noncomputable section

/-- The weighted coarse occupancy for either physical repulsive interaction. -/
def WarmQuarterCoarseMass (b : Box) (v : Interaction) (T : Temperature)
    {n : ℕ} (S : Finset (Child n)) (ε μ u D : ℝ) (m : ℕ) : Prop :=
  match v with
  | .hardSphere a => SparseProbeQuarterCoarseMass b a T S ε μ u D m
  | .bounded a => BoundedQuarterCoarseMass b a T S ε μ u D m

/-- Both warm interactions use the same common translates of the healing cubes. -/
def WarmQuarterWideDensityCaps (b : Box) (v : Interaction) (T : Temperature)
    {n : ℕ} (S : Finset (Child n)) (ε μ distance : ℝ)
    {I : Type*} [Fintype I] (reference : I → Torus b.side) (A : ℝ) : Prop :=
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

private theorem warmQuarter_sum_le_of_productSlices {I J Q : Type*}
    [Fintype I] [Fintype J] [Fintype Q] (e : Q × I ≃ J)
    (f : J → ℝ≥0∞) {A : ℝ≥0∞}
    (hSlice : ∀ q, (∑ i : I, f (e (q, i))) ≤ (Fintype.card I : ℝ≥0∞) * A) :
    (∑ i : J, f i) ≤ (Fintype.card J : ℝ≥0∞) * A := by
  classical
  have hCard : Fintype.card J = Fintype.card Q * Fintype.card I :=
    (Fintype.card_congr e).symm.trans (Fintype.card_prod Q I)
  calc
    _ = ∑ q : Q, ∑ i : I, f (e (q, i)) := by rw [← e.sum_comp f, Fintype.sum_prod_type]
    _ ≤ ∑ _ : Q, (Fintype.card I : ℝ≥0∞) * A := Finset.sum_le_sum fun _ _ ↦ hSlice _
    _ = _ := by simp [hCard, nsmul_eq_mul, mul_assoc]

/-- Every fine-site fiber of a balanced layout uses the same coarse cap.
Summing across the fibers preserves its per-site constant. -/
theorem WarmQuarterWideDensityCaps.of_balancedRefinement
    (b : Box) (v : Interaction) (T : Temperature)
    {n : ℕ} (S : Finset (Child n)) {ε μ A distance near localRadius : ℝ}
    {I J Q : Type*} [Fintype I] [Fintype J] [Fintype Q]
    (coarse : I → Torus b.side) (fine : J → Torus b.side) (e : Q × I ≃ J)
    (hNear : ∀ q i, torusDistance b.side (coarse i) (fine (e (q, i))) ≤ near)
    (hRadius : near + localRadius ≤ distance)
    (hCap : WarmQuarterWideDensityCaps b v T S ε μ distance coarse A) :
    WarmQuarterWideDensityCaps b v T S ε μ localRadius fine A := by
  classical
  let w := sparseProbeQuarterField b.side S ε
  let q := staticFieldSectorWeight b v T w (-1) μ
  let ρ (j : Fin (b.particles + 1)) (x : Torus b.side) := ENNReal.ofReal (q j) *
    canonicalStaticFieldCutOneBodyDensity (b.withParticles j) v T w (-1) x
  refine ⟨?_, ?_⟩
  · intro j center hCenter
    have hSlice (k : Q) := hCap.1 j (fun i ↦ center (e (k, i))) fun i ↦
      ((torusDistance_triangle b.side (coarse i) (fine (e (k, i))) (center (e (k, i)))).trans
        (add_le_add (hNear k i) (hCenter (e (k, i))))).trans hRadius
    filter_upwards [eventually_all.2 hSlice] with z hz
    exact warmQuarter_sum_le_of_productSlices e (fun i ↦ ρ j (z + center i)) hz
  · intro j probe z hProbe hLocal
    refine warmQuarter_sum_le_of_productSlices e
      (fun i ↦ essSup (ρ j) ((volume : Measure (Torus b.side)).restrict (probe i))) fun k ↦ ?_
    refine hCap.2 j (fun i ↦ probe (e (k, i))) z (fun _ ↦ hProbe _) (fun i x hx ↦ ?_)
    have hTranslate : torusDistance b.side (z + coarse i) (z + fine (e (k, i))) ≤ near := by
      simpa only [add_comm z, sparseField_torusDistance_add_right] using hNear k i
    exact ((torusDistance_triangle b.side (z + coarse i) (z + fine (e (k, i))) x).trans
      (add_le_add hTranslate (hLocal (e (k, i)) x hx))).trans hRadius

/-- The same balanced field-energy budget holds at arbitrary fixed positive
inverse temperature, with the scalar cost bounded by its reciprocal. -/
theorem warmQuarter_fieldCost_le_coarseEnergy_of_balanced
    (b : Box) (T : Temperature) {n : ℕ} (hn : 0 < n) (S : Finset (Child n))
    {ε ε₀ K h ν D C β₀ : ℝ} (hε : 0 ≤ ε) (hε₀ : ε ≤ ε₀) (hν : ν ≤ 1)
    (hD : 0 ≤ D) (hC : 0 ≤ C) (hK : 1 ≤ K) (hh : 1 ≤ h)
    (hR : torusMeshWidth b.side n ≤ K) (hβ₀ : 0 < β₀) (hT : β₀ ≤ T.val⁻¹)
    (hDensity : b.density ≤ D)
    (hCard : (S.card : ℝ) ≤ h * C * (K / torusMeshWidth b.side n) ^ ν) :
    ε * b.density * (S.card : ℝ) * torusMeshWidth b.side n / 64 + T.val * Real.exp (-1) ≤
      (ε₀ * D * C / 64 + β₀⁻¹) * h * K := by
  let r := torusMeshWidth b.side n
  have hr : 0 < r := div_pos b.side.property (Nat.cast_pos.mpr hn)
  have hK' : 0 < K := zero_lt_one.trans_le hK
  have hh' : 0 < h := zero_lt_one.trans_le hh
  have hUnit : (r / K) ^ (1 - ν) ≤ 1 :=
    Real.rpow_le_one (div_nonneg hr.le hK'.le) ((div_le_one₀ hK').2 hR) (sub_nonneg.mpr hν)
  have hField : ε * b.density * (S.card : ℝ) * r / 64 ≤ (ε₀ * D * C / 64) * (h * K) := by
    apply (div_le_iff₀ (mul_pos hh' hK')).1
    refine (quarterField_scaledCost_le b S hε hD hK' hh' hr hDensity hCard).trans
      ((mul_le_of_le_one_right (by positivity) hUnit).trans ?_)
    gcongr
  have hT' : T.val ≤ β₀⁻¹ := by
    simpa only [inv_inv] using inv_anti₀ hβ₀ hT
  have hTemp : T.val * Real.exp (-1) ≤ β₀⁻¹ * (h * K) :=
    (mul_le_of_le_one_right T.property.le (Real.exp_le_one_iff.mpr (by norm_num))).trans
      (hT'.trans (le_mul_of_one_le_right (inv_nonneg.mpr hβ₀.le) (one_le_mul_of_one_le_of_one_le hh hK)))
  exact (add_le_add hField hTemp).trans_eq (by ring)

set_option maxHeartbeats 2600000 in
/-- Repulsive whole-period smoothing needs only the free heat kernel, since the signed
field factor on each of the removed arms is at most one. -/
theorem exists_warmQuarterWholePeriodRepulsiveGaussianBound (M : ℝ) {β₀ : ℝ} (hβ₀ : 0 < β₀) :
    ∃ B G : ℝ, 0 ≤ B ∧ 0 ≤ G ∧
      ∀ (b : Box) (v : Interaction) (T : Temperature)
        (_hZ : 0 < interactionPartitionFunction b v T) {K μ : ℝ},
        1 ≤ K → β₀ ≤ T.val⁻¹ → T.val⁻¹ ≤ K ^ 2 → 4 * K < b.side.val →
        0 ≤ μ → μ * K ^ 2 ≤ M →
        ∀ {w : Torus b.side → ℝ}, Measurable w → (∀ x, 0 ≤ w x) →
          ∀ {C : ℝ}, (∀ x, w x ≤ C) →
        let q := staticFieldSectorWeight b v T w (-1) μ
        let ρ (j : Fin (b.particles + 1)) (x : Torus b.side) := ENNReal.ofReal (q j) *
          canonicalStaticFieldCutOneBodyDensity (b.withParticles j) v T w (-1) x
        ∃ l : ℝ, K ^ 2 / 2 ≤ l ∧ l ≤ K ^ 2 ∧
          ∀ j : Fin (b.particles + 1), ∃ bath : Fin 2 → Fin (b.particles + 1), ∀ᵐ x ∂volume,
            ρ j x ≤ ENNReal.ofReal B + ENNReal.ofReal G *
              ∑ k : Fin 2, ∫⁻ y, freeTorusHeatKernel b.side l x y * ρ (bath k) y := by
  obtain ⟨B, hB, hReturn⟩ := exists_wholePeriodShortReturnCost_le_of_periodLowerBound M hβ₀
  let G := Real.exp (2 * M)
  refine ⟨B, G, hB, Real.exp_nonneg _, ?_⟩
  intro b v T hZ K μ hK hβ hPeriod hSide hμ hμK w hw hw₀ C hwC q ρ
  obtain ⟨k, hk, hLo, hHi⟩ := exists_sparseFieldWholePeriodClock T (zero_lt_one.trans_le hK) hPeriod
  let l := (k : ℝ) * T.val⁻¹
  have hAbs (x : Torus b.side) : |w x| ≤ C := (abs_of_nonneg (hw₀ x)).trans_le (hwC x)
  have hP : ((2 * k : ℕ) : ℝ) * T.val⁻¹ ≤ 2 * K ^ 2 := by
    push_cast
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hHi (by norm_num)
  have hHeat {s : ℝ} (hs : 0 < s) (_ : s ≤ (2 * k : ℕ) * T.val⁻¹) (x y : Torus b.side) :
      wholePeriodOneParticleFieldKernel b.side s w (x, y) ≤ (1 : ℝ≥0∞) * freeTorusHeatKernel b.side s x y := by
    rw [one_mul]
    exact wholePeriodOneParticleFieldKernel_le_free_of_nonneg b.side hs.le hw₀ x y
  have hMu : μ * ((2 * k : ℕ) : ℝ) / T.val ≤ 2 * M := by
    rw [div_eq_mul_inv, mul_assoc]
    have h := mul_le_mul_of_nonneg_left hP hμ
    linarith only [h, hμK, show μ * (2 * K ^ 2) = 2 * (μ * K ^ 2) by ring]
  refine ⟨l, hLo, hHi, fun j ↦ ?_⟩
  let m : Fin (b.particles + 1) := ⟨j.val - 2 * k, (Nat.sub_le _ _).trans_lt j.isLt⟩
  let n := canonicalStaticFieldCutOneBodyDensity (b.withParticles m) v T w (-1)
  let a := ENNReal.ofReal (Real.exp (μ * ((2 * k : ℕ) : ℝ) / T.val))
  refine ⟨fun _ ↦ m, ?_⟩
  filter_upwards [ae_wholePeriod_sectorSmoothing b v T hZ j k hk hw hAbs μ 1 hHeat] with x hx
  simp only [one_mul] at hx
  change ρ j x ≤ wholePeriodShortReturnCost b.side T μ (2 * k) +
    (if 2 * k < j.val then (a * ENNReal.ofReal (q m)) *
      (∫⁻ y, freeTorusHeatKernel b.side l x y * n y) else 0) at hx
  refine hx.trans (add_le_add (hReturn b.side T (zero_lt_one.trans_le hK) hSide hβ hHi hμ hμK) ?_)
  by_cases hj : 2 * k < j.val
  · rw [ite_eq_left hj, mul_assoc, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hMass : (∫⁻ y, ENNReal.ofReal (q m) * (freeTorusHeatKernel b.side l x y * n y)) =
        ∫⁻ y, freeTorusHeatKernel b.side l x y * ρ m y := by
      apply lintegral_congr
      intro y
      dsimp only [ρ, n]
      ac_rfl
    rw [hMass]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hMu)) ?_
    rw [Fin.sum_univ_two]
    exact le_self_add
  · rw [ite_eq_right hj]
    exact zero_le

set_option maxHeartbeats 2500000 in
/-- The coarse mass and the weighted exact quarter-field energy give the uniform
translation cap on any fixed enlargement of the healing scale. -/
theorem exists_warmQuarter_commonTranslateWideCap (M R : ℝ) {β₀ : ℝ} (hβ₀ : 0 < β₀)
    {D e : ℝ} (hD : 0 ≤ D) (he : 0 ≤ e) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (b : Box) (v : Interaction) (T : Temperature)
      (_hZ : 0 < interactionPartitionFunction b v T)
      {m n : ℕ} [NeZero m] (_hn : 0 < n) (S : Finset (Child n)) {K u ε μ : ℝ},
      1 ≤ K → β₀ ≤ T.val⁻¹ → T.val⁻¹ ≤ K ^ 2 → 4 * K < b.side.val →
      K ≤ torusMeshWidth b.side m → torusMeshWidth b.side m ≤ 2 * K →
      0 < u → u * K ^ 2 = 1 → 0 ≤ ε → 0 ≤ μ → μ * K ^ 2 ≤ M →
      (∀ j : Fin (b.particles + 1),
        canonicalFreeEnergy b v T - μ * ((b.particles : ℝ) - j.val) ≤
          canonicalFreeEnergy (b.withParticles j) v T) →
      ∀ {I : Type*} [Fintype I] (reference : I → Torus b.side),
      (Pairwise fun i j ↦ 2 * torusMeshWidth b.side m < torusDistance b.side (reference i) (reference j)) →
      ε * b.density * (S.card : ℝ) * torusMeshWidth b.side n / 64 + T.val * Real.exp (-1) ≤
        e * (Fintype.card I : ℝ) * K →
      WarmQuarterCoarseMass b v T S ε μ u D m →
      WarmQuarterWideDensityCaps b v T S ε μ (R * K) reference A := by
  obtain ⟨B, G, hB, hG, hSmoothing⟩ := exists_warmQuarterWholePeriodRepulsiveGaussianBound M hβ₀
  obtain ⟨A, hA, hMesh⟩ := exists_sparseField_commonTranslateWideCap_of_coarse R hB hG
    (D := D * (1 + e)) (by positivity)
  refine ⟨A, hA, ?_⟩
  intro b v T hZ m n _ hn S K u ε μ hK hβ hPeriod hSide hWidth hWidth' hu huK hε hμ hμK hSupport
    I _ reference hSep hCost hCoarse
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
  obtain ⟨l, hLo, hHi, hSmooth⟩ := hSmoothing b v T hZ hK hβ hPeriod hSide hμ hμK hw
    (sparseProbeQuarterField_nonneg b.side S hε)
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
  have hCoarse' (j : Fin (b.particles + 1)) (s : Finset (Child m)) :
      (∑ c ∈ s, ∫⁻ y in torusMeshCell b.side c, ρ j y) ≤
        (s.card : ℝ≥0∞) * ENNReal.ofReal (D * d ^ 3) + ENNReal.ofReal (D * (q j * E j / u)) := by
    cases v <;> exact hCoarse j s
  have hCap := hMesh b.side hK hSide hWidth hWidth' (by linarith only [hLo, sq_nonneg K]) hHi reference hSep ρ hρ hSmooth
  suffices hh : ∀ j (s : Finset (Child m)), s.card ≤ Fintype.card I →
      (∑ c ∈ s, ∫⁻ y in torusMeshCell b.side c, ρ j y) ≤
        (Fintype.card I : ℝ≥0∞) * ENNReal.ofReal (D * (1 + e) * d ^ 3) by
    exact hCap hh
  intro j s hs
  have hCard : (s.card : ℝ≥0∞) ≤ (Fintype.card I : ℝ≥0∞) := by exact_mod_cast hs
  refine ((hCoarse' j s).trans (add_le_add (mul_le_mul' hCard (le_rfl (a := ENNReal.ofReal (D * d ^ 3))))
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
