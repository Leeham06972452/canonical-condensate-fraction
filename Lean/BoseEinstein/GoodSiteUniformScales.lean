import BoseEinstein.CondensateProofScalesFine
import BoseEinstein.GoodSiteRouteAcceptanceFromWitnesses
import BoseEinstein.Thermodynamic

/-!
# Uniform scales for routing through good sites

The branching base and the encounter exponent are fixed before taking the
successive limits. At the rounded scales, the per-site failure base on
balanced lists controls the full route rejection event.
-/

namespace BoseEinstein.GoodSiteRouting

open Filter GoodSiteWitness MeasureTheory Set
open scoped ENNReal Topology

universe u

noncomputable section

/-- The radius-30 exponent obtained from the one-level radius-one bound. -/
def routeEncounterExponent (b : ℕ) : ℝ :=
  (319 * (10233 * (b : ℝ)))⁻¹ / (379 * (b : ℝ) * 61 ^ 3)

/-- The corresponding upper bound on the accepted encounter moment. -/
def routeEncounterMomentBound (b : ℕ) : ℝ :=
  Real.exp ((54 * (10233 * (b : ℝ)) / (1 - Real.exp 1 * (12279600 / (b : ℝ))) + 1) *
    (routeEncounterExponent b * (379 * (b : ℝ) * 61 ^ 3)))

theorem routeEncounterExponent_pos {b : ℕ} (hb : 0 < b) : 0 < routeEncounterExponent b := by
  have h : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  unfold routeEncounterExponent
  positivity

/-- Choose one integer branching base for the growth exponent of balanced
witnesses and for the contraction of the actual encounter recursion. -/
theorem exists_goodSiteRoute_branching :
    ∃ b : ℕ, 30 < b ∧ Real.exp 1 * (12279600 / (b : ℝ)) < 1 / 2 ∧
      ∃ ν ∈ Ioo (0 : ℝ) 1, (b : ℝ) ^ ν = 2 := by
  simpa only [mul_div_assoc] using exists_condensate_branching_exponent (Real.exp 1 * 12279600)

/-- The paper's growth radius fits inside a coarse block in fine units,
and the coarse block has a positive subdivision depth. -/
theorem RoundedCondensateMesh.goodSiteRoute_geometry {b : ℕ} {A K rNom S : ℝ}
    (hA : 4 ≤ A) (hrNom : 0 < rNom) (hK : (b : ℝ) * rNom < K)
    (m : RoundedCondensateMesh (b : ℝ) (A * K) rNom S) :
    1 ≤ 4 * K / m.fineSide ∧ 4 * K / m.fineSide ≤ (b : ℝ) ^ m.fineLevel ∧
      0 < m.fineLevel := by
  have hr : 0 < m.fineSide := hrNom.trans_le m.fineSide_mem.1
  have hrK := m.fineSide_mem.2.trans hK
  have hK₀ := hr.trans hrK
  have hH : 4 * K ≤ m.coarseSide :=
    (mul_le_mul_of_nonneg_right hA hK₀.le).trans m.coarseSide_mem.1
  have hrH : m.fineSide < m.coarseSide := by linarith only [hrK, hK₀, hH]
  refine ⟨(le_div_iff₀ hr).2 (by linarith only [hrK, hK₀]), (div_le_iff₀ hr).2 ?_, ?_⟩
  · rwa [← m.fine_tiling]
  · by_contra! hj
    have hZero : m.fineLevel = 0 := by omega
    have hEq := m.fine_tiling
    rw [hZero, pow_zero, one_mul] at hEq
    exact hrH.ne hEq.symm

/-- The final balanced-list failure base can be chosen before the scales.
This budget also absorbs the fine witness count and coarse packing loss. -/
theorem exists_goodSiteRoute_failure_budget (b : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ s ∈ Ioo (0 : ℝ) 1,
      let p := (b : ℝ≥0∞) ^ 6 * ENNReal.ofReal s
      p < 1 ∧ (b : ℝ≥0∞) ^ 6 * p ^ (1 / (61 ^ 3 : ℝ)) < 1 ∧
        rejectionBound b p.toReal < ε := by
  let p (s : ℝ) := (b : ℝ) ^ 6 * s
  let q (s : ℝ) := (b : ℝ) ^ 6 * (p s) ^ (1 / (61 ^ 3 : ℝ))
  have hp : Tendsto p (𝓝[>] 0) (𝓝 0) := by
    have hId : Tendsto (fun s : ℝ ↦ s) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa [p] using hId.const_mul ((b : ℝ) ^ 6)
  have hExp : 0 < (1 / (61 ^ 3 : ℝ)) := by norm_num
  have hrpow : Tendsto (fun s : ℝ ↦ s ^ (1 / (61 ^ 3 : ℝ))) (𝓝 0) (𝓝 0) := by
    have h := Real.continuousAt_rpow_const 0 _ (Or.inr hExp.le)
    rwa [ContinuousAt, Real.zero_rpow hExp.ne'] at h
  have hq : Tendsto q (𝓝[>] 0) (𝓝 0) := by
    simpa only [q, Function.comp_apply, mul_zero] using (hrpow.comp hp).const_mul ((b : ℝ) ^ 6)
  have hRej := (tendsto_rejectionBound b).comp hp
  have hId : Tendsto (fun s : ℝ ↦ s) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hPositive : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  have hI : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Ioo (0 : ℝ) 1 :=
    hPositive.and ((tendsto_order.1 hId).2 1 zero_lt_one)
  obtain ⟨s, hs, hp₁, hq₁, hErr⟩ := (hI.and (((tendsto_order.1 hp).2 1 zero_lt_one).and
    (((tendsto_order.1 hq).2 1 zero_lt_one).and ((tendsto_order.1 hRej).2 ε hε)))).exists
  have hP : (b : ℝ≥0∞) ^ 6 * ENNReal.ofReal s = ENNReal.ofReal (p s) := by
    change _ = ENNReal.ofReal ((b : ℝ) ^ 6 * s)
    rw [ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (Nat.cast_nonneg b), ENNReal.ofReal_natCast]
  have hp₀ : 0 ≤ p s := mul_nonneg (by positivity) hs.1.le
  have hQ : (b : ℝ≥0∞) ^ 6 * (ENNReal.ofReal (p s)) ^ (1 / (61 ^ 3 : ℝ)) =
      ENNReal.ofReal (q s) := by
    change _ = ENNReal.ofReal ((b : ℝ) ^ 6 * (p s) ^ (1 / (61 ^ 3 : ℝ)))
    calc
      _ = ENNReal.ofReal ((b : ℝ) ^ 6) * ENNReal.ofReal ((p s) ^ (1 / (61 ^ 3 : ℝ))) := by
        rw [← ENNReal.ofReal_rpow_of_nonneg hp₀ hExp.le, ENNReal.ofReal_pow (Nat.cast_nonneg b),
          ENNReal.ofReal_natCast]
      _ = _ := (ENNReal.ofReal_mul (by positivity)).symm
  refine ⟨s, hs, ?_⟩
  dsimp only
  rw [hP, hQ, ENNReal.toReal_ofReal hp₀]
  exact ⟨by simpa using ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.2 hp₁,
    by simpa using ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.2 hq₁, hErr⟩

/-- Choose a balanced-list failure budget before rounding the grid, then
obtain both route estimates on the same environment for all endpoints. -/
theorem goodSiteRoute_estimates_of_balanced
    {b : ℕ} (hb : 30 < b) (hContract : Real.exp 1 * (12279600 / (b : ℝ)) < 1)
    {ν ε : ℝ} (hν : 0 ≤ ν) (hνb : (b : ℝ) ^ ν = 2) (hε : 0 < ε) :
    ∃ s ∈ Ioo (0 : ℝ) 1, ∀ {A K rNom S : ℝ}, 4 ≤ A → 0 < rNom → (b : ℝ) * rNom < K →
      ∀ (m : RoundedCondensateMesh (b : ℝ) (A * K) rNom S) (Ω : Type u) [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (bad : Ω → GoodSiteWitness.Position → Prop),
      (∀ v, MeasurableSet {ω | bad ω v}) →
      (∀ T : Finset GoodSiteWitness.Position, BalancedPeriodicSites (b ^ m.coarseLevel) (b ^ m.fineLevel)
        (4 * K / m.fineSide) ν T → μ {ω | ∀ v ∈ T, bad ω v} ≤ (ENNReal.ofReal s) ^ T.card) →
      ∀ (x y : ℕ → Child b) (w : Ω → ℝ),
        AEStronglyMeasurable w μ → (∀ᵐ ω ∂μ, w ω ∈ Icc 0 1) →
        let depth := m.coarseLevel + m.fineLevel
        let leaf (ω : Ω) (l : ℕ) (v : Child (b ^ l)) := bad ω (fun k ↦ (v k).val)
        let Good (ω : Ω) := recursivelyGood depth (leaf ω)
        1 - ε < μ.real {ω | Accepted depth (Good ω) (routeObstacle (Good ω)) x y} ∧
          (∫ ω, w ω * routePatternMoment (by omega : 4 ≤ b) x y
            (routeLeafPattern (leaf ω) depth) 30 (routeEncounterExponent b) ∂μ) ≤
              routeEncounterMomentBound b := by
  obtain ⟨s, hs, hp, hq, hRej⟩ := exists_goodSiteRoute_failure_budget b hε
  refine ⟨s, hs, ?_⟩
  intro A K rNom S hA hrNom hK m Ω _ μ _ bad hMeas hBad x y w hwM hw depth leaf Good
  obtain ⟨_, hR, hj⟩ := RoundedCondensateMesh.goodSiteRoute_geometry hA hrNom hK m
  have hAcc := routeEnvironmentAcceptance_mass_ge_of_balanced (by omega : 4 ≤ b)
    μ m.coarseLevel m.fineLevel bad hMeas x y (ENNReal.ofReal s) hR hν hνb hBad hp hq
  refine ⟨lt_of_lt_of_le (sub_lt_sub_left hRej 1) hAcc, ?_⟩
  have hBase : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  have hZ : routeEncounterExponent b * (379 * (b : ℝ) * 61 ^ 3) =
      (319 * (10233 * (b : ℝ)))⁻¹ := by
    exact div_mul_cancel₀ _ (by positivity)
  exact (integral_routeEnvironmentWeightedMoment_le (by omega : 4 ≤ b) x y μ leaf
    (fun v ↦ hMeas _) w hwM hw (by dsimp [depth]; omega) hb hContract
    (routeEncounterExponent_pos (by omega)).le hZ.le).2

/-- Choose the geometry in the successive dilute and thermodynamic limits.
The density tolerance applies to the actual particle number in the box,
and all allowed roundings have the required sparse radius and depth. -/
theorem eventually_roundedGoodSiteRoute_geometry {ι : Type*} {F : Filter ι}
    {K : ι → ℝ} (hK : Tendsto K F atTop) {b : ℕ} (hb : 30 < b)
    {A δ : ℝ} (hA : 4 ≤ A) (hδ : 0 < δ) :
    ∀ᶠ rNom : ℝ in atTop, 0 < rNom ∧ ∀ᶠ i in F, (b : ℝ) * rNom < K i ∧
      ∀ᶠ box in thermodynamic 1, |box.density - 1| < δ ∧
        Nonempty (RoundedCondensateMesh (b : ℝ) (A * K i) rNom box.side.val) ∧
        ∀ m : RoundedCondensateMesh (b : ℝ) (A * K i) rNom box.side.val,
          1 ≤ 4 * K i / m.fineSide ∧ 4 * K i / m.fineSide ≤ (b : ℝ) ^ m.fineLevel ∧
            0 < m.fineLevel := by
  have hB : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with rNom hr
  refine ⟨hr, ?_⟩
  filter_upwards [hK.eventually (eventually_gt_atTop ((b : ℝ) * rNom))] with i hi
  refine ⟨hi, ?_⟩
  have hK₀ : 0 < K i := (mul_pos (by linarith only [hB]) hr).trans hi
  have hrK : rNom ≤ K i := (le_mul_of_one_le_left hr.le hB.le).trans hi.le
  have hrL : rNom ≤ A * K i := hrK.trans (le_mul_of_one_le_left hK₀.le (by linarith only [hA]))
  have hDensity : ∀ᶠ box in thermodynamic 1, |box.density - 1| < δ := by
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.1 (tendsto_density_thermodynamic 1)) δ hδ
  filter_upwards [hDensity, (tendsto_atTop.1 (tendsto_side_thermodynamic 1)) (A * K i)] with box hd hS
  exact ⟨hd, exists_roundedCondensateMesh hB hr hrL hS, RoundedCondensateMesh.goodSiteRoute_geometry hA hr hi⟩

/-- The condensed margin leaves at least `δ/2` of the volume above the
thermal density for the actual canonical particle number. -/
theorem goodSite_particle_reserve {box : Box} {thermal δ : ℝ}
    (hDensity : |box.density - 1| < δ / 2) (hThermal : thermal ≤ 1 - δ) :
    (thermal + δ / 2) * box.volume < (box.particles : ℝ) := by
  apply (lt_div_iff₀ box.volume_pos).1
  change thermal + δ / 2 < box.density
  linarith only [(abs_lt.mp hDensity).1, hThermal]

/-- Transfer the joint analytic bad-site bounds to the two path estimates
in the paper's order of limits. The sample space and probability law may
depend on the dilute index and the full box, including its particle count.
The initial density margin supplies the canonical particle reserve. -/
theorem eventually_roundedGoodSiteRoute_estimates {ι : Type*} {F : Filter ι}
    {K : ι → ℝ} (hK : Tendsto K F atTop) {b : ℕ} (hb : 30 < b)
    (hContract : Real.exp 1 * (12279600 / (b : ℝ)) < 1)
    {A ν δ : ℝ} (hA : 4 ≤ A) (hν : 0 ≤ ν) (hνb : (b : ℝ) ^ ν = 2) (hδ : 0 < δ)
    (Ω : ι → Box → Type u) [∀ i box, MeasurableSpace (Ω i box)]
    (μ : ∀ i box, Measure (Ω i box)) [∀ i box, IsProbabilityMeasure (μ i box)]
    (bad : ∀ i box rNom, RoundedCondensateMesh (b : ℝ) (A * K i) rNom box.side.val →
      Ω i box → GoodSiteWitness.Position → Prop)
    (hMeas : ∀ i box rNom m v, MeasurableSet {ω | bad i box rNom m ω v})
    (hJoint : ∀ s > (0 : ℝ), ∀ᶠ rNom : ℝ in atTop, ∀ᶠ i in F, ∀ᶠ box in thermodynamic 1,
      ∀ (m : RoundedCondensateMesh (b : ℝ) (A * K i) rNom box.side.val)
        (T : Finset GoodSiteWitness.Position), BalancedPeriodicSites (b ^ m.coarseLevel) (b ^ m.fineLevel)
          (4 * K i / m.fineSide) ν T → μ i box {ω | ∀ v ∈ T, bad i box rNom m ω v} ≤
            (ENNReal.ofReal s) ^ T.card) :
    ∀ ε > 0, ∀ᶠ rNom : ℝ in atTop, ∀ᶠ i in F, ∀ᶠ box in thermodynamic 1,
      |box.density - 1| < δ / 2 ∧ Nonempty (RoundedCondensateMesh (b : ℝ) (A * K i) rNom box.side.val) ∧
      ∀ (m : RoundedCondensateMesh (b : ℝ) (A * K i) rNom box.side.val)
        (x y : ℕ → Child b) (w : Ω i box → ℝ),
        AEStronglyMeasurable w (μ i box) → (∀ᵐ ω ∂μ i box, w ω ∈ Icc 0 1) →
        let depth := m.coarseLevel + m.fineLevel
        let leaf (ω : Ω i box) (l : ℕ) (v : Child (b ^ l)) :=
          bad i box rNom m ω (fun k ↦ (v k).val)
        let Good (ω : Ω i box) := recursivelyGood depth (leaf ω)
        1 - ε < (μ i box).real {ω | Accepted depth (Good ω) (routeObstacle (Good ω)) x y} ∧
          (∫ ω, w ω * routePatternMoment (by omega : 4 ≤ b) x y
            (routeLeafPattern (leaf ω) depth) 30 (routeEncounterExponent b) ∂μ i box) ≤
              routeEncounterMomentBound b := by
  intro ε hε
  obtain ⟨s, hs, hRoute⟩ := goodSiteRoute_estimates_of_balanced.{u} hb hContract hν hνb hε
  filter_upwards [eventually_roundedGoodSiteRoute_geometry hK hb hA (half_pos hδ), hJoint s hs.1]
    with rNom hGeometry hJointR
  obtain ⟨hr, hGeometry⟩ := hGeometry
  filter_upwards [hGeometry, hJointR] with i hGeometry hJointI
  obtain ⟨hKLarge, hGeometry⟩ := hGeometry
  filter_upwards [hGeometry, hJointI] with box hGeometry hJointBox
  obtain ⟨hDensity, hMesh, _⟩ := hGeometry
  exact ⟨hDensity, hMesh, fun m ↦
    hRoute hA hr hKLarge m (Ω i box) (μ i box) (bad i box rNom m) (hMeas i box rNom m) (hJointBox m)⟩

/-- At bounded inverse temperature, the odd mark window preserves at
least a fixed linear marking mass on every rounded fine site. This makes
the exponential base in the eligible-mark lower tail arbitrarily small. -/
theorem eventually_goodSite_boundedMark_scales {B t η βmin βmax c s : ℝ}
    (ht : 0 < t) (hη : 0 < η) (hη₁ : η < 1 / 10) (hβmin : 0 < βmin)
    (hc : 0 < c) (hs : 0 < s) :
    ∀ᶠ rNom : ℝ in atTop, ∀ r ∈ Ico rNom (B * rNom), ∀ β ∈ Icc βmin βmax,
      let P := 2 * ⌊t * r ^ 2 / β⌋₊ + 1
      let α := η / (P : ℝ)
      Odd P ∧ t * r ^ 2 ≤ (P : ℝ) * β ∧ (P : ℝ) * β ≤ 3 * (t * r ^ 2) ∧
        α ∈ Ioc (0 : ℝ) 1 ∧ η * βmin / (3 * t) * r ≤ α * r ^ 3 ∧
          Real.exp (-c * (α * r ^ 3)) < s := by
  obtain ⟨L, hL⟩ := eventually_atBot.1 ((tendsto_order.1 Real.tendsto_exp_atBot).2 s hs)
  let m := η * βmin / (3 * t)
  have hm : 0 < m := by dsimp [m]; positivity
  filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_gt_atTop (βmax / t),
    eventually_gt_atTop (-L / (c * m))] with rNom hr₁ hβ hLarge
  intro r hr β hβr P α
  have hrOne : 1 ≤ r := hr₁.le.trans hr.1
  have hr₀ : 0 < r := zero_lt_one.trans_le hrOne
  have hrSq : r ≤ r ^ 2 := by nlinarith only [mul_le_mul_of_nonneg_right hrOne hr₀.le]
  have hβ₀ : 0 < β := hβmin.trans_le hβr.1
  have hβa : β ≤ t * r ^ 2 := calc
    β ≤ βmax := hβr.2
    _ ≤ t * rNom := by
      linarith only [(div_lt_iff₀ ht).1 hβ]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hr.1.trans hrSq) ht.le
  obtain ⟨hOdd, hTimeLo, hTimeHi⟩ := condensate_odd_segment_duration hβ₀ hβa
  have hP₁ : (1 : ℝ) ≤ P := by
    exact_mod_cast (show 1 ≤ P by dsimp [P]; omega)
  have hP : 0 < (P : ℝ) := zero_lt_one.trans_le hP₁
  have hα : α ∈ Ioc (0 : ℝ) 1 := ⟨div_pos hη hP,
    (div_le_iff₀ hP).2 (by linarith only [hη₁, hP₁])⟩
  have hFactor : βmin / (3 * (t * r ^ 2)) ≤ 1 / (P : ℝ) := by
    have hpβ := mul_le_mul_of_nonneg_left hβr.1 hP.le
    exact (div_le_div_iff₀ (by positivity) hP).2 (by linarith only [hpβ, hTimeHi])
  have hMass : m * r ≤ α * r ^ 3 := calc
    _ = (η * r ^ 3) * (βmin / (3 * (t * r ^ 2))) := by
      dsimp [m]
      field_simp
    _ ≤ (η * r ^ 3) * (1 / (P : ℝ)) := mul_le_mul_of_nonneg_left hFactor (by positivity)
    _ = _ := by dsimp [α]; ring
  refine ⟨hOdd, hTimeLo, hTimeHi, hα, hMass, hL _ ?_⟩
  have hCut := (div_lt_iff₀ (mul_pos hc hm)).1 hLarge
  have hR := mul_le_mul_of_nonneg_left hr.1 (mul_nonneg hc.le hm.le)
  have hM := mul_le_mul_of_nonneg_left hMass hc.le
  linarith only [hCut, hR, hM]

/-- In the diverging inverse-temperature regime every mark is eligible.
The resulting site mass makes the lower-tail base small, while the
segment fits into the half-period uniformly in the rounded side. -/
theorem eventually_goodSite_coldMark_scales {ι : Type*} {F : Filter ι} {β : ι → ℝ}
    (hβ : Tendsto β F atTop) {B t c s : ℝ} (ht : 0 < t) (hc : 0 < c) (hs : 0 < s) :
    ∀ᶠ rNom : ℝ in atTop, ∀ᶠ i in F, ∀ r ∈ Ico rNom (B * rNom),
      2 * t * r ^ 2 < β i / 2 ∧ Real.exp (-c * r ^ 3) < s := by
  obtain ⟨L, hL⟩ := eventually_atBot.1 ((tendsto_order.1 Real.tendsto_exp_atBot).2 s hs)
  filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_gt_atTop (-L / c)] with rNom hr hLarge
  have hr₀ : 0 < rNom := zero_lt_one.trans hr
  filter_upwards [eventually_condensate_segment_lt_halfPeriod hβ (B := B) ht hr₀] with i hi
  intro r hRound
  refine ⟨hi r hRound, hL _ ?_⟩
  have hrOne : 1 ≤ r := hr.le.trans hRound.1
  have hCub : r ≤ r ^ 3 := by
    have hSq : (1 : ℝ) ≤ r ^ 2 := by
      simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hrOne 2
    nlinarith only [mul_le_mul_of_nonneg_right hSq (zero_le_one.trans hrOne)]
  have hMul := mul_le_mul_of_nonneg_left (hRound.1.trans hCub) hc.le
  linarith only [(div_lt_iff₀ hc).1 hLarge, hMul]

end
end BoseEinstein.GoodSiteRouting
