import BoseEinstein.DeletionTransportArmTiming
import OAI.Analysis.HardSphere.Bridges.MeshLegHit

/-! # Equal-phase self-contact samples of a lifted arm -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set
open OAI.HardSphere.Bridge OAI.HardSphere.GaussianPacking OAI.HardSphere.PathCutoff
open OAI.HardSphere.Wiener
open scoped ENNReal NNReal

noncomputable section

/-- An increment of the actual lifted arm has independent Gaussian
coordinates. Its mean is the chord increment between the two times. -/
theorem deletionArmIncrement_hasLaw {t : ℝ} (ht : 0 ≤ t) (a x : Point)
    (s v : Time) (hsv : s ≤ v) :
    HasLaw (fun β ↦ leg t a x β v - leg t a x β s)
      (Measure.pi fun j : Fin 3 ↦ gaussianReal (mean a x v j - mean a x s j)
        (scaledBridgeDifferenceVariance t ((v : ℝ) - (s : ℝ)))) OAI.HardSphere.Bridge.law := by
  let D (j : Fin 3) (b : C(Time, ℝ)) :=
    (mean a x v j - mean a x s j) + Real.sqrt (2 * t) * (b v - b s)
  have hD (j : Fin 3) : HasLaw (D j)
      (gaussianReal (mean a x v j - mean a x s j)
        (scaledBridgeDifferenceVariance t ((v : ℝ) - (s : ℝ)))) bridgeLaw := by
    simpa only [D, zero_add] using
      gaussianReal_const_add (scaledBridgeDifference_hasLaw ht s v hsv) (mean a x v j - mean a x s j)
  have hLeg : (fun β ↦ leg t a x β v - leg t a x β s) =
      fun β : OAI.HardSphere.Bridge.Noise ↦ fun j : Fin 3 ↦ D j (β j) := by
    funext β j
    change mean a x v j + Real.sqrt (2 * t) * β j v -
      (mean a x s j + Real.sqrt (2 * t) * β j s) = D j (β j)
    unfold D
    ring
  refine ⟨((leg_eval_measurable t a x v).sub (leg_eval_measurable t a x s)).aemeasurable, ?_⟩
  rw [hLeg, OAI.HardSphere.Bridge.law, Measure.pi_map_pi (f := D) (fun j ↦ (hD j).aemeasurable)]
  simp only [HasLaw.map_eq (hD _)]

/-- The small-ball bound is uniform in both pins and in the center of the
test ball, so it applies to any fixed translation of a lifted comparison. -/
theorem deletionArmIncrement_ball_le {t : ℝ} (ht : 0 ≤ t) (a x c : Point)
    (s v : Time) (hsv : s ≤ v) {varianceFloor radius : ℝ}
    (hFloor : 0 < varianceFloor)
    (hVar : varianceFloor ≤ (scaledBridgeDifferenceVariance t ((v : ℝ) - (s : ℝ)) : ℝ))
    (hr : 0 ≤ radius) :
    OAI.HardSphere.Bridge.law {β | dist (leg t a x β v - leg t a x β s) c ≤ radius} ≤
      ENNReal.ofReal ((2 * radius * (Real.sqrt (2 * Real.pi * varianceFloor))⁻¹) ^ 3) := by
  let D (β : OAI.HardSphere.Bridge.Noise) := leg t a x β v - leg t a x β s
  let V := scaledBridgeDifferenceVariance t ((v : ℝ) - (s : ℝ))
  have hD : Measurable D := (leg_eval_measurable t a x v).sub (leg_eval_measurable t a x s)
  have hSub : {β | dist (D β) c ≤ radius} ⊆ D ⁻¹' cube c radius := by
    intro β hβ
    change dist (D β) c ≤ radius at hβ
    rw [dist_eq_norm] at hβ
    have hCoord (j : Fin 3) : |D β j - c j| ≤ radius :=
      (norm_le_pi_norm (D β - c) j).trans hβ
    change c - (fun _ ↦ radius) ≤ D β ∧ D β ≤ c + (fun _ ↦ radius)
    exact ⟨fun j ↦ by have h := (abs_le.mp (hCoord j)).1; dsimp; linarith,
      fun j ↦ by have h := (abs_le.mp (hCoord j)).2; dsimp; linarith⟩
  have hv : 0 < V := NNReal.coe_pos.mp (hFloor.trans_le hVar)
  calc
    _ ≤ OAI.HardSphere.Bridge.law (D ⁻¹' cube c radius) := measure_mono hSub
    _ = (Measure.pi fun j : Fin 3 ↦ gaussianReal (mean a x v j - mean a x s j) V)
        (cube c radius) := by
      have hCube : MeasurableSet (cube c radius) := measurableSet_Icc
      rw [← Measure.map_apply hD hCube]
      exact congrArg (fun μ : Measure Point ↦ μ (cube c radius))
        (deletionArmIncrement_hasLaw ht a x s v hsv).map_eq
    _ ≤ ENNReal.ofReal ((2 * radius * (Real.sqrt (2 * Real.pi * (V : ℝ)))⁻¹) ^ 3) :=
      gaussianPi_apply_cube_le _ _ hv hr
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have hRoots : Real.sqrt (2 * Real.pi * varianceFloor) ≤ Real.sqrt (2 * Real.pi * (V : ℝ)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hVar (by positivity))
      have hRoot : 0 < Real.sqrt (2 * Real.pi * varianceFloor) := by positivity
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left ((inv_le_inv₀ (hRoot.trans_le hRoots) hRoot).2 hRoots)
          (by positivity)) 3

/-- A finite union bound for arbitrary ordered sample times with a common
physical increment-variance floor. -/
theorem deletionArm_measure_selfSamples_le {J : Type*} [Fintype J] {t : ℝ} (ht : 0 ≤ t)
    (a x : Point) (s v : J → Time) (center : J → Point) (hOrder : ∀ j, s j ≤ v j)
    {varianceFloor radius : ℝ} (hFloor : 0 < varianceFloor)
    (hVar : ∀ j, varianceFloor ≤ (scaledBridgeDifferenceVariance t ((v j : ℝ) - (s j : ℝ)) : ℝ))
    (hr : 0 ≤ radius) :
    OAI.HardSphere.Bridge.law
      (⋃ j, {β | dist (leg t a x β (v j) - leg t a x β (s j)) (center j) ≤ radius}) ≤
      (Fintype.card J : ℝ≥0∞) *
        ENNReal.ofReal ((2 * radius * (Real.sqrt (2 * Real.pi * varianceFloor))⁻¹) ^ 3) := by
  let S (j : J) := {β | dist (leg t a x β (v j) - leg t a x β (s j)) (center j) ≤ radius}
  let C := ENNReal.ofReal ((2 * radius * (Real.sqrt (2 * Real.pi * varianceFloor))⁻¹) ^ 3)
  calc
    _ ≤ ∑ j, OAI.HardSphere.Bridge.law (S j) := measure_iUnion_fintype_le _ S
    _ ≤ ∑ _j : J, C := Finset.sum_le_sum fun j _ ↦
      deletionArmIncrement_ball_le ht a x (center j) (s j) (v j) (hOrder j) hFloor (hVar j) hr
    _ = _ := by simp [C, nsmul_eq_mul]

/-- For a half-integer-period arm, arbitrary distinct equal-phase samples
have a common variance floor of half the physical period. -/
theorem deletionMultiPeriodArm_measure_selfSamples_le {J : Type*} [Fintype J]
    {period : ℝ} (hPeriod : 0 < period) (k : ℕ)
    (a x : Point) (s v : J → Time) (center : J → Point)
    (hGap : ∀ j, ∃ n : ℕ, 0 < n ∧
      ((k : ℝ) + 1 / 2) * period * ((v j : ℝ) - (s j : ℝ)) = n * period)
    {radius : ℝ} (hr : 0 ≤ radius) :
    let t := ((k : ℝ) + 1 / 2) * period
    OAI.HardSphere.Bridge.law
      (⋃ j, {β | dist (leg t a x β (v j) - leg t a x β (s j)) (center j) ≤ radius}) ≤
      (Fintype.card J : ℝ≥0∞) *
        ENNReal.ofReal ((2 * radius * (Real.sqrt (2 * Real.pi * (period / 2)))⁻¹) ^ 3) := by
  intro t
  have ht : 0 < t := by dsimp [t]; positivity
  have hDiff (j : J) : 0 ≤ (v j : ℝ) - (s j : ℝ) := by
    obtain ⟨n, hn, hGap⟩ := hGap j
    exact nonneg_of_mul_nonneg_right (show 0 ≤ t * ((v j : ℝ) - (s j : ℝ)) from
      hGap ▸ mul_nonneg (Nat.cast_nonneg n) hPeriod.le) ht
  refine deletionArm_measure_selfSamples_le ht.le a x s v center
    (fun j ↦ show (s j : ℝ) ≤ (v j : ℝ) from sub_nonneg.mp (hDiff j))
    (half_pos hPeriod) (fun j ↦ ?_) hr
  obtain ⟨n, hn, hj⟩ := hGap j
  let d : Time := ⟨(v j : ℝ) - (s j : ℝ),
    ⟨hDiff j, sub_le_iff_le_add.mpr ((v j).property.2.trans (le_add_of_nonneg_right (s j).property.1))⟩⟩
  exact deletionMultiPeriodArm_selfVariance_ge hPeriod k n hn d hj

/-- A fixed physical period and a mesh with order u^(-7/4) samples and
order u^(4/5) padded radius give self-contact loss of order u^(13/20). -/
theorem deletionMultiPeriodArm_measure_selfSamples_le_dilute {J : Type*} [Fintype J]
    {period : ℝ} (hPeriod : 0 < period) (k : ℕ)
    (a x : Point) (s v : J → Time) (center : J → Point)
    (hGap : ∀ j, ∃ n : ℕ, 0 < n ∧
      ((k : ℝ) + 1 / 2) * period * ((v j : ℝ) - (s j : ℝ)) = n * period)
    {u A B radius : ℝ} (hu : 0 < u) (hr : 0 ≤ radius) (hR : radius ≤ A * u ^ (4 / 5 : ℝ))
    (hCard : (Fintype.card J : ℝ) ≤ B * u ^ (-(7 / 4) : ℝ)) :
    let t := ((k : ℝ) + 1 / 2) * period
    OAI.HardSphere.Bridge.law
      (⋃ j, {β | dist (leg t a x β (v j) - leg t a x β (s j)) (center j) ≤ radius}) ≤
      ENNReal.ofReal
        ((B * (2 * A * (Real.sqrt (2 * Real.pi * (period / 2)))⁻¹) ^ 3) * u ^ (13 / 20 : ℝ)) := by
  intro t
  apply (deletionMultiPeriodArm_measure_selfSamples_le hPeriod k a x s v center hGap hr).trans
  let c := (Real.sqrt (2 * Real.pi * (period / 2)))⁻¹
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hScale : (2 * (A * u ^ (4 / 5 : ℝ)) * c) ^ 3 =
      (2 * A * c) ^ 3 * u ^ (12 / 5 : ℝ) := by
    rw [show 2 * (A * u ^ (4 / 5 : ℝ)) * c = (2 * A * c) * u ^ (4 / 5 : ℝ) by ring, mul_pow]
    congr 1
    rw [← Real.rpow_mul_natCast hu.le]
    norm_num
  have hMono : (Fintype.card J : ℝ) * (2 * radius * c) ^ 3 ≤
      (B * u ^ (-(7 / 4) : ℝ)) * (2 * (A * u ^ (4 / 5 : ℝ)) * c) ^ 3 :=
    mul_le_mul hCard
      (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR (by norm_num)) hc) 3)
      (by positivity) ((Nat.cast_nonneg _).trans hCard)
  have hExp : (B * u ^ (-(7 / 4) : ℝ)) * (2 * (A * u ^ (4 / 5 : ℝ)) * c) ^ 3 =
      (B * (2 * A * c) ^ 3) * u ^ (13 / 20 : ℝ) := by
    rw [hScale]
    calc
      _ = (B * (2 * A * c) ^ 3) * (u ^ (-(7 / 4) : ℝ) * u ^ (12 / 5 : ℝ)) := by ring
      _ = _ := by rw [← Real.rpow_add hu]; norm_num
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg (Fintype.card J))]
  exact ENNReal.ofReal_le_ofReal (hMono.trans_eq hExp)

private def deletionArmSelfGapFraction (k : ℕ) (i : Fin k) : Time := by
  refine ⟨((i : ℝ) + 1) / ((k : ℝ) + 1 / 2), by positivity, ?_⟩
  rw [div_le_one (by positivity)]
  have hi : (i : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast i.isLt
  linarith

/-- For gap i+1 periods, the two clocks cover the interval of allowed
earlier times and its translate by that gap. -/
def deletionArmSelfClock (k : ℕ) (i : Fin k) (q : Time) (late : Bool) : Time := by
  let d := deletionArmSelfGapFraction k i
  let z : ℝ := (1 - (d : ℝ)) * (q : ℝ)
  have hz : 0 ≤ z := mul_nonneg (sub_nonneg.mpr d.property.2) q.property.1
  have hz' : z ≤ 1 - (d : ℝ) := mul_le_of_le_one_right (sub_nonneg.mpr d.property.2) q.property.2
  refine ⟨z + (if late then (d : ℝ) else 0), ?_, ?_⟩
  · split <;> linarith [d.property.1]
  · split <;> linarith [d.property.1]

/-- Both sample times use the same mesh point on the overlap interval. -/
def deletionArmSelfSampleTime {k m : ℕ} (j : Fin k × Fin m) (late : Bool) : Time :=
  deletionArmSelfClock k j.1 (meshTime j.2 0) late

private theorem deletionArmSelfClock_gap (k : ℕ) (i : Fin k) (q : Time) :
    (deletionArmSelfClock k i q true : ℝ) - (deletionArmSelfClock k i q false : ℝ) =
      (deletionArmSelfGapFraction k i : ℝ) := by
  change ((1 - _) * (q : ℝ) + (if true then _ else 0)) -
    ((1 - _) * (q : ℝ) + (if false then _ else 0)) = _
  simp

private theorem deletionArmSelfClock_covers {period : ℝ} (hPeriod : 0 < period)
    (k n : ℕ) (hn : 0 < n) (s v : Time)
    (hGap : ((k : ℝ) + 1 / 2) * period * ((v : ℝ) - (s : ℝ)) = n * period) :
    ∃ i : Fin k, ∃ q : Time, s = deletionArmSelfClock k i q false ∧
      v = deletionArmSelfClock k i q true := by
  have hv : (v : ℝ) - (s : ℝ) ≤ 1 := by linarith [s.property.1, v.property.2]
  have ht : 0 ≤ ((k : ℝ) + 1 / 2) * period := by positivity
  have hnK : (n : ℝ) ≤ (k : ℝ) + 1 / 2 := by
    apply (mul_le_mul_iff_of_pos_right hPeriod).mp
    rw [← hGap]
    exact mul_le_of_le_one_right ht hv
  have hnK' : n ≤ k := by
    by_contra h
    have h' : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show k + 1 ≤ n by omega)
    linarith
  let i : Fin k := ⟨n - 1, by omega⟩
  have hi : (i : ℝ) + 1 = (n : ℝ) := by
    exact_mod_cast (show (i : ℕ) + 1 = n by dsimp [i]; omega)
  let d := deletionArmSelfGapFraction k i
  have hd : (d : ℝ) < 1 := by
    change ((i : ℝ) + 1) / ((k : ℝ) + 1 / 2) < 1
    rw [div_lt_one (by positivity), hi]
    exact (Nat.cast_le.mpr hnK' : (n : ℝ) ≤ k).trans_lt (by linarith)
  have hDiff : (v : ℝ) - (s : ℝ) = (d : ℝ) := by
    change (v : ℝ) - (s : ℝ) = ((i : ℝ) + 1) / ((k : ℝ) + 1 / 2)
    rw [hi, eq_div_iff (by positivity : ((k : ℝ) + 1 / 2) ≠ 0)]
    apply mul_right_cancel₀ hPeriod.ne'
    nlinarith only [hGap]
  let q : Time := ⟨(s : ℝ) / (1 - (d : ℝ)),
    div_nonneg s.property.1 (sub_nonneg.mpr hd.le),
    (div_le_one (sub_pos.mpr hd)).mpr (by linarith [v.property.2])⟩
  have hS : (1 - (d : ℝ)) * (q : ℝ) = (s : ℝ) := by
    change (1 - (d : ℝ)) * ((s : ℝ) / (1 - (d : ℝ))) = (s : ℝ)
    rw [mul_comm, div_mul_cancel₀ _ (sub_pos.mpr hd).ne']
  refine ⟨i, q, Subtype.ext ?_, Subtype.ext ?_⟩
  · change (s : ℝ) = (1 - (d : ℝ)) * (q : ℝ) + 0
    rw [hS, add_zero]
  · change (v : ℝ) = (1 - (d : ℝ)) * (q : ℝ) + (d : ℝ)
    linarith

private theorem deletionArmSelfClock_physical_distance_le {t : ℝ} (ht : 0 ≤ t)
    (k : ℕ) (i : Fin k) (q q' : Time) (late : Bool) :
    |t * ((deletionArmSelfClock k i q late : ℝ) - (deletionArmSelfClock k i q' late : ℝ))| ≤
      t * |(q : ℝ) - (q' : ℝ)| := by
  let d := deletionArmSelfGapFraction k i
  have hDiff : (deletionArmSelfClock k i q late : ℝ) - (deletionArmSelfClock k i q' late : ℝ) =
      (1 - (d : ℝ)) * ((q : ℝ) - (q' : ℝ)) := by
    change ((1 - (d : ℝ)) * (q : ℝ) + (if late then (d : ℝ) else 0)) -
      ((1 - (d : ℝ)) * (q' : ℝ) + (if late then (d : ℝ) else 0)) = _
    ring
  rw [abs_mul, abs_of_nonneg ht, hDiff, abs_mul, abs_of_nonneg (sub_nonneg.mpr d.property.2)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ d.property.1)) ht

/-- The lifted arm approaches itself at two distinct equal-phase physical times. -/
def deletionArmSelfContact (t period : ℝ) (a x : Point) (radius : ℝ) :
    Set OAI.HardSphere.Bridge.Noise :=
  {β | ∃ s v : Time, (∃ n : ℕ, 0 < n ∧ t * ((v : ℝ) - (s : ℝ)) = n * period) ∧
    dist (leg t a x β v) (leg t a x β s) ≤ radius}

/-- A subperiod arm has no distinct equal-phase times. -/
theorem deletionArmSelfContact_eq_empty_of_lt_period {t period : ℝ}
    (ht : 0 ≤ t) (hPeriod : t < period) (a x : Point) (radius : ℝ) :
    deletionArmSelfContact t period a x radius = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro β ⟨s, v, ⟨n, hn, hGap⟩, _⟩
  have hv : (v : ℝ) - (s : ℝ) ≤ 1 := by linarith [s.property.1, v.property.2]
  have h₁ : (n : ℝ) * period ≤ t := hGap ▸ mul_le_of_le_one_right ht hv
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have h₂ : period ≤ (n : ℝ) * period := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hn' (ht.trans hPeriod.le)
  exact hPeriod.not_ge (h₂.trans h₁)

/-- A contact by an arm satisfying the physical-clock modulus must occur
within the padded radius at one of the synchronized samples. -/
theorem deletionMultiPeriodArm_selfContact_subset_samples {period : ℝ} (hPeriod : 0 < period)
    (k : ℕ) {m : ℕ} (hm : 0 < m) (a x : Point) (good : Set OAI.HardSphere.Bridge.Noise)
    {radius oscillation step : ℝ}
    (hStep : (((k : ℝ) + 1 / 2) * period) / m ≤ step)
    (hGood : ∀ β ∈ good, ∀ s v : Time, |(((k : ℝ) + 1 / 2) * period) * ((v : ℝ) - (s : ℝ))| ≤ step →
      dist (leg (((k : ℝ) + 1 / 2) * period) a x β v)
        (leg (((k : ℝ) + 1 / 2) * period) a x β s) ≤ oscillation) :
    let t := ((k : ℝ) + 1 / 2) * period
    good ∩ deletionArmSelfContact t period a x radius ⊆
      ⋃ j : Fin k × Fin m, {β | dist (leg t a x β (deletionArmSelfSampleTime j true) -
        leg t a x β (deletionArmSelfSampleTime j false)) 0 ≤ radius + 2 * oscillation} := by
  intro t
  rintro β ⟨hβ, s, v, ⟨n, hn, hGap⟩, hContact⟩
  obtain ⟨i, q, rfl, rfl⟩ := deletionArmSelfClock_covers hPeriod k n hn s v hGap
  obtain ⟨j, p, rfl⟩ := mesh_covers hm q
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hDiff : |(meshTime j p : ℝ) - (meshTime j 0 : ℝ)| ≤ 1 / (m : ℝ) := by
    change |((j : ℝ) + (p : ℝ)) / m - ((j : ℝ) + ((0 : Time) : ℝ)) / m| ≤ _
    have hZero : ((0 : Time) : ℝ) = 0 := rfl
    rw [hZero, ← sub_div, add_zero, add_sub_cancel_left, abs_div, abs_of_nonneg p.property.1,
      abs_of_nonneg (Nat.cast_nonneg m)]
    exact div_le_div_of_nonneg_right p.property.2 (Nat.cast_nonneg _)
  have hBound (b : Bool) :
      dist (leg t a x β (deletionArmSelfClock k i (meshTime j p) b))
        (leg t a x β (deletionArmSelfSampleTime (i, j) b)) ≤ oscillation := by
    apply hGood β hβ
    have hClock := deletionArmSelfClock_physical_distance_le ht k i (meshTime j p) (meshTime j 0) b
    apply hClock.trans
    exact (mul_le_mul_of_nonneg_left hDiff ht).trans (by simpa only [mul_one_div] using hStep)
  refine mem_iUnion.mpr ⟨(i, j), ?_⟩
  change dist (leg t a x β (deletionArmSelfSampleTime (i, j) true) -
    leg t a x β (deletionArmSelfSampleTime (i, j) false)) 0 ≤ _
  rw [dist_zero_right, ← dist_eq_norm]
  have h₁ := dist_triangle (leg t a x β (deletionArmSelfSampleTime (i, j) true))
    (leg t a x β (deletionArmSelfClock k i (meshTime j p) true))
    (leg t a x β (deletionArmSelfSampleTime (i, j) false))
  have h₂ := dist_triangle (leg t a x β (deletionArmSelfClock k i (meshTime j p) true))
    (leg t a x β (deletionArmSelfClock k i (meshTime j p) false))
    (leg t a x β (deletionArmSelfSampleTime (i, j) false))
  have hTrue := hBound true
  rw [dist_comm] at hTrue
  linarith [hBound false]

/-- With the physical mesh spacing at most u^(7/4), the good-arm
self-contact loss has the same u^(13/20) bound as its synchronized samples. -/
theorem deletionMultiPeriodArm_measure_selfContact_good_le_dilute
    {period : ℝ} (hPeriod : 0 < period) (k : ℕ) (a x : Point)
    (good : Set OAI.HardSphere.Bridge.Noise) {u A radius oscillation : ℝ}
    (hu : 0 < u) (hu₁ : u ≤ 1) (hr : 0 ≤ radius) (ho : 0 ≤ oscillation)
    (hR : radius + 2 * oscillation ≤ A * u ^ (4 / 5 : ℝ))
    (hGood : ∀ β ∈ good, ∀ s v : Time,
      |(((k : ℝ) + 1 / 2) * period) * ((v : ℝ) - (s : ℝ))| ≤ u ^ (7 / 4 : ℝ) →
        dist (leg (((k : ℝ) + 1 / 2) * period) a x β v)
          (leg (((k : ℝ) + 1 / 2) * period) a x β s) ≤ oscillation) :
    let t := ((k : ℝ) + 1 / 2) * period
    OAI.HardSphere.Bridge.law (good ∩ deletionArmSelfContact t period a x radius) ≤
      ENNReal.ofReal ((((k : ℝ) * (t + 1)) *
        (2 * A * (Real.sqrt (2 * Real.pi * (period / 2)))⁻¹) ^ 3) * u ^ (13 / 20 : ℝ)) := by
  intro t
  let m := ⌈t / u ^ (7 / 4 : ℝ)⌉₊
  have ht : 0 < t := by dsimp [t]; positivity
  have huPow : 0 < u ^ (7 / 4 : ℝ) := Real.rpow_pos_of_pos hu _
  have hm : 0 < m := Nat.ceil_pos.mpr (div_pos ht huPow)
  have hStep : t / (m : ℝ) ≤ u ^ (7 / 4 : ℝ) :=
    (div_le_iff₀ (Nat.cast_pos.mpr hm)).2
      (by simpa only [mul_comm] using (div_le_iff₀ huPow).1 (Nat.le_ceil (t / u ^ (7 / 4 : ℝ))))
  have huInv : 1 ≤ u ^ (-(7 / 4) : ℝ) := by
    rw [Real.rpow_neg hu.le, one_le_inv₀ huPow]
    exact (Real.rpow_le_rpow hu.le hu₁ (by norm_num : 0 ≤ (7 / 4 : ℝ))).trans_eq (Real.one_rpow _)
  have hmBound : (m : ℝ) ≤ (t + 1) * u ^ (-(7 / 4) : ℝ) := by
    have hRound : (m : ℝ) < t / u ^ (7 / 4 : ℝ) + 1 := Nat.ceil_lt_add_one (div_nonneg ht.le huPow.le)
    rw [div_eq_mul_inv, ← Real.rpow_neg hu.le] at hRound
    linarith only [hRound, huInv, add_mul t 1 (u ^ (-(7 / 4) : ℝ)), one_mul (u ^ (-(7 / 4) : ℝ))]
  have hCard : (Fintype.card (Fin k × Fin m) : ℝ) ≤ ((k : ℝ) * (t + 1)) * u ^ (-(7 / 4) : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hmBound (Nat.cast_nonneg k)
  have hGap (j : Fin k × Fin m) : ∃ n : ℕ, 0 < n ∧
      t * ((deletionArmSelfSampleTime j true : ℝ) - (deletionArmSelfSampleTime j false : ℝ)) =
        n * period := by
    refine ⟨j.1.val + 1, Nat.succ_pos _, ?_⟩
    simp only [deletionArmSelfSampleTime, deletionArmSelfClock_gap]
    change ((k : ℝ) + 1 / 2) * period * (((j.1 : ℝ) + 1) / ((k : ℝ) + 1 / 2)) =
      ((j.1.val + 1 : ℕ) : ℝ) * period
    push_cast
    field_simp
  apply (measure_mono (deletionMultiPeriodArm_selfContact_subset_samples hPeriod k hm a x good
    hStep hGood)).trans
  exact deletionMultiPeriodArm_measure_selfSamples_le_dilute hPeriod k a x
    (fun j ↦ deletionArmSelfSampleTime j false) (fun j ↦ deletionArmSelfSampleTime j true)
    (fun _ ↦ 0) hGap hu (by linarith) hR hCard

end
end BoseEinstein
