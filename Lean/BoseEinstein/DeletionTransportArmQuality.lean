import BoseEinstein.DeletionTransportArmConfinement
import BoseEinstein.DeletionTransportArmRegularity
import BoseEinstein.DeletionTransportArmSelfContact

/-! # The simultaneous confinement, regularity and self-contact tests -/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere.Bridge OAI.HardSphere.GaussianPacking
open OAI.HardSphere.Wiener (Time)
open scoped ENNReal

noncomputable section

/-- A sufficient event for confinement and both physical-clock
regularity tests on the actual lifted arm. -/
def deletionArmBasicGood (t : ℝ) (a x : Point) (r u : ℝ) : Set Noise :=
  openArmConfined t a x (10 * r) ∩
    (deletionArmBadMesh t (deletionArmBinCount t u (1 / 4)) ((1 / 160 : ℝ) * u ^ (1 / 16 : ℝ)))ᶜ ∩
    (deletionArmBadMesh t (deletionArmBinCount t u (7 / 4)) ((1 / 16 : ℝ) * u ^ (4 / 5 : ℝ)))ᶜ

theorem measurableSet_deletionArmBasicGood (t : ℝ) (a x : Point) (r u : ℝ) :
    MeasurableSet (deletionArmBasicGood t a x r u) :=
  ((measurableSet_openArmConfined t a x _).inter
    (measurableSet_deletionArmBadMesh t _ _).compl).inter
      (measurableSet_deletionArmBadMesh t _ _).compl

theorem deletionArmBasicGood_coarse {t r u D : ℝ} (ht : 0 < t) (hu : 0 < u)
    (hClock : u ^ (1 / 4 : ℝ) ≤ t) (a x : Point) {β : Noise} (hGood : β ∈ deletionArmBasicGood t a x r u)
    (hD : 0 ≤ D) (hChord : ∀ j, |x j - a j| ≤ D)
    (hDrift : D * u ^ (1 / 4 : ℝ) ≤ t * (u ^ (1 / 16 : ℝ) / 20))
    {q s : Time} (hs : t * |(q : ℝ) - (s : ℝ)| ≤ u ^ (1 / 4 : ℝ)) :
    dist (leg t a x β q) (leg t a x β s) ≤ u ^ (1 / 16 : ℝ) / 10 := by
  have h := dist_leg_le_of_notMem_deletionArmBadMesh_scaled ht hu hClock a x β
    (by positivity : 0 ≤ (1 / 160 : ℝ) * u ^ (1 / 16 : ℝ)) hD hChord hDrift hGood.1.2 hs
  linarith only [h]

theorem deletionArmBasicGood_fine {t r u D : ℝ} (ht : 0 < t) (hu : 0 < u)
    (hClock : u ^ (7 / 4 : ℝ) ≤ t) (a x : Point) {β : Noise} (hGood : β ∈ deletionArmBasicGood t a x r u)
    (hD : 0 ≤ D) (hChord : ∀ j, |x j - a j| ≤ D)
    (hDrift : D * u ^ (7 / 4 : ℝ) ≤ t * (u ^ (4 / 5 : ℝ) / 2))
    {q s : Time} (hs : t * |(q : ℝ) - (s : ℝ)| ≤ u ^ (7 / 4 : ℝ)) :
    dist (leg t a x β q) (leg t a x β s) ≤ u ^ (4 / 5 : ℝ) := by
  have h := dist_leg_le_of_notMem_deletionArmBadMesh_scaled ht hu hClock a x β
    (by positivity : 0 ≤ (1 / 16 : ℝ) * u ^ (4 / 5 : ℝ)) hD hChord hDrift hGood.2 hs
  linarith only [h]

/-- Add the condition that the arm has no distinct equal-phase contact. -/
def deletionArmGood (t period : ℝ) (a x : Point) (r u radius : ℝ) : Set Noise :=
  deletionArmBasicGood t a x r u ∩ (deletionArmSelfContact t period a x radius)ᶜ

theorem measurableSet_deletionArmSelfContact (t period : ℝ) (a x : Point) (radius : ℝ) :
    MeasurableSet (deletionArmSelfContact t period a x radius) := by
  let E (n : ℕ) : Set (Noise × Time × Time) :=
    {p | t * ((p.2.2 : ℝ) - (p.2.1 : ℝ)) = n * period ∧
      dist (leg t a x p.1 p.2.2) (leg t a x p.1 p.2.1) ≤ radius}
  have hEval (τ : Noise × Time × Time → Time) (hτ : Continuous τ) :
      Continuous (fun p : Noise × Time × Time ↦ leg t a x p.1 (τ p)) :=
    continuous_eval.comp (((leg_continuous t a x).comp continuous_fst).prodMk hτ)
  have hE (n : ℕ) : IsClosed (E n) :=
    (isClosed_eq (continuous_const.mul
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).sub
        (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)))) continuous_const).inter
        (isClosed_le ((hEval _ (continuous_snd.comp continuous_snd)).dist
          (hEval _ (continuous_fst.comp continuous_snd))) continuous_const)
  have hEq : deletionArmSelfContact t period a x radius =
      ⋃ n : {n : ℕ // 0 < n}, Prod.fst '' E n := by
    ext β
    constructor
    · rintro ⟨s, v, ⟨n, hn, he⟩, hd⟩
      exact mem_iUnion.mpr ⟨⟨n, hn⟩, (β, s, v), ⟨he, hd⟩, rfl⟩
    · intro h
      obtain ⟨n, ⟨β', s, v⟩, ⟨he, hd⟩, hβ⟩ := mem_iUnion.mp h
      change β' = β at hβ
      subst β'
      exact ⟨s, v, ⟨n, n.property, he⟩, hd⟩
  rw [hEq]
  exact MeasurableSet.iUnion fun n ↦ (isClosedMap_fst_of_compactSpace _ (hE n)).measurableSet

theorem measurableSet_deletionArmGood (t period : ℝ) (a x : Point) (r u radius : ℝ) :
    MeasurableSet (deletionArmGood t period a x r u radius) :=
  (measurableSet_deletionArmBasicGood t a x r u).inter
    (measurableSet_deletionArmSelfContact t period a x radius).compl

/-- Sum of the probabilities of the two failed mesh tests. -/
def deletionArmMeshLoss (T u : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((T + 1) * deletionArmBinMomentConstant 8 *
    (Real.sqrt 2 / (1 / 160)) ^ 8 * u ^ (1 / 4 : ℝ)) +
  ENNReal.ofReal ((T + 1) * deletionArmBinMomentConstant 32 *
    (Real.sqrt 2 / (1 / 16)) ^ 32 * u ^ (13 / 20 : ℝ))

theorem measure_deletionArmGood_compl_le {t T u : ℝ} (ht : 0 < t) (hT : t ≤ T)
    (hu : 0 < u) (hu₁ : u ≤ 1) (period : ℝ) (a x : Point) (r radius : ℝ) :
    law (deletionArmGood t period a x r u radius)ᶜ ≤
      law (openArmConfined t a x (10 * r))ᶜ + deletionArmMeshLoss T u +
      law (deletionArmBasicGood t a x r u ∩ deletionArmSelfContact t period a x radius) := by
  let P := openArmConfined t a x (10 * r)
  let Q := deletionArmBadMesh t (deletionArmBinCount t u (1 / 4)) ((1 / 160 : ℝ) * u ^ (1 / 16 : ℝ))
  let R := deletionArmBadMesh t (deletionArmBinCount t u (7 / 4)) ((1 / 16 : ℝ) * u ^ (4 / 5 : ℝ))
  let S := deletionArmBasicGood t a x r u ∩ deletionArmSelfContact t period a x radius
  have hEq : (deletionArmGood t period a x r u radius)ᶜ = ((Pᶜ ∪ Q) ∪ R) ∪ S := by
    ext β
    simp only [deletionArmGood, deletionArmBasicGood, P, Q, R, S, mem_union, mem_inter_iff, mem_compl_iff]
    tauto
  rw [hEq, deletionArmMeshLoss, ← add_assoc (law Pᶜ)]
  calc
    _ ≤ law ((Pᶜ ∪ Q) ∪ R) + law S := measure_union_le _ _
    _ ≤ (law (Pᶜ ∪ Q) + law R) + law S := add_le_add (measure_union_le _ _) le_rfl
    _ ≤ (law Pᶜ + law Q + law R) + law S := add_le_add (add_le_add (measure_union_le _ _) le_rfl) le_rfl
    _ ≤ _ := add_le_add (add_le_add (add_le_add le_rfl (measure_deletionArmBadMesh_coarse_le ht hT hu hu₁))
      (measure_deletionArmBadMesh_fine_le ht hT hu hu₁)) le_rfl

/-- The quality loss for a subperiod arm has only confinement and
regularity losses, since such an arm has no distinct equal-phase times. -/
theorem exists_deletionSubperiodArmQuality_loss :
    ∃ (c : ℝ) (M : ℝ≥0∞), 0 < c ∧ M < ∞ ∧
    ∀ {t T u r b period : ℝ}, 0 < t → t ≤ T → 0 < u → u ≤ 1 → 0 ≤ r → 0 < b →
      t ≤ b * r ^ 2 → t < period → ∀ a x : Point, openArmLiftedNorm (x - a) ≤ 6 * r →
      ∀ radius, law (deletionArmGood t period a x r u radius)ᶜ ≤
        M * ENNReal.ofReal (Real.exp (-c / b)) + deletionArmMeshLoss T u := by
  obtain ⟨c, M, hc, hM, hConf⟩ := exists_openArm_confinement_loss_of_time_le
  refine ⟨c, M, hc, hM, ?_⟩
  intro t T u r b period ht hT hu hu₁ hr hb htb hPeriod a x hChord radius
  have h := measure_deletionArmGood_compl_le ht hT hu hu₁ period a x r radius
  rw [deletionArmSelfContact_eq_empty_of_lt_period ht.le hPeriod, inter_empty, measure_empty, add_zero] at h
  exact h.trans (add_le_add (hConf ht hr hb htb a x hChord) le_rfl)

/-- The sampled equal-phase loss for an arm of duration ((k+1/2)eta). -/
def deletionMultiPeriodArmSelfLoss (period : ℝ) (k : ℕ) (u : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (((k : ℝ) * (((k : ℝ) + 1 / 2) * period + 1)) *
    (6 * (Real.sqrt (2 * Real.pi * (period / 2)))⁻¹) ^ 3 * u ^ (13 / 20 : ℝ))

/-- The multi-period arm keeps the subperiod confinement and modulus
bounds and adds the sampled equal-phase exclusion loss. -/
theorem exists_deletionMultiPeriodArmQuality_loss :
    ∃ (c : ℝ) (M : ℝ≥0∞), 0 < c ∧ M < ∞ ∧
    ∀ {period T u r b radius D : ℝ}, 0 < period → 0 < u → u ≤ 1 → 0 ≤ r → 0 < b →
      0 ≤ radius → radius ≤ u ^ (4 / 5 : ℝ) → 0 ≤ D → ∀ k : ℕ,
      let t := ((k : ℝ) + 1 / 2) * period
      t ≤ T → t ≤ b * r ^ 2 → u ^ (7 / 4 : ℝ) ≤ t →
      D * u ^ (7 / 4 : ℝ) ≤ t * (u ^ (4 / 5 : ℝ) / 2) →
      ∀ a x : Point, openArmLiftedNorm (x - a) ≤ 6 * r → (∀ j, |x j - a j| ≤ D) →
      law (deletionArmGood t period a x r u radius)ᶜ ≤
        M * ENNReal.ofReal (Real.exp (-c / b)) + deletionArmMeshLoss T u +
          deletionMultiPeriodArmSelfLoss period k u := by
  obtain ⟨c, M, hc, hM, hConf⟩ := exists_openArm_confinement_loss_of_time_le
  refine ⟨c, M, hc, hM, ?_⟩
  intro period T u r b radius D hPeriod hu hu₁ hr hb hRadius hR hD k t hT htb hClock hDrift a x hChord hPoint
  have ht : 0 < t := by dsimp [t]; positivity
  have hSelf : law (deletionArmBasicGood t a x r u ∩ deletionArmSelfContact t period a x radius) ≤
      deletionMultiPeriodArmSelfLoss period k u := by
    have hOsc : ∀ β ∈ deletionArmBasicGood t a x r u, ∀ s v : Time,
        |t * ((v : ℝ) - (s : ℝ))| ≤ u ^ (7 / 4 : ℝ) →
        dist (leg t a x β v) (leg t a x β s) ≤ u ^ (4 / 5 : ℝ) := by
      intro β hGood s v hv
      rw [abs_mul, abs_of_pos ht] at hv
      exact deletionArmBasicGood_fine ht hu hClock a x hGood hD hPoint hDrift hv
    have hPad : radius + 2 * u ^ (4 / 5 : ℝ) ≤ 3 * u ^ (4 / 5 : ℝ) := by linarith only [hR]
    simpa only [deletionMultiPeriodArmSelfLoss, show (2 : ℝ) * 3 = 6 by norm_num] using
      deletionMultiPeriodArm_measure_selfContact_good_le_dilute hPeriod k a x
        (deletionArmBasicGood t a x r u) (A := 3) hu hu₁ hRadius (by positivity) hPad hOsc
  exact (measure_deletionArmGood_compl_le ht hT hu hu₁ period a x r radius).trans
    (add_le_add (add_le_add (hConf ht hr hb htb a x hChord) le_rfl) hSelf)

end
end BoseEinstein
