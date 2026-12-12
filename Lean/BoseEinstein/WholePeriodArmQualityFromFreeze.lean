import BoseEinstein.DeletionTransportArmPhysicalRegularity
import BoseEinstein.WholePeriodRetainedBathKernel
import BoseEinstein.DeletionTransportTerminalArmBath

/-! # Explicit whole-period arm quality at the dilute scale -/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere.Bridge OAI.HardSphere.GaussianPacking
open OAI.HardSphere.Wiener (Time)
open scoped ENNReal

noncomputable section

theorem torusDistance_project_le_openArmLiftedNorm (L : SideLength) (a x : Point) :
    torusDistance L (localTorusPositionProject L a) (localTorusPositionProject L x) ≤
      openArmLiftedNorm (x - a) := by
  rw [torusDistance, openArmLiftedNorm, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro j _
  apply pow_le_pow_left₀ dist_nonneg
  change dist (a j : AddCircle L.val) (x j : AddCircle L.val) ≤ ‖x j - a j‖
  rw [dist_comm, dist_eq_norm, ← AddCircle.coe_sub]
  exact QuotientAddGroup.norm_mk_le_norm

/-- The centered endpoint lift has exactly the physical torus chord
length, so the chart's endpoint test gives the lifted chord bound. -/
theorem openArmLiftedNorm_terminalChart_sub (L : SideLength) (a : Point) (x : Torus L) :
    openArmLiftedNorm (deletionTerminalArmEnd L a x - a) =
      torusDistance L (localTorusPositionProject L a) x := by
  change ‖(WithLp.toLp 2 (fun j ↦ deletionTerminalArmEnd L a x j - a j) : Position)‖ = _
  rw [deletionTerminalArmEnd_sub]
  exact norm_torusLocalPosition L (deletionTerminalArmAnchor L a) x

namespace OpenArmPhysicalFreezeLayout

variable {I B P V : Type*} {L : SideLength} (H : OpenArmPhysicalFreezeLayout I B P V L)

/-- The checked bridge quality set passes the actual confinement,
Euclidean regularity, and physical endpoint checks of the freeze rule. -/
theorem physical_quality_of_deletionArmGood
    (b : B) (a x : Point) (ω : Noise) {period radius : ℝ}
    (hClock : H.clock = openArmElapsedClock H.duration)
    (hIntervals : ∀ J ∈ H.elementaryIntervals b, J ⊆ Icc 0 H.duration)
    (ht : 0 < H.duration) (hu : 0 < H.u) (hu₁ : H.u ≤ 1) (hr : 0 ≤ H.r)
    (hWidth : H.u ^ (1 / 4 : ℝ) ≤ H.duration)
    (hChord : openArmLiftedNorm (x - a) ≤ 6 * H.r)
    (hCoarse : 6 * H.r * H.u ^ (1 / 4 : ℝ) ≤ H.duration * (H.u ^ (1 / 16 : ℝ) / 20))
    (hFine : 6 * H.r * H.u ^ (7 / 4 : ℝ) ≤ H.duration * (H.u ^ (4 / 5 : ℝ) / 2))
    (hGood : ω ∈ deletionArmGood H.duration period a x H.r H.u radius) :
    let p : OpenArmPhysicalArm B := (b, a, x, ω)
    ¬ H.context.armIrregular p ∧ ¬ H.context.armUnconfined p ∧
      ¬ H.context.endpointFar p (localTorusPositionProject L x) := by
  intro p
  refine ⟨?_, fun h ↦ h (hGood.1.1.1), ?_⟩
  · change ¬ ¬ ∀ J ∈ H.elementaryIntervals b, MarkedSegment.RegularPiece H.u
      (fun s ↦ (WithLp.toLp 2 (openArmPinnedEval H.duration H.clock (a, x, ω) s) : Position)) J
    rw [hClock]
    exact not_not.mpr fun J hJ ↦
      deletionArmBasicGood_physicalRegular ht hu hu₁ hWidth hr a x ω hChord hCoarse hFine hGood.1 (hIntervals J hJ)
  · exact not_lt_of_ge ((torusDistance_project_le_openArmLiftedNorm L a x).trans hChord)

/-- A frozen piece actually counted as a retained visitor passes the
regularity test used by the physical bath. -/
theorem coordinate_regular_of_retainedVisitor (pieces : Finset P) (vertices : Finset V)
    (i : I) (s : Fin 2) (q : OpenArmPhysicalArm B × Torus L) {p : P}
    (hPass : ¬ H.context.laterArmBad pieces vertices i s q)
    (hp : p ∈ pieces) (hVisit : H.context.visits q.1 p) :
    MarkedSegment.RegularPiece H.u (H.piecePath p) (H.pieceInterval p) := by
  have hReg : ¬ H.context.pieceIrregular p := fun h ↦ hPass (Or.inr (Or.inl ⟨p, hp, hVisit, h⟩))
  change ¬ ¬ MarkedSegment.RegularPiece H.u
    (fun t ↦ (WithLp.toLp 2 (H.piecePath p t) : Position)) (H.pieceInterval p) at hReg
  exact DeletionArmBathGeometry.regularPiece_of_euclidean (not_not.mp hReg)

end OpenArmPhysicalFreezeLayout

namespace MarkedSegment.WholePeriodBath

/-- The duration of the selected whole-period arm. -/
def armDuration (β : ℝ) (k : ℕ) : ℝ := (halfPieces k : ℝ) * (β / 2)

theorem armDuration_eq (β : ℝ) (k : ℕ) :
    armDuration β k = ((k : ℝ) + 1 / 2) * β := by
  simp only [armDuration, halfPieces, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  ring

theorem armDuration_pos {β : ℝ} (hβ : 0 < β) (k : ℕ) : 0 < armDuration β k :=
  mul_pos (halfPieces_cast_pos k) (by positivity)

/-- An explicit dilute cutoff enforcing the buffer, drift, and pin-gap
inequalities at fixed physical period, arm duration, and cell width. -/
def diluteThreshold (β t r : ℝ) : ℝ :=
  min 1 (min ((β / 4) ^ (4 : ℝ))
    (min ((t / (120 * r)) ^ (16 / 3 : ℝ)) ((3 / 10 : ℝ) ^ (80 / 59 : ℝ))))

theorem diluteThreshold_pos {β t r : ℝ} (hβ : 0 < β) (ht : 0 < t) (hr : 0 < r) :
    0 < diluteThreshold β t r := by
  unfold diluteThreshold
  positivity

private theorem rpow_lt_of_lt_inv_rpow {u z p : ℝ} (hu : 0 ≤ u) (hz : 0 ≤ z)
    (hp : 0 < p) (h : u < z ^ p⁻¹) : u ^ p < z := by
  have he := Real.rpow_lt_rpow hu h hp
  rwa [← Real.rpow_mul hz, inv_mul_cancel₀ hp.ne', Real.rpow_one] at he

structure DiluteTimeBounds (β t r u : ℝ) : Prop where
  u_le_one : u ≤ 1
  width : 2 * u ^ (1 / 4 : ℝ) < β / 2
  coarse_drift : 6 * r * u ^ (1 / 4 : ℝ) ≤ t * (u ^ (1 / 16 : ℝ) / 20)
  fine_drift : 6 * r * u ^ (7 / 4 : ℝ) ≤ t * (u ^ (4 / 5 : ℝ) / 2)
  pin_gap : u ^ (4 / 5 : ℝ) + 2 * (u ^ (1 / 16 : ℝ) / 10) < u ^ (1 / 16 : ℝ) / 2

theorem diluteTimeBounds_of_lt_threshold {β t r u : ℝ} (hβ : 0 < β) (ht : 0 < t) (hr : 0 < r)
    (hu : 0 < u) (huCap : u < diluteThreshold β t r) :
    DiluteTimeBounds β t r u := by
  unfold diluteThreshold at huCap
  obtain ⟨hu₁, hWidth, hDrift, hGap⟩ := by
    simpa only [lt_min_iff] using huCap
  have hWidth' : u ^ (1 / 4 : ℝ) < β / 4 :=
    rpow_lt_of_lt_inv_rpow hu.le (by positivity) (by norm_num)
      (by simpa only [show ((1 / 4 : ℝ)⁻¹) = 4 by norm_num] using hWidth)
  have hDrift' : u ^ (3 / 16 : ℝ) < t / (120 * r) :=
    rpow_lt_of_lt_inv_rpow hu.le (by positivity) (by norm_num)
      (by simpa only [show ((3 / 16 : ℝ)⁻¹) = 16 / 3 by norm_num] using hDrift)
  have hSmall : 120 * r * u ^ (3 / 16 : ℝ) ≤ t := by
    simpa only [mul_comm (120 * r)] using
      (lt_div_iff₀ (by positivity : 0 < 120 * r)).mp hDrift' |>.le
  have hFour : u ^ (1 / 4 : ℝ) = u ^ (3 / 16 : ℝ) * u ^ (1 / 16 : ℝ) := by
    rw [← Real.rpow_add hu]
    norm_num
  have hFinePower : u ^ (19 / 20 : ℝ) ≤ u ^ (3 / 16 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hu hu₁.le (by norm_num)
  have hSmallFine : 12 * r * u ^ (19 / 20 : ℝ) ≤ t := by
    exact (mul_le_mul (by linarith only [hr]) hFinePower (by positivity) (by positivity)).trans hSmall
  have hSeven : u ^ (7 / 4 : ℝ) = u ^ (19 / 20 : ℝ) * u ^ (4 / 5 : ℝ) := by
    rw [← Real.rpow_add hu]
    norm_num
  have hGap' : u ^ (59 / 80 : ℝ) < 3 / 10 :=
    rpow_lt_of_lt_inv_rpow hu.le (by norm_num) (by norm_num)
      (by simpa only [show ((59 / 80 : ℝ)⁻¹) = 80 / 59 by norm_num] using hGap)
  have hFourFifths : u ^ (4 / 5 : ℝ) = u ^ (59 / 80 : ℝ) * u ^ (1 / 16 : ℝ) := by
    rw [← Real.rpow_add hu]
    norm_num
  refine ⟨hu₁.le, by linarith only [hWidth'], ?_, ?_, ?_⟩
  · rw [hFour]
    calc
      _ = (120 * r * u ^ (3 / 16 : ℝ)) * (u ^ (1 / 16 : ℝ) / 20) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hSmall (by positivity)
  · rw [hSeven]
    calc
      _ = (12 * r * u ^ (19 / 20 : ℝ)) * (u ^ (4 / 5 : ℝ) / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hSmallFine (by positivity)
  · rw [hFourFifths]
    have h := mul_lt_mul_of_pos_right hGap' (by positivity : 0 < u ^ (1 / 16 : ℝ))
    linarith only [h]

/-- Sum of the checked confinement, modulus, and multi-period
self-contact losses. -/
def qualityLoss (c : ℝ) (M : ℝ≥0∞) (T β b : ℝ) (k : ℕ) (u : ℝ) : ℝ≥0∞ :=
  M * ENNReal.ofReal (Real.exp (-c / b)) + deletionArmMeshLoss T u + deletionMultiPeriodArmSelfLoss β k u

theorem exists_qualityLoss_deletionArmGood :
    ∃ (c : ℝ) (M : ℝ≥0∞), 0 < c ∧ M < ∞ ∧
    ∀ {β T u r b radius : ℝ}, 0 < β → 0 < r → 0 < u → 0 < b →
      0 ≤ radius → radius ≤ u ^ (4 / 5 : ℝ) → ∀ k : ℕ,
      let t := armDuration β k
      t ≤ T → t ≤ b * r ^ 2 → u < diluteThreshold β t r →
      ∀ a x : Point, openArmLiftedNorm (x - a) ≤ 6 * r →
      law (deletionArmGood t β a x r u radius)ᶜ ≤ qualityLoss c M T β b k u := by
  obtain ⟨c, M, hc, hM, hQuality⟩ := exists_deletionMultiPeriodArmQuality_loss
  refine ⟨c, M, hc, hM, ?_⟩
  intro β T u r b radius hβ hr hu hb hRadius₀ hRadius k t hT hTime huCap a x hChord
  have ht := armDuration_pos hβ k
  have hScales := diluteTimeBounds_of_lt_threshold hβ ht hr hu huCap
  have hHalf : (β / 2 : ℝ) ≤ t := by
    have hN : (1 : ℝ) ≤ halfPieces k := by exact_mod_cast halfPieces_pos k
    change β / 2 ≤ (halfPieces k : ℝ) * (β / 2)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hN (by positivity : 0 ≤ β / 2)
  have huPow : u ^ (1 / 4 : ℝ) ≤ t := by
    have hz := Real.rpow_nonneg hu.le (1 / 4 : ℝ)
    linarith only [hScales.width, hz, hHalf]
  have hFineClock : u ^ (7 / 4 : ℝ) ≤ t :=
    (Real.rpow_le_rpow_of_exponent_ge hu hScales.u_le_one (by norm_num : (1 / 4 : ℝ) ≤ 7 / 4)).trans huPow
  have hCoord (j : Fin 3) : |x j - a j| ≤ 6 * r := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (WithLp.toLp 2 (x - a) : Position) j).trans hChord
  have h := hQuality (T := T) hβ hu hScales.u_le_one hr.le hb hRadius₀ hRadius (by positivity : 0 ≤ 6 * r) k
  dsimp only at h
  rw [← armDuration_eq β k] at h
  exact h hT hTime hFineClock hScales.fine_drift a x hChord hCoord

end MarkedSegment.WholePeriodBath
end
end BoseEinstein
