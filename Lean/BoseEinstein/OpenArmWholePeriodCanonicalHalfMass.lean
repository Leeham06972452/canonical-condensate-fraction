import BoseEinstein.OpenArmWholePeriodOpenUnaryClippedPins

/-! The original canonical supported half mass at the dilute scale. -/

namespace BoseEinstein

open MeasureTheory Set MarkedSegment OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section

variable (b : Box) (temp : Temperature) (k : ℕ) (v : Interaction)
variable (r u clearance : ℝ) (cap visitors : ℕ)

local notation "H" => Subtype.val (wholePeriodCanonicalHalfTime temp)
local notation "T" => WholePeriodBath.armDuration (2 * H) k
local notation "S" => wholePeriodCanonicalStitch b temp k

set_option maxHeartbeats 1750000 in
/-- Uniform original-branch half mass once the explicit scale and
Gaussian winding budgets hold. The frozen pin gap is obtained on the
actual root-removed prior and the actual positive canonical weight. -/
theorem exists_wholePeriodCanonicalSupportedHalfMass_of_scales :
    ∃ (c : ℝ) (M : ℝ≥0∞), 0 < c ∧ M < ∞ ∧
    ∀ (x y : Torus b.side) (spread : ℝ),
      0 < r → 0 < u → u ≤ 1 / 4 → 0 < spread →
      24 * r ≤ b.side.val / 2 →
      4 * u ^ (1 / 4 : ℝ) < H →
      T ≤ spread * r ^ 2 →
      u < WholePeriodBath.diluteThreshold (2 * H) T r →
      confinementRange v ≤ u ^ (4 / 5 : ℝ) →
      3 * u ^ (4 / 5 : ℝ) ≤ 2 * r →
      u ^ (1 / 16 : ℝ) ≤ clearance →
      ENNReal.ofReal ((1 + deletionTerminalWindingRemainder b.side T) ^ 3) * (2 : ℝ≥0∞)⁻¹ ≤
        1 - (WholePeriodBath.qualityLoss c M T (2 * H) spread k u +
          DeletionArmBathGeometry.bathLoss H (visitors * ((2 * halfPieces k : ℕ) : ℝ)) u) →
      WholePeriodCanonicalSupportedHalfMass b temp k v r u clearance cap visitors x y := by
  obtain ⟨c,M,hc,hM,hQuality⟩ := WholePeriodBath.exists_qualityLoss_deletionArmGood
  refine ⟨c,M,hc,hM,?_⟩
  intro x y spread hr hu hu₁ hSpread hSide hBuffer hTime hThreshold hRange hRoom hClear hBudget
  have hH : 0 < H := (wholePeriodCanonicalHalfTime temp).property
  have hβ : 0 < 2 * H := mul_pos (by norm_num) hH
  have hT := WholePeriodBath.armDuration_pos hβ k
  have hScales := WholePeriodBath.diluteTimeBounds_of_lt_threshold hβ hT hr hu hThreshold
  have hU : u ≤ 1 := hu₁.trans (by norm_num)
  have hw : 0 ≤ u ^ (1 / 4 : ℝ) := Real.rpow_nonneg hu.le _
  have hd : u ^ (7 / 4 : ℝ) ≤ u ^ (1 / 4 : ℝ) / 4 := by
    have hp := (Real.rpow_le_rpow_of_exponent_ge hu hU (by norm_num : (1 : ℝ) ≤ 3 / 2))
    rw [Real.rpow_one] at hp
    rw [show (7 / 4 : ℝ) = 1 / 4 + 3 / 2 by norm_num, Real.rpow_add hu]
    exact (mul_le_mul_of_nonneg_left (hp.trans hu₁) hw).trans_eq (by ring)
  have hGap : confinementRange v + 2 * (u ^ (1 / 16 : ℝ) / 10) < clearance := by
    linarith only [hRange, hScales.pin_gap, hClear, Real.rpow_nonneg hu.le (1 / 16 : ℝ)]
  intro a d m root F hF
  let st := S a d m
  let t := st.emptySelectionRootTag root F hF
  let fill := st.canonicalFreezeFill root
  have hHalf : st.halfTime.val = H := rfl
  have hDuration : st.armDuration.val = T := by
    rw [st.armDuration_val, hHalf, WholePeriodBath.armDuration]
    ring
  have hHalfLe : H ≤ st.armDuration.val := by
    rw [st.armDuration_val, hHalf]
    have hk : (1 : ℝ) ≤ halfPieces k := by exact_mod_cast (WholePeriodBath.halfPieces_pos k)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hk hH.le
  have hBuffer' : u ^ (1 / 4 : ℝ) < st.halfTime.val := by
    rw [hHalf]
    linarith only [hBuffer, hw]
  have hCap : u ^ (1 / 4 : ℝ) ≤ st.armDuration.val / 4 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
    rw [mul_comm]
    exact hBuffer.le.trans hHalfLe
  filter_upwards [st.rootRemovedFreezeRecordMeasure_frozenPiecePins_fit_ae t x y r u clearance cap visitors fill] with z hFit
  intro hz e he j hj
  have hNZ := st.testedArm_ne_zero_of_openRootPositiveFrozenBase_ne_zero t v x y r u clearance cap visitors fill z hz j
  have hPins := st.openRootUnaryBathPinGap_of_fitted_frozen t v x y r u clearance cap visitors fill z j hNZ
    hFit hBuffer'
  let a₀ := localTorusPositionLift b.side ((st.openRootAcceptedPins t x y z j).1 0)
  let a₁ := deletionTerminalArmEnd b.side a₀ ((st.openRootAcceptedPins t x y z j).2 0)
  have hChord : openArmLiftedNorm (a₁ - a₀) ≤ 6 * r := by
    rw [openArmLiftedNorm_terminalChart_sub, localTorusPositionProject_lift]
    exact st.openRootAcceptedPins_dist_le_of_tested_ne_zero t v x y r u clearance cap visitors fill z j hNZ
  apply st.openRootTestedArm_half_le_of_bath_pin_gap t v x y r u clearance cap visitors fill z j hNZ hu hU hr hSide
    hBuffer' hCap hd (by rw [hDuration]; exact hScales.coarse_drift) (by rw [hDuration]; exact hScales.fine_drift)
    hRange (by linarith only [hRoom,hRange,hr]) (by linarith only [hRoom,hRange]) hGap hPins
    (WholePeriodBath.qualityLoss c M T (2 * H) spread k u)
  · dsimp only
    rw [hDuration,hHalf]
    exact hQuality hβ hr hu hSpread (confinementRange_pos v).le hRange k le_rfl hTime hThreshold a₀ a₁ hChord
  · unfold OpenArmWholePeriodStitch.openRootUnaryBathLoss
    rw [hDuration,hHalf]
    exact hBudget

end
end BoseEinstein
