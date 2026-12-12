import BoseEinstein.OpenArmWholePeriodOpenEdgeSupported

/-! Uniform actual crossed edge means for the canonical warm branches. -/

namespace BoseEinstein

open MeasureTheory Set MarkedSegment OpenArmFreezeContext OAI.HardSphere
open scoped ENNReal Classical

noncomputable section

variable (b : Box) (T : Temperature) (k : ℕ) (v : Interaction)
variable (r u clearance : ℝ) (cap visitors : ℕ)

local notation "S" => wholePeriodCanonicalStitch b T k
local notation "P" => Equiv.Perm (Fin b.particles)

/-- The explicit coefficient is uniform over the actual marked canonical
stitches at fixed temperature and arm piece count. -/
def wholePeriodCanonicalEdgeMean : ℝ :=
  (2 * (((2 * halfPieces k : ℕ) : ℝ) ^ 2 * ((wholePeriodCanonicalHalfTime T).val + 1)) *
    (6 * (Real.sqrt (2 * Real.pi))⁻¹) ^ 3) * u ^ (11 / 40 : ℝ)

private theorem wholePeriodDiluteEdgeMean_eq_canonical (a c : P) (m : Fin b.particles → Bool) :
    (S a c m).wholePeriodDiluteEdgeMean u = wholePeriodCanonicalEdgeMean T k u := by
  have hPieces : (S a c m).lengths.length + 1 = halfPieces k := (S a c m).pieceCount
  unfold OpenArmWholePeriodStitch.wholePeriodDiluteEdgeMean OpenArmWholePeriodStitch.wholePeriodMutualMeshCoefficient
    wholePeriodCanonicalEdgeMean
  simp only [OpenArmWholePeriodStitch.MutualMeshClockTag, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, hPieces, Nat.cast_mul]
  change _ = _
  rw [pow_two]
  rfl

/-- The last quantitative branch hypothesis for the physical edge mean:
the local unary test retains half the free pinned law on every relevant
nonzero-base arm. -/
def WholePeriodCanonicalSupportedHalfMass (x y : Torus b.side) : Prop :=
  ∀ (a c : P) (m : Fin b.particles → Bool) (i : (S a c m).Active) (F : Finset (S a c m).Active) (hi : i ∉ F),
    let st := S a c m
    let t := st.emptySelectionRootTag i F hi
    let fill := st.canonicalFreezeFill i
    ∀ᵐ z ∂st.rootRemovedFreezeRecordMeasure F i,
      st.openRootPositiveFrozenBase t v x y r u clearance cap visitors fill z ≠ 0 →
      ∀ e ∈ st.openRootObservedCutoff i x r cap F z, ∀ j ∈ e.toFinset,
        (2 : ℝ≥0∞)⁻¹ ≤ st.openRootTestedArmKernel i v x y r u clearance cap visitors F fill j z univ

private theorem four_fifths_rpow_le_half_sixteenth {z : ℝ} (hz : 0 < z) (hz₁ : z ≤ 1 / 4) :
    z ^ (4 / 5 : ℝ) ≤ (1 / 2 : ℝ) * z ^ (1 / 16 : ℝ) := by
  have hz' : z ≤ 1 := by linarith only [hz₁]
  have hp : z ^ (59 / 80 : ℝ) ≤ (1 / 2 : ℝ) := by
    calc
      _ ≤ z ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hz hz' (by norm_num)
      _ ≤ (1 / 4 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hz.le hz₁ (by norm_num)
      _ = _ := by rw [← Real.sqrt_eq_rpow]; norm_num
  rw [show (4 / 5 : ℝ) = 59 / 80 + 1 / 16 by norm_num, Real.rpow_add hz]
  exact mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hz.le _)

/-- Half free-mass retention and the macroscopic scale inequalities give
the supported mean needed for the positive canonical expansion. The
variance and pin-gap inequalities are consequences of the dilute cutoff. -/
theorem wholePeriodCanonicalSupportedMean_of_halfMass (x y : Torus b.side)
    (hSide : 2 * (31 * r) ≤ b.side.val / 2)
    (hu : 0 < u) (hu₁ : u ≤ 1 / 4) (hBuffer : 4 * u ^ (1 / 4 : ℝ) < (wholePeriodCanonicalHalfTime T).val)
    (hRange : confinementRange v ≤ u ^ (4 / 5 : ℝ)) (hClear : u ^ (1 / 16 : ℝ) ≤ clearance)
    {ε : ℝ} (hε : wholePeriodCanonicalEdgeMean T k u ≤ ε)
    (hHalf : WholePeriodCanonicalSupportedHalfMass b T k v r u clearance cap visitors x y) :
    WholePeriodCanonicalSupportedMean b T k v r u clearance cap visitors ε x y := by
  intro a c m i F hi
  let st := S a c m
  have hu₁' : u ≤ 1 := by linarith only [hu₁]
  change 4 * u ^ (1 / 4 : ℝ) < st.halfTime.val at hBuffer
  have hBuffer' : 2 * u ^ (1 / 4 : ℝ) < st.halfTime.val := by
    linarith only [hBuffer, Real.rpow_nonneg hu.le (1 / 4 : ℝ)]
  have hDuration : st.halfTime.val ≤ st.armDuration.val := by
    rw [st.armDuration_val]
    have hn : (1 : ℝ) ≤ halfPieces k := by
      exact_mod_cast (show 1 ≤ halfPieces k by unfold halfPieces; omega)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hn st.halfTime.property.le
  have hCap : u ^ (1 / 4 : ℝ) ≤ st.armDuration.val / 4 := by linarith only [hDuration, hBuffer]
  have hFine : u ^ (7 / 4 : ℝ) ≤ u ^ (1 / 4 : ℝ) / 4 := by
    have hp := (Real.rpow_le_rpow_of_exponent_ge hu hu₁' (by norm_num : (1 : ℝ) ≤ 3 / 2))
    rw [Real.rpow_one] at hp
    rw [show (7 / 4 : ℝ) = 1 / 4 + 3 / 2 by norm_num, Real.rpow_add hu]
    exact (mul_le_mul_of_nonneg_left (hp.trans hu₁) (Real.rpow_nonneg hu.le _)).trans_eq (by ring)
  have hGap : confinementRange v + 2 * (u ^ (1 / 16 : ℝ) / 10) < clearance := by
    linarith only [hRange, four_fifths_rpow_le_half_sixteenth hu hu₁, hClear, Real.rpow_pos_of_pos hu (1 / 16 : ℝ)]
  have hEdge : st.wholePeriodDiluteEdgeMean u ≤ ε := by
    rw [wholePeriodDiluteEdgeMean_eq_canonical b T k u a c m]
    exact hε
  exact st.openRootSupportedMeanBound_of_halfMass (st.emptySelectionRootTag i F hi) v x y r u clearance cap visitors
    (st.canonicalFreezeFill i) hSide hu hu₁' hBuffer' hCap hFine hRange hGap hEdge (hHalf a c m i F hi)

end
end BoseEinstein
