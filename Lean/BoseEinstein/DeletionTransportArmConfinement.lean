import BoseEinstein.MarkedSegmentWiener
import BoseEinstein.OpenArmBridgeContact

/-!
# Confinement of a retained pinned arm

The zero-chord case of the lifted bridge tail controls the centered noise of
the actual arm. A chord of length at most `6r` leaves a margin of `4r` inside
the confinement ball of radius `10r`.
-/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere (CoordinatePaths coordinateBridge coordinateBridge_endpoints)
open OAI.HardSphere.Bridge OAI.HardSphere.GaussianPacking
open OAI.HardSphere.Wiener (Time bridgeLaw)
open scoped ENNReal

noncomputable section

/-- The physical Euclidean norm of a vector in the coordinates of `leg`. -/
def openArmLiftedNorm (z : Point) : ℝ := ‖(WithLp.toLp 2 z : EuclideanSpace ℝ (Fin 3))‖

theorem continuous_openArmLiftedNorm : Continuous openArmLiftedNorm :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).norm

/-- Noise whose actual lifted arm remains in the closed confinement ball
about the incoming pin throughout the arm's duration. -/
def openArmConfined (t : ℝ) (a x : Point) (R : ℝ) : Set Noise :=
  {β | ∀ s : Time, openArmLiftedNorm (leg t a x β s - a) ≤ R}

theorem isClosed_openArmConfined (t : ℝ) (a x : Point) (R : ℝ) :
    IsClosed (openArmConfined t a x R) := by
  rw [show openArmConfined t a x R =
    ⋂ s : Time, {β | openArmLiftedNorm (leg t a x β s - a) ≤ R} by
      ext β
      simp [openArmConfined]]
  refine isClosed_iInter fun s ↦ isClosed_le ?_ continuous_const
  exact continuous_openArmLiftedNorm.comp
    (((continuous_eval_const s).comp (leg_continuous t a x)).sub continuous_const)

theorem measurableSet_openArmConfined (t : ℝ) (a x : Point) (R : ℝ) :
    MeasurableSet (openArmConfined t a x R) := (isClosed_openArmConfined t a x R).measurableSet

/-- The arm test is also measurable in both lifted endpoint positions. -/
theorem measurableSet_openArmConfined_endpoints (t R : ℝ) :
    MeasurableSet {p : Point × Point × Noise | p.2.2 ∈ openArmConfined t p.1 p.2.1 R} := by
  rw [show {p : Point × Point × Noise | p.2.2 ∈ openArmConfined t p.1 p.2.1 R} =
    ⋂ s : Time, {p : Point × Point × Noise |
      openArmLiftedNorm (leg t p.1 p.2.1 p.2.2 s - p.1) ≤ R} by
      ext p
      simp [openArmConfined]]
  refine (isClosed_iInter fun s ↦ isClosed_le (continuous_openArmLiftedNorm.comp ?_)
    continuous_const).measurableSet
  change Continuous (fun p : Point × Point × Noise ↦ fun j ↦
    mean p.1 p.2.1 s j + Real.sqrt (2 * t) * p.2.2 j s - p.1 j)
  unfold mean
  fun_prop

private def coordinateArmNoise (β : CoordinatePaths 1) : Noise := fun j ↦ β (0, j)

private def armDirectionIndex : Fin 3 ≃ OAI.HardSphere.Direction 1 where
  toFun j := (0, j)
  invFun j := j.2
  left_inv _ := rfl
  right_inv _ := Prod.ext (Subsingleton.elim _ _) rfl

private theorem coordinateArmNoise_preserving :
    MeasurePreserving coordinateArmNoise (coordinateBridge 1) law := by
  exact measurePreserving_piCongrLeft (fun _ : Fin 3 ↦ bridgeLaw) armDirectionIndex.symm

/-- The Gaussian tail for the centered fluctuation of the lifted arm. -/
theorem exists_openArm_centeredFluctuation_tail :
    ∃ (c : ℝ) (M : ℝ≥0∞), 0 < c ∧ M < ∞ ∧ ∀ {t R : ℝ}, 0 < t → 0 ≤ R →
      law {β | ∃ s : Time, R < openArmLiftedNorm (leg t 0 0 β s)} ≤
        M * ENNReal.ofReal (Real.exp (-c * R ^ 2 / t)) := by
  obtain ⟨c, M, hc, hM, hTail⟩ := MarkedSegment.exists_bridge_cutDisplacement_tail
  refine ⟨c, M, hc, hM, ?_⟩
  intro t R ht hR
  let U : Set Noise := {β | ∃ s : Time, R < openArmLiftedNorm (leg t 0 0 β s)}
  have hU : MeasurableSet U := by
    rw [show U = ⋃ s : Time, {β | R < openArmLiftedNorm (leg t 0 0 β s)} by
      ext β
      simp [U]]
    exact (isOpen_iUnion fun s ↦ isOpen_lt continuous_const
      (continuous_openArmLiftedNorm.comp ((continuous_eval_const s).comp (leg_continuous t 0 0)))).measurableSet
  let L : SideLength := ⟨1, by norm_num⟩
  change law U ≤ _
  rw [← coordinateArmNoise_preserving.measure_preimage hU.nullMeasurableSet]
  refine (measure_mono_ae ?_).trans (hTail ht hR L 0 0)
  filter_upwards [coordinateBridge_endpoints 1] with β hβ hEscape
  obtain ⟨s, hs⟩ := hEscape
  have hLength : openArmLiftedNorm (leg t 0 0 (coordinateArmNoise β) s) =
      MarkedSegment.liftedEuclideanSeparation (MarkedSegment.liftedBridge L t 0 β) 0 s := by
    rw [openArmLiftedNorm, EuclideanSpace.norm_eq, MarkedSegment.liftedEuclideanSeparation]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    simp [leg, mean, coordinateArmNoise, (hβ (0, j)).1, Real.norm_eq_abs]
    rw [← abs_mul, ← abs_mul, sq_abs]
  refine ⟨s, ?_⟩
  simpa [MarkedSegment.liftedEndpointDisplacement] using ((lt_of_lt_of_eq hs hLength).trans_le
    (MarkedSegment.liftedEuclideanSeparation_le (MarkedSegment.liftedBridge L t 0 β) 0 s))

private theorem openArm_liftedNorm_le (t : ℝ) (a x : Point) (β : Noise) (s : Time) :
    openArmLiftedNorm (leg t a x β s - a) ≤
      openArmLiftedNorm (x - a) + openArmLiftedNorm (leg t 0 0 β s) := by
  let v : Point → EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2
  have hSplit : v (leg t a x β s - a) = (s : ℝ) • v (x - a) + v (leg t 0 0 β s) := by
    ext j
    change mean a x s j + Real.sqrt (2 * t) * β j s - a j =
      (s : ℝ) * (x j - a j) + (mean 0 0 s j + Real.sqrt (2 * t) * β j s)
    simp [mean]
    ring
  change ‖v (leg t a x β s - a)‖ ≤ ‖v (x - a)‖ + ‖v (leg t 0 0 β s)‖
  rw [hSplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg s.property.1]
  exact mul_le_of_le_one_left (norm_nonneg _) s.property.2

/-- A `6r` chord bounds the probability of rejecting the actual arm for
leaving its lifted `10r` confinement ball. -/
theorem exists_openArm_confinement_loss :
    ∃ (c : ℝ) (M : ℝ≥0∞), 0 < c ∧ M < ∞ ∧ ∀ {t r : ℝ}, 0 < t → 0 ≤ r →
      ∀ a x : Point, openArmLiftedNorm (x - a) ≤ 6 * r →
      law (openArmConfined t a x (10 * r))ᶜ ≤ M * ENNReal.ofReal (Real.exp (-c * r ^ 2 / t)) := by
  obtain ⟨c, M, hc, hM, hTail⟩ := exists_openArm_centeredFluctuation_tail
  refine ⟨16 * c, M, by positivity, hM, ?_⟩
  intro t r ht hr a x hChord
  have hSub : (openArmConfined t a x (10 * r))ᶜ ⊆
      {β | ∃ s : Time, 4 * r < openArmLiftedNorm (leg t 0 0 β s)} := by
    intro β hβ
    simp only [mem_compl_iff, openArmConfined, mem_ofPred_eq, not_forall, not_le] at hβ
    obtain ⟨s, hs⟩ := hβ
    exact ⟨s, by linarith only [openArm_liftedNorm_le t a x β s, hs, hChord]⟩
  refine (measure_mono hSub).trans ((hTail ht (by positivity : 0 ≤ 4 * r)).trans_eq ?_)
  rw [show -c * (4 * r) ^ 2 / t = -(16 * c) * r ^ 2 / t by ring]

/-- If the duration is at most `b * r²`, the loss is exponentially small
in the reciprocal time parameter, uniformly over retained endpoints. -/
theorem exists_openArm_confinement_loss_of_time_le :
    ∃ (c : ℝ) (M : ℝ≥0∞), 0 < c ∧ M < ∞ ∧ ∀ {t r b : ℝ}, 0 < t → 0 ≤ r → 0 < b →
      t ≤ b * r ^ 2 → ∀ a x : Point, openArmLiftedNorm (x - a) ≤ 6 * r →
      law (openArmConfined t a x (10 * r))ᶜ ≤ M * ENNReal.ofReal (Real.exp (-c / b)) := by
  obtain ⟨c, M, hc, hM, hTail⟩ := exists_openArm_confinement_loss
  refine ⟨c, M, hc, hM, ?_⟩
  intro t r b ht hr hb htb a x hx
  refine (hTail ht hr a x hx).trans (mul_le_mul' le_rfl ?_)
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  rw [div_le_div_iff₀ ht hb]
  calc
    -c * r ^ 2 * b = -c * (b * r ^ 2) := by ring
    _ ≤ -c * t := mul_le_mul_of_nonpos_left htb (neg_nonpos.mpr hc.le)

end
end BoseEinstein
