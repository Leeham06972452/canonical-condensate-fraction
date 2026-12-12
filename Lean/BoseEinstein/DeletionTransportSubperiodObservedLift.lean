import BoseEinstein.DeletionTransportSubperiodObservedPins

/-! # Common lifts from recorded subperiod visitors -/

namespace BoseEinstein

open MeasureTheory Set OpenArmFreezeContext
open OAI.HardSphere OAI.HardSphere.GaussianPacking OAI.HardSphere.Bridge
open OAI.HardSphere.Wiener (Time)
open scoped ENNReal

noncomputable section

/-- A physical modulus on an interval bounds its entire diameter by the
number of physical time bins times the modulus bound. -/
theorem MarkedSegment.PieceOscillation.dist_le_ceil_mul {X : Type*} [PseudoMetricSpace X]
    {ω : ℝ → X} {t δ e : ℝ} (ht : 0 < t) (hδ : 0 < δ)
    (hOsc : MarkedSegment.PieceOscillation ω (Icc 0 t) δ e)
    {s q : ℝ} (hs : s ∈ Icc 0 t) (hq : q ∈ Icc 0 t) :
    dist (ω s) (ω q) ≤ (⌈t / δ⌉₊ : ℝ) * e := by
  let n := ⌈t / δ⌉₊
  let g (j : ℕ) := (1 - (j : ℝ) / n) * s + ((j : ℝ) / n) * q
  have hn : 0 < n := Nat.ceil_pos.mpr (div_pos ht hδ)
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hN : t ≤ (n : ℝ) * δ := (div_le_iff₀ hδ).mp (Nat.le_ceil _)
  have hGmem (j : ℕ) (hj : j ≤ n) : g j ∈ Icc 0 t := by
    have hJ₀ : 0 ≤ (j : ℝ) / n := by positivity
    have hJ₁ : (j : ℝ) / n ≤ 1 := (div_le_one₀ hn').mpr (by exact_mod_cast hj)
    have ha := mul_le_mul_of_nonneg_left hs.2 (sub_nonneg.mpr hJ₁)
    have hb := mul_le_mul_of_nonneg_left hq.2 hJ₀
    refine ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr hJ₁) hs.1) (mul_nonneg hJ₀ hq.1), ?_⟩
    change (1 - (j : ℝ) / n) * s + ((j : ℝ) / n) * q ≤ t
    linarith only [ha, hb]
  have hGap : |q - s| ≤ t := abs_le.mpr ⟨by linarith only [hq.1, hs.2], by linarith only [hq.2, hs.1]⟩
  have hStep (j : ℕ) : |g (j + 1) - g j| ≤ δ := by
    have he : g (j + 1) - g j = (q - s) / n := by
      dsimp [g]
      push_cast
      ring
    rw [he, abs_div, abs_of_pos hn']
    exact (div_le_iff₀ hn').mpr ((hGap.trans hN).trans_eq (mul_comm _ _))
  have hBegin : g 0 = s := by simp [g]
  have hEnd : g n = q := by simp [g, div_self hn'.ne']
  have hChain (j : ℕ) (hj : j ≤ n) : dist (ω (g j)) (ω s) ≤ (j : ℝ) * e := by
    induction j with
    | zero => simp [hBegin]
    | succ j ih =>
      have hPrev : j ≤ n := by omega
      have hThis := hOsc (g (j + 1)) (hGmem _ hj) (g j) (hGmem _ hPrev) (hStep j)
      calc
        _ ≤ dist (ω (g (j + 1))) (ω (g j)) + dist (ω (g j)) (ω s) := dist_triangle _ _ _
        _ ≤ e + (j : ℝ) * e := add_le_add hThis (ih hPrev)
        _ = _ := by push_cast; ring
  rw [dist_comm, ← hEnd]
  exact hChain n le_rfl

/-- The chart radius needed for the whole observed visitor lift.
The time-bin term bounds its displacement from the observed visit. -/
def subperiodObservedFrozenBound (t u r : ℝ) : ℝ :=
  12 * r + (deletionArmBinCount t u (1 / 4) : ℝ) * (u ^ (1 / 16 : ℝ) / 10)

variable {b : Box} {Ω : Type*} [MeasurableSpace Ω]

set_option maxHeartbeats 1000000 in
/-- Recenter each actual same-half visitor at one of its observed
visits. The chosen translation projects to zero and the whole regular
lift stays in an explicit ball around the retained anchor. -/
theorem exists_subperiodLocalFrozenBath_shift_of_staticTests
    (D : OpenArmSubperiodFreezeData Ω (Fin b.particles) (Fin b.particles) b.side)
    (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))
    (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
    (fill : CanonicalSubperiodLift b) (z : Ω × (FrozenArm F → CanonicalSubperiodLift b))
    (j : RemainingArm F) (p : LabelledEndpoints ⟨1, b.side⟩) (ht : 0 < D.duration) (hu : 0 < D.u) :
    let a := localTorusPositionLift b.side (p.1 0)
    let x := deletionTerminalArmEnd b.side a (p.2 0)
    let H := subperiodLocalFrozenBath F D.duration z.2 j (p.1 0) D.r
    subperiodRetainedStaticTests D F baseline fill z j (subperiodCanonicalAnchorTag τ σ j.val) a x →
    ∃ shift : H → Point,
      (∀ i, localTorusPositionProject b.side (shift i) = 0) ∧
      ∀ (i : H) (s : Time), openArmLiftedNorm (leg D.duration (z.2 i).2.1
        (z.2 i).2.2.1 (z.2 i).2.2.2 s + shift i - a) ≤
          subperiodObservedFrozenBound D.duration D.u D.r := by
  classical
  intro a x H hStatic
  have ha : deletionTerminalArmAnchor b.side a = p.1 0 := localTorusPositionProject_lift b.side _
  have hStats := subperiodLocalFrozenBath_staticTests D F baseline fill z j ht _ a x hStatic
  have hVisit (i : H) : ∃ s : Time,
      torusDistance b.side (p.1 0) (openArmPinnedSamplePath b.side D.duration (z.2 i).2 s 0) < 12 * D.r :=
    (Finset.mem_filter.mp i.property).2.2
  let v (i : H) := Classical.choose (hVisit i)
  let ℓ (i : H) (s : Time) := leg D.duration (z.2 i).2.1 (z.2 i).2.2.1 (z.2 i).2.2.2 s
  let center (i : H) := deletionTerminalArmEnd b.side a (openArmPinnedSamplePath b.side D.duration (z.2 i).2 (v i) 0)
  let shift (i : H) := center i - ℓ i (v i)
  have hCenter (i : H) : openArmLiftedNorm (center i - a) ≤ 12 * D.r := by
    change ‖(WithLp.toLp 2 (fun k ↦ center i k - a k) : Position)‖ ≤ _
    rw [show (fun k ↦ center i k - a k) = fun k ↦
        torusLocalPosition b.side (deletionTerminalArmAnchor b.side a)
          (openArmPinnedSamplePath b.side D.duration (z.2 i).2 (v i) 0) k from
      deletionTerminalArmEnd_sub b.side a _]
    change ‖torusLocalPosition b.side (deletionTerminalArmAnchor b.side a)
      (openArmPinnedSamplePath b.side D.duration (z.2 i).2 (v i) 0)‖ ≤ _
    rw [norm_torusLocalPosition, ha]
    exact (Classical.choose_spec (hVisit i)).le
  have hClock (s : Time) : openArmElapsedClock D.duration (D.duration * (s : ℝ)) = s := by
    have hm : D.duration * (s : ℝ) ∈ Icc (0 : ℝ) D.duration :=
      ⟨mul_nonneg ht.le s.property.1, mul_le_of_le_one_right ht.le s.property.2⟩
    apply Subtype.ext
    rw [openArmElapsedClock_val ht hm, mul_comm, mul_div_cancel_right₀ _ ht.ne']
  refine ⟨shift, ?_, ?_⟩
  · intro i
    have hPr : localTorusPositionProject b.side (center i) =
        openArmPinnedSamplePath b.side D.duration (z.2 i).2 (v i) 0 :=
      deletionTerminalArmEnd_projects b.side _ _
    change localTorusPositionProject b.side (center i - ℓ i (v i)) = 0
    rw [localTorusPositionProject_sub, hPr, openArmPinnedSamplePath_apply]
    exact sub_self _
  · intro i s
    have hI : i.val ∈ subperiodLocalFrozenBath F D.duration z.2 j (deletionTerminalArmAnchor b.side a) D.r := by
      rw [ha]
      exact i.property
    have hOsc := (hStats.2 ⟨i.val, hI⟩).1
    have hMem (q : Time) : D.duration * (q : ℝ) ∈ Icc (0 : ℝ) D.duration :=
      ⟨mul_nonneg ht.le q.property.1, mul_le_of_le_one_right ht.le q.property.2⟩
    have hRange : dist (WithLp.toLp 2 (ℓ i s) : Position) (WithLp.toLp 2 (ℓ i (v i)) : Position) ≤
        (deletionArmBinCount D.duration D.u (1 / 4) : ℝ) * (D.u ^ (1 / 16 : ℝ) / 10) := by
      have hd := MarkedSegment.PieceOscillation.dist_le_ceil_mul ht (Real.rpow_pos_of_pos hu _) hOsc
        (hMem s) (hMem (v i))
      simpa only [openArmPinnedEval, hClock, ℓ, deletionArmBinCount] using hd
    have hEq : (WithLp.toLp 2 (ℓ i s + shift i - a) : Position) =
        (WithLp.toLp 2 (center i - a) : Position) +
          ((WithLp.toLp 2 (ℓ i s) : Position) - WithLp.toLp 2 (ℓ i (v i))) := by
      ext k
      change ℓ i s k + (center i k - ℓ i (v i) k) - a k =
        center i k - a k + (ℓ i s k - ℓ i (v i) k)
      ring
    change ‖(WithLp.toLp 2 (ℓ i s + shift i - a) : Position)‖ ≤ _
    rw [hEq]
    exact (norm_add_le _ _).trans (add_le_add (hCenter i) (by rwa [dist_eq_norm] at hRange))

end
end BoseEinstein
