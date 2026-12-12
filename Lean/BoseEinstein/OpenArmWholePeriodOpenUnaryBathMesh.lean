import BoseEinstein.OpenArmWholePeriodOpenUnarySelf

/-! A finite Gaussian mesh for contacts with the actual frozen visitors. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory Set MarkedSegment OpenArmFreezeContext
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.Bridge OAI.HardSphere.GaussianPacking
open OAI.HardSphere.PathCutoff
open scoped Classical ENNReal

open private exists_halfPeriod_meshTime legVariance_ge_of_buffer_slack
  mutualMeshClock_pin_elapsed_mem from BoseEinstein.OpenArmWholePeriodOpenContactCover
open private readPath from BoseEinstein.OpenArmWholePeriodOpenEdgeMean
open private dist_lift_le_torusDistance from BoseEinstein.DeletionTransportCanonicalBathMatch
open private openArm_meshCost_dilute_scale from BoseEinstein.OpenArmBridgeContactScales

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
variable [Fintype s.Exterior]
variable (v : Interaction) (x y : Torus b.side) (r u clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "F" => t.frozen
local notation "Z" => s.OpenRootFreezeRecord t.root F
local notation "R" => RemainingArm F
local notation "T" => s.armDuration.val
local notation "h₀" => s.halfTime.val
local notation "pin" => s.openRootAcceptedPins t x y
local notation "V" => s.openRootUnaryVisitors t x y r u clearance cap visitors fill
local notation "tested" => s.openRootTestedArmKernel t.root v x y r u clearance cap visitors F fill
local notation "frozenPath" => s.openRootUnaryFrozenPath t x y fill

/-- A potential bath contact near a moving pin has a simultaneously
nearby, distinct and separated physical frozen pin. -/
def OpenRootUnaryBathPinGap (z : Z) (j : R) (buffer gap : ℝ) : Prop :=
  ∀ (c : Bool) (i l : Fin b.particles), i ≠ l →
    (s.physicalFreezeHalfPieces F c).owner i () = some j →
    s.edgeIndex.symm (c,l) ∈ V z j →
    ∀ (q : Time) (d : Bool),
      T * |(s.freezeSlotClock (c,i) q : ℝ) - (subperiodBufferPin d : ℝ)| ≤ buffer →
      ∃ e : Bool, h₀ * |(q : ℝ) - (subperiodBufferPin e : ℝ)| ≤ buffer ∧
        gap ≤ torusDistance b.side (subperiodBufferPosition (pin z j) d)
          (localTorusPositionProject b.side (frozenPath z (s.edgeIndex.symm (c,l)) (subperiodBufferPin e)))

omit [Fintype s.Exterior] in
private theorem normalizedFrozenOscillation {g : C(Time, Fin 3 → ℝ)} {step bound : ℝ}
    (hg : PieceOscillation
      (fun q ↦ (WithLp.toLp 2 (g (openArmElapsedClock h₀ q)) : Position)) (Icc 0 h₀) step bound)
    (q q' : Time) (hStep : h₀ * |(q : ℝ) - (q' : ℝ)| ≤ step) :
    torusDistance b.side (localTorusPositionProject b.side (g q))
      (localTorusPositionProject b.side (g q')) ≤ bound := by
  have hTime (p : Time) : h₀ * (p : ℝ) ∈ Icc 0 h₀ :=
    ⟨mul_nonneg s.halfTime.property.le p.property.1, mul_le_of_le_one_right s.halfTime.property.le p.property.2⟩
  have hClock (p : Time) : openArmElapsedClock h₀ (h₀ * (p : ℝ)) = p := by
    apply Subtype.ext
    rw [openArmElapsedClock_val s.halfTime.property (hTime p), mul_comm,
      mul_div_cancel_right₀ _ s.halfTime.property.ne']
  have hStep' : |h₀ * (q : ℝ) - h₀ * (q' : ℝ)| ≤ step := by
    rwa [← mul_sub, abs_mul, abs_of_pos s.halfTime.property]
  have h := hg _ (hTime q) _ (hTime q') hStep'
  dsimp only at h
  rw [hClock, hClock, dist_eq_norm, norm_sub_rev] at h
  exact (torusDistance_project_le_openArmLiftedNorm b.side _ _).trans h

omit [Fintype s.Exterior] in
private theorem freezeSlotClock_as_mesh (F₀ : Finset s.Active) (c : Bool) (i : Fin b.particles)
    (j : RemainingArm F₀) (hi : (s.physicalFreezeHalfPieces F₀ c).owner i () = some j) :
    ∃ g : s.MutualMeshClockTag, ∀ q : Time, s.freezeSlotClock (c,i) q = s.mutualMeshClock g q := by
  obtain ⟨e, he⟩ := s.exists_freezeSlot_eq_of_owner F₀ c i j hi
  let a := s.freezeArmIndex j.val
  refine ⟨(a.2,e), fun q ↦ ?_⟩
  simp only [freezeSlotClock, he, Sum.elim_inl]
  unfold freezePieceClock mutualMeshClock
  split <;> rfl

omit [Fintype s.Exterior] in
private theorem sampledVariance_of_outside_buffer {w d : ℝ} (hw : 0 ≤ w) (hCap : w ≤ T / 4)
    (hFine : d ≤ w / 4) (a a' : Time)
    (hOutside : ¬ ∃ c : Bool, T * |(a : ℝ) - (subperiodBufferPin c : ℝ)| ≤ w)
    (hStep : T * |(a : ℝ) - (a' : ℝ)| ≤ d) : w ≤ (legVariance T a' : ℝ) := by
  have hLeft : w < T * (a : ℝ) := by
    have h := lt_of_not_ge (fun h ↦ hOutside ⟨false,h⟩)
    change w < T * |(a : ℝ) - 0| at h
    rwa [sub_zero, abs_of_nonneg a.property.1] at h
  have hRight : w < T * (1 - (a : ℝ)) := by
    have h := lt_of_not_ge (fun h ↦ hOutside ⟨true,h⟩)
    change w < T * |(a : ℝ) - 1| at h
    rwa [abs_of_nonpos (sub_nonpos.mpr a.property.2), neg_sub] at h
  have hd₀ := mul_le_mul_of_nonneg_left (le_abs_self ((a : ℝ) - (a' : ℝ))) s.armDuration.property.le
  have hd₁ := mul_le_mul_of_nonneg_left (neg_le_abs ((a : ℝ) - (a' : ℝ))) s.armDuration.property.le
  exact legVariance_ge_of_buffer_slack s.armDuration.property hw hCap a'
    (by nlinarith only [hLeft, hStep, hFine, hd₀]) (by nlinarith only [hRight, hStep, hFine, hd₁])

/-- The local visitor bound counts the original half-period clocks times
the visitor cap, with one dilute Gaussian mesh on each possible pair. -/
def openRootUnaryBathLoss : ℝ≥0∞ :=
  DeletionArmBathGeometry.bathLoss h₀
    (visitors * ((2 * halfPieces k : ℕ) : ℝ)) u

set_option maxHeartbeats 2200000 in
/-- Outside a measurable set with dilute Gaussian cost, every confined,
regular centered bridge avoids its actual local frozen bath. -/
theorem exists_openRootUnaryBadBath
    (z : Z) (j : R) (hNZ : tested j z univ ≠ 0)
    (hu : 0 < u) (hu₁ : u ≤ 1)
    (hSide : 22 * r ≤ b.side.val / 2)
    (hBuffer : u ^ (1 / 4 : ℝ) < h₀) (hCap : u ^ (1 / 4 : ℝ) ≤ T / 4)
    (hFine : u ^ (7 / 4 : ℝ) ≤ u ^ (1 / 4 : ℝ) / 4)
    (hRange : confinementRange v ≤ u ^ (4 / 5 : ℝ))
    (hδRoom : confinementRange v + 2 * u ^ (4 / 5 : ℝ) ≤ 2 * r)
    {gap : ℝ} (hGap : confinementRange v + 2 * (u ^ (1 / 16 : ℝ) / 10) < gap)
    (hPins : s.OpenRootUnaryBathPinGap t x y r u clearance cap visitors fill z j
      (u ^ (1 / 4 : ℝ)) gap) :
    let a := localTorusPositionLift b.side ((pin z j).1 0)
    let a' := deletionTerminalArmEnd b.side a ((pin z j).2 0)
    ∃ E : Set Bridge.Noise, MeasurableSet E ∧ law E ≤ s.openRootUnaryBathLoss u visitors ∧
      ∀ β ∉ E, (∀ q : Time, openArmLiftedNorm (leg T a a' β q - a) ≤ 10 * r) →
      openArmPinnedSamplePath b.side T (a,a',β) ∈ s.wholePeriodPinnedRegularPath u (pin z j) →
      ∀ c (i l : Fin b.particles), i ≠ l →
        (s.physicalFreezeHalfPieces F c).owner i () = some j →
        s.edgeIndex.symm (c,l) ∈ V z j → ∀ q : Time,
          confinementRange v < torusDistance b.side
            (openArmPinnedSamplePath b.side T (a,a',β) (s.freezeSlotClock (c,i) q) 0)
            (localTorusPositionProject b.side (frozenPath z (s.edgeIndex.symm (c,l)) q)) := by
  intro a a'
  let w := u ^ (1 / 4 : ℝ)
  let d := u ^ (7 / 4 : ℝ)
  let δ := confinementRange v + 2 * u ^ (4 / 5 : ℝ)
  let N := deletionArmBinCount h₀ u (7 / 4)
  let C := s.MutualMeshClockTag
  let I := (↥(V z j) × C) × Fin N
  let q (i : I) := meshTime i.2 0
  let m (i : I) := s.mutualMeshClock i.1.2 (q i)
  let c (i : I) := localTorusPositionProject b.side (frozenPath z i.1.1.val (q i))
  let J := {i : I // w ≤ (legVariance T (m i) : ℝ)}
  let _ : Fintype J := Fintype.ofFinite _
  let Eᵢ (i : J) : Set Bridge.Noise :=
    {β | dist (leg T a a' β (m i.val)) (deletionTerminalArmEnd b.side a (c i.val)) ≤ δ}
  let E := ⋃ i, Eᵢ i
  have hw : 0 < w := Real.rpow_pos_of_pos hu _
  have hδ : 0 ≤ δ := add_nonneg (confinementRange_pos v).le (by positivity)
  have hδ' : δ ≤ 3 * u ^ (4 / 5 : ℝ) := by dsimp only [δ]; linarith only [hRange]
  obtain ⟨hCardV, hRegular⟩ := s.openRootUnaryVisitors_card_regular t v x y r u clearance cap visitors fill z j hNZ
  have hCardC : Fintype.card C = 2 * halfPieces k := by
    change Fintype.card (Bool × Fin (s.lengths.length + 1)) = _
    rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, s.pieceCount]
  have hCount : (Fintype.card J : ℝ) ≤
      (visitors * ((2 * halfPieces k : ℕ) : ℝ) * (h₀ + 1)) * u ^ (-(7 / 4) : ℝ) := by
    apply (Nat.cast_le.mpr (Fintype.card_le_of_injective Subtype.val Subtype.val_injective :
      Fintype.card J ≤ Fintype.card I)).trans
    apply DeletionArmBathGeometry.card_mesh_le (I := ↥(V z j) × C) s.halfTime.property hu hu₁
    rw [Fintype.card_prod, hCardC, Fintype.card_coe, Nat.cast_mul]
    gcongr
  have hMeasure : law E ≤ s.openRootUnaryBathLoss u visitors := by
    unfold openRootUnaryBathLoss DeletionArmBathGeometry.bathLoss
    calc
      _ ≤ ∑ i : J, law (Eᵢ i) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _ : J, ENNReal.ofReal ((2 * δ * (Real.sqrt (2 * Real.pi * w))⁻¹)^3) :=
        Finset.sum_le_sum fun i _ ↦ openArm_bridge_eval_ball_le T a a' _ _ hw i.property hδ
      _ ≤ _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hBase : 0 ≤ 2 * δ * (Real.sqrt (2 * Real.pi * w))⁻¹ := by positivity
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        apply ENNReal.ofReal_le_ofReal
        let A := (visitors : ℝ) * ((2 * halfPieces k : ℕ) : ℝ) * (h₀ + 1)
        have hN : 0 ≤ A * u ^ (-(7 / 4) : ℝ) := by
          exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
            (add_nonneg s.halfTime.property.le zero_le_one)) (Real.rpow_nonneg hu.le _)
        calc
          _ ≤ (A * u ^ (-(7 / 4) : ℝ)) *
            (2 * (3 * u ^ (4 / 5 : ℝ)) * (Real.sqrt (2 * Real.pi * w))⁻¹)^3 := by
              gcongr
          _ = _ := by
            simpa only [A, w, show (2 : ℝ) * 3 = 6 by norm_num] using
              openArm_meshCost_dilute_scale (A := 3) (B := A) hu
  refine ⟨E, MeasurableSet.iUnion (fun i ↦ measurableSet_le
    ((leg_eval_measurable T a a' _).dist measurable_const) measurable_const), hMeasure, ?_⟩
  intro β hβ hConf hReg phase i l hil hi hl q₀
  by_contra hHit
  let f : ↥(V z j) := ⟨s.edgeIndex.symm (phase,l),hl⟩
  obtain ⟨g,hg⟩ := s.freezeSlotClock_as_mesh F phase i j hi
  specialize hg q₀
  let p := s.mutualMeshClock g q₀
  let γ := openArmPinnedSamplePath b.side T (a,a',β)
  let fPath := frozenPath z f.val
  have hHit' : torusDistance b.side (γ p 0) (localTorusPositionProject b.side (fPath q₀)) ≤
      confinementRange v := by
    have h := le_of_not_gt hHit
    change torusDistance b.side (γ (s.freezeSlotClock (phase,i) q₀) 0)
      (localTorusPositionProject b.side (fPath q₀)) ≤ _ at h
    rwa [hg] at h
  have hRegF := hRegular f.val f.property
  have hAway : ¬ ∃ d₀ : Bool, T * |(p : ℝ) - (subperiodBufferPin d₀ : ℝ)| ≤ w := by
    rintro ⟨d₀, hd₀⟩
    have hNear : T * |(s.freezeSlotClock (phase,i) q₀ : ℝ) - (subperiodBufferPin d₀ : ℝ)| ≤ w := by
      rwa [hg]
    obtain ⟨e, he, hSep⟩ := hPins phase i l hil hi hl q₀ d₀ hNear
    have hSepM : γ (subperiodBufferPin d₀) 0 = subperiodBufferPosition (pin z j) d₀ := by
      cases d₀
      · exact congrFun (congrArg Prod.fst hReg.1) 0
      · exact congrFun (congrArg Prod.snd hReg.1) 0
    have hM := (hReg.2 _ (s.mutualMeshClockInterval_mem g)).1 p (subperiodBufferPin d₀)
      (s.mutualMeshClock_elapsed_mem g q₀) (mutualMeshClock_pin_elapsed_mem s g q₀ d₀ hBuffer hd₀) hd₀
    have hF := s.normalizedFrozenOscillation hRegF.1 q₀ (subperiodBufferPin e) he
    rw [hSepM, torusDistance_comm] at hM
    have hTri₁ := torusDistance_triangle b.side (subperiodBufferPosition (pin z j) d₀)
      (γ p 0) (localTorusPositionProject b.side (fPath (subperiodBufferPin e)))
    have hTri₂ := torusDistance_triangle b.side (γ p 0) (localTorusPositionProject b.side (fPath q₀))
      (localTorusPositionProject b.side (fPath (subperiodBufferPin e)))
    linarith only [hM, hF, hSep, hHit', hTri₁, hTri₂, hGap]
  obtain ⟨n, hn⟩ := exists_halfPeriod_meshTime s u hu q₀
  let i₀ : I := ((f,g),n)
  have hStep : T * |(p : ℝ) - (m i₀ : ℝ)| ≤ d := (s.mutualMeshClock_physical_abs_sub g q₀ _).trans_le hn
  let i' : J := ⟨i₀, s.sampledVariance_of_outside_buffer hw.le hCap hFine p (m i₀) hAway hStep⟩
  have hFM := s.normalizedFrozenOscillation hRegF.2 q₀ (q i₀) hn
  have hMM := (hReg.2 _ (s.mutualMeshClockInterval_mem g)).2 p (m i₀)
    (s.mutualMeshClock_elapsed_mem g q₀) (s.mutualMeshClock_elapsed_mem g (q i₀)) hStep
  have hNear : torusDistance b.side (γ (m i₀) 0) (c i₀) ≤ δ := by
    rw [torusDistance_comm] at hMM
    have hTri₁ := torusDistance_triangle b.side (γ (m i₀) 0) (γ p 0) (c i₀)
    have hTri₂ := torusDistance_triangle b.side (γ p 0) (localTorusPositionProject b.side (fPath q₀)) (c i₀)
    change torusDistance b.side (localTorusPositionProject b.side (fPath q₀)) (c i₀) ≤ _ at hFM
    linarith only [hMM, hFM, hHit', hTri₁, hTri₂]
  have hL := openArmPinnedSamplePath_apply b.side T (a,a',β) (m i₀)
  have hA : torusDistance b.side (localTorusPositionProject b.side a) (γ (m i₀) 0) ≤ 10 * r := by
    change torusDistance b.side (localTorusPositionProject b.side a)
      (openArmPinnedSamplePath b.side T (a,a',β) (m i₀) 0) ≤ _
    rw [hL]
    exact (torusDistance_project_le_openArmLiftedNorm b.side _ _).trans (hConf (m i₀))
  have hC : openArmLiftedNorm (deletionTerminalArmEnd b.side a (c i₀) - a) ≤ 12 * r := by
    rw [openArmLiftedNorm_terminalChart_sub]
    have hTri := torusDistance_triangle b.side (localTorusPositionProject b.side a) (γ (m i₀) 0) (c i₀)
    linarith only [hTri, hA, hNear, hδRoom]
  apply hβ
  refine mem_iUnion.mpr ⟨i', ?_⟩
  change dist (leg T a a' β (m i₀)) (deletionTerminalArmEnd b.side a (c i₀)) ≤ δ
  rw [show c i₀ = localTorusPositionProject b.side (deletionTerminalArmEnd b.side a (c i₀)) from
    (deletionTerminalArmEnd_projects b.side a (c i₀)).symm] at hNear
  rw [show γ (m i₀) 0 = _ from hL] at hNear
  apply (dist_lift_le_torusDistance b.side _ _ ?_).trans hNear
  intro d₀
  have hCoord (p : Point) : |p d₀ - a d₀| ≤ openArmLiftedNorm (p - a) :=
    abs_position_apply_le_norm (WithLp.toLp 2 (p - a)) d₀
  rw [show leg T a a' β (m i₀) d₀ - deletionTerminalArmEnd b.side a (c i₀) d₀ =
    (leg T a a' β (m i₀) d₀ - a d₀) - (deletionTerminalArmEnd b.side a (c i₀) d₀ - a d₀) by ring]
  exact (abs_sub _ _).trans ((add_le_add ((hCoord _).trans (hConf (m i₀))) ((hCoord _).trans hC)).trans
    (by linarith only [hSide]))

end
end BoseEinstein.OpenArmWholePeriodStitch
