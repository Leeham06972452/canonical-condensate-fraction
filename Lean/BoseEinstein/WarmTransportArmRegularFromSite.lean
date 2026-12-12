import BoseEinstein.WarmTransportProjectedArmDiameter

/-! A passing site's elementary regularity covers both entire sampled arms. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open Filter MeasureTheory Set MarkedSegment OAI.HardSphere OAI.HardSphere.Bridge OAI.HardSphere.Wiener
open OAI.HardSphere.PathCutoff
open scoped Classical

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

local notation "d" => s.halfTime.val
local notation "t" => s.armDuration.val
local notation "N" => s.lengths.length
local notation "J" => fun (j : Fin (N + 1)) ↦ Icc ((Fin.val j : ℝ) * d) (((Fin.val j : ℝ) + 1) * d)

private theorem warmTransport_freezePieceClock_val (a : s.Arm) (j : Fin (N + 1)) (q : Time) :
    t * (s.freezePieceClock (a, j) q : ℝ) =
      if a.2 then ((j.val : ℝ) + (q : ℝ)) * d else t - ((j.val : ℝ) + (q : ℝ)) * d := by
  have h := openArmChainPieceTime_physical s.halfTime s.lengths j q
  change t * (openArmChainPieceTime s.halfTime s.lengths j q : ℝ) = _ at h
  rw [show openArmChainPieceElapsed s.halfTime s.lengths j q = ((j.val : ℝ) + (q : ℝ)) * d from
    openArmChainPieceElapsed_replicate s.halfTime (halfPieces k - 1) j q] at h
  by_cases ha : a.2 = true
  · simpa only [freezePieceClock, ha, ite_true, ContinuousMap.coe_mk] using h
  · simp only [freezePieceClock, ite_eq_right ha, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    change t * (1 - (openArmChainPieceTime s.halfTime s.lengths j q : ℝ)) = _
    linarith only [h, mul_sub (t : ℝ) 1 (openArmChainPieceTime s.halfTime s.lengths j q : ℝ)]

private def warmTransport_armLocalPiece (a : s.Arm) (j : Fin (N + 1)) : Fin (N + 1) :=
  if a.2 then j else j.rev

private def warmTransport_armLocalTime (a : s.Arm) (j : Fin (N + 1)) (q : ℝ) : ℝ :=
  if a.2 then q - (j.val : ℝ) * d else ((j.val : ℝ) + 1) * d - q

private theorem warmTransport_armLocalTime_mem (a : s.Arm) (j : Fin (N + 1)) {q : ℝ} (hq : q ∈ J j) :
    s.warmTransport_armLocalTime a j q ∈ Icc 0 d := by
  rcases hq with ⟨h₁, h₂⟩
  unfold warmTransport_armLocalTime
  split <;> constructor <;> nlinarith only [h₁, h₂]

private theorem warmTransport_armLocalTime_distance (a : s.Arm) (j : Fin (N + 1)) (q u : ℝ) :
    |s.warmTransport_armLocalTime a j q - s.warmTransport_armLocalTime a j u| = |q - u| := by
  by_cases ha : a.2 = true
  · simp only [warmTransport_armLocalTime, ha, ite_true]
    congr 1
    ring
  · simp only [warmTransport_armLocalTime, ite_eq_right ha]
    have h : ((j.val : ℝ) + 1) * d - q - (((j.val : ℝ) + 1) * d - u) = -(q - u) := by ring
    rw [h, abs_neg]

set_option maxHeartbeats 1500000 in
private theorem warmTransport_armLocalTime_clock (a : s.Arm) (j : Fin (N + 1)) {q : ℝ} (hq : q ∈ J j) :
    s.freezePieceClock (a, s.warmTransport_armLocalPiece a j)
      (openArmElapsedClock d (s.warmTransport_armLocalTime a j q)) = openArmElapsedClock t q := by
  have hd := s.halfTime.property
  have ht := s.armDuration.property
  have hT : t = ((N : ℝ) + 1) * d := by
    rw [s.armDuration_val, ← s.pieceCount, Nat.cast_add, Nat.cast_one]
  have hN : (j.val : ℝ) ≤ N := by exact_mod_cast (show j.val ≤ N from Nat.le_of_lt_succ j.isLt)
  have hLow : 0 ≤ q := (mul_nonneg (Nat.cast_nonneg j.val) hd.le).trans hq.1
  have hHigh : q ≤ t := hq.2.trans (hT ▸ mul_le_mul_of_nonneg_right (add_le_add_left hN 1) hd.le)
  have hLocal := s.warmTransport_armLocalTime_mem a j hq
  apply Subtype.ext
  apply mul_left_cancel₀ ht.ne'
  rw [s.warmTransport_freezePieceClock_val, openArmElapsedClock_val hd hLocal,
    openArmElapsedClock_val ht ⟨hLow, hHigh⟩, mul_div_cancel₀ _ ht.ne']
  by_cases ha : a.2 = true
  · simp only [warmTransport_armLocalPiece, warmTransport_armLocalTime, ha, ite_true]
    field_simp
    ring
  · simp only [warmTransport_armLocalPiece, warmTransport_armLocalTime, ite_eq_right ha]
    have hRev : (j.rev.val : ℝ) = (N : ℝ) - j.val := by
      rw [Fin.val_rev, show (N + 1) - (j.val + 1) = N - j.val by omega,
        Nat.cast_sub (Nat.le_of_lt_succ j.isLt)]
    rw [hRev, hT]
    field_simp
    ring

variable [Fintype s.Exterior]
variable (r reg clearance : ℝ) (cap visitors : ℕ)

local notation "Y" => s.LiftedFreezeSample
local notation "H" => s.physicalFreezeSampledLayout r reg clearance cap visitors
local notation "data" => fun p ↦ (Prod.fst p, s.physicalFreezeRecord p)

open private physicalLift from BoseEinstein.OpenArmWholePeriodPhysicalFreezeGeometry

set_option maxHeartbeats 2000000 in
/-- All elementary pieces of a short arm visit the passing site. Their
physical elapsed-time bounds transfer to the full arm on both orientations. -/
theorem not_warmTransportPhysicalArmIrregular_of_sitePass (p : Y) (x : Torus b.side)
    (i : s.Active × Fin 2) {R : ℝ} (hr : 0 < r) (hR : R ≤ r)
    (hNear : torusDistance b.side x (openArmPhysicalAnchor b.side (p.2 i)) ≤ 2 * r)
    (hShort : (p.2 i).2.2.2 ∈ openArmConfined t (p.2 i).2.1 (p.2 i).2.2.1 R)
    (hPass : s.WarmTransportPhysicalSitePass r reg clearance cap visitors p x) :
    ¬ (OpenArmSampledFreezeLayout.context H (data p)).armIrregular (p.2 i) := by
  let a := s.freezeArmIndex i
  let A := (p.2 i).2
  let ζ := leg t A.1 A.2.1 A.2.2
  let W (q : ℝ) : Position := WithLp.toLp 2 (ζ (openArmElapsedClock t q))
  intro hBad
  apply hBad
  intro K hK
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hK
  let j' := s.warmTransport_armLocalPiece a j
  let e : s.PhysicalFreezePiece := .inl (a, j')
  have hRead (q : Time) : s.physicalFreezePath (data p) e q = ζ (s.freezePieceClock (a, j') q) := by
    simp only [e, physicalFreezePath, physicalFreezeRecord, a, Equiv.symm_apply_apply, ContinuousMap.comp_apply,
      physicalLift, ζ, A]
  have hVisit : e ∈ s.warmTransportPhysicalSiteVisitors r p x := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, 0, ⟨le_rfl, s.halfTime.property.le⟩, ?_⟩
    rw [hRead]
    let z := s.freezePieceClock (a, j') (openArmElapsedClock d 0)
    have hPin := torusDistance_projected_leg_le_of_confined b.side hShort z
    change torusDistance b.side (openArmPhysicalAnchor b.side (p.2 i)) (localTorusPositionProject b.side (ζ z)) ≤ R at hPin
    change torusDistance b.side x (localTorusPositionProject b.side (ζ z)) < 200 * r
    linarith only [torusDistance_triangle b.side x (openArmPhysicalAnchor b.side (p.2 i))
      (localTorusPositionProject b.side (ζ z)), hPin, hR, hNear, hr]
  let W' (q : ℝ) : Position := WithLp.toLp 2 (s.physicalFreezePath (data p) e (openArmElapsedClock d q))
  have hRegular : RegularPiece reg W' (Icc 0 d) := not_not.mp (hPass.regularVisitor e hVisit)
  have hEq (q : ℝ) (hq : q ∈ J j) : W' (s.warmTransport_armLocalTime a j q) = W q := by
    dsimp only [W', W]
    rw [hRead]
    exact congrArg (fun z : Time ↦ (WithLp.toLp 2 (ζ z) : Position)) (s.warmTransport_armLocalTime_clock a j hq)
  have hPull (τ σ : ℝ) (hTest : PieceOscillation W' (Icc 0 d) τ σ) : PieceOscillation W (J j) τ σ := by
    intro q hq u hu hNearTime
    have h := hTest (s.warmTransport_armLocalTime a j q) (s.warmTransport_armLocalTime_mem a j hq)
      (s.warmTransport_armLocalTime a j u) (s.warmTransport_armLocalTime_mem a j hu)
      (by rw [s.warmTransport_armLocalTime_distance]; exact hNearTime)
    rw [hEq q hq, hEq u hu] at h
    exact h
  exact ⟨hPull _ _ hRegular.1, hPull _ _ hRegular.2⟩

variable [Fintype s.Exposed] [DiscreteMeasurableSpace s.Arm]

set_option maxHeartbeats 1600000 in
/-- At a passing site, sufficiently short projected arm diameters and a
terminal hit are enough for the actual retained-home event. No additional
regularity, noise, or pin condition must be imposed on those sampled arms. -/
theorem ae_mem_warmTransportLiftedUnfrozenTerminalHit_of_projectedDiameter_at_passing_site
    (v : Interaction) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (site : Fin 3 → Fin m) (cell : Fin 3 → Fin n)
    (reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm) {w R : ℝ}
    (hw : w ≤ 1 / 2) (hSide : R < b.side.val / 2) (hR : R < w * torusMeshWidth b.side m)
    (hRr : R ≤ torusMeshWidth b.side m) (hPair : 2 * R ≤ torusMeshWidth b.side m)
    (hClear : clearance ≤ torusMeshWidth b.side m) (x : Torus b.side) :
    let r := torusMeshWidth b.side m
    let U := torusTerminalCube b.side site w cell
    ∀ᵐ p ∂s.fullyLiftedFreezeMeasure v, ∀ i : s.Active,
      s.WarmTransportPhysicalSitePass r reg clearance cap visitors p x →
      s.physicalFreezeEnds p.1 i 0 ∈ U → torusDistance b.side x (s.physicalFreezeEnds p.1 i 0) ≤ r →
      (∀ e : Fin 2, intervalDiameter 0 1 (openArmPinnedSamplePath b.side t (p.2 (i, e)).2) ≤ R) →
      p ∈ s.warmTransportLiftedUnfrozenTerminalHit r reg clearance cap visitors fill (torusMeshCell b.side site) U i := by
  intro r U
  have hr : 0 < r := div_pos b.side.property (Nat.cast_pos.mpr hm)
  filter_upwards [s.ae_mem_warmTransportLiftedUnfrozenTerminalHit_of_confined_at_passing_site v hm hn site cell
    reg clearance cap visitors fill hw hR hRr hPair hClear x, s.ae_warmTransportOpenArmConfined_of_projectedDiameter v hSide,
    s.fullyLiftedFreezeMeasure_noise_pinned_ae v, s.fullyLiftedFreezeMeasure_fits_ae v] with p hTerminal hConf hNoise hFits
  intro i hPass hHit hLocal hShort
  have hConfined (e : Fin 2) := hConf (i, e) (hShort e)
  have hEnd (e : Fin 2) : s.physicalFreezeEnds p.1 i e = s.physicalFreezeEnds p.1 i 0 := by
    fin_cases e
    · rfl
    · exact (s.physicalFreezeEnds_shared p.1 i).symm
  have hNear (e : Fin 2) : torusDistance b.side x (openArmPhysicalAnchor b.side (p.2 (i, e))) ≤ 2 * r := by
    have hPin := s.torusDistance_physicalFreezeEnds_le_of_confined p (i, e) (hFits (i, e)) (fun l ↦ (hNoise (i, e) l).2)
      (hConfined e)
    rw [hEnd e, torusDistance_comm] at hPin
    have hRr' : R ≤ r := hRr
    linarith only [hPin, hRr', hLocal, torusDistance_triangle b.side x (s.physicalFreezeEnds p.1 i 0)
      (openArmPhysicalAnchor b.side (p.2 (i, e)))]
  exact hTerminal i hPass hHit hLocal hConfined (fun e ↦
    s.not_warmTransportPhysicalArmIrregular_of_sitePass r reg clearance cap visitors p x (i, e)
      hr hRr (hNear e) (hConfined e) hPass)

end
end BoseEinstein.OpenArmWholePeriodStitch
