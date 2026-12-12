import BoseEinstein.DeletionTransportArmKernel
import BoseEinstein.DeletionTransportArmQuality
import BoseEinstein.DeletionTransportArmTiming
import BoseEinstein.MarkedSegmentCutBuffersGeometry
import OAI.Analysis.HardSphere.Bridges.GaussianMixture

/-!
# Frozen-bath bounds from physical overlap geometry

Each frozen piece has a physical elapsed-time clock and a lift in the arm's
chart. The interior overlap intervals have a shared parameter. The two
endpoint alternatives are tested against separated frozen pins.
-/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere (bridge_endpoints)
open OAI.HardSphere.Bridge OAI.HardSphere.GaussianPacking
open OAI.HardSphere.Wiener (Time bridgeLaw)
open scoped ENNReal

noncomputable section

/-- Data for physical equal-phase overlaps after selecting the frozen pieces
and parametrizing each interior overlap interval. -/
structure DeletionArmBathGeometry (F I : Type*) where
  overlap : F → Time → Time → Prop
  pin : F → Bool → Time
  duration : F → ℝ
  frozen : F → ℝ → Point
  piece : I → F
  armClock : I → Time → Time
  frozenClock : I → Time → Time

namespace DeletionArmBathGeometry

variable {F I : Type*}

/-- The elapsed physical time of a frozen piece at normalized time `v`. -/
def elapsed (G : DeletionArmBathGeometry F I) (i : F) (v : Time) : ℝ :=
  G.duration i * (v : ℝ)

/-- The frozen lift at a normalized clock value. -/
def lift (G : DeletionArmBathGeometry F I) (i : F) (v : Time) : Point :=
  G.frozen i (G.elapsed i v)

/-- The common mesh resolves steps of at most `u^(7/4)` in either
physical clock when both durations are bounded by `T`. -/
def mesh (G : DeletionArmBathGeometry F I) (T u : ℝ) :
    OpenArmBathMesh F (I × Fin (deletionArmBinCount T u (7 / 4))) :=
  openArmOverlapMesh G.overlap G.pin G.piece G.armClock G.frozenClock _

/-- Every physical comparison is either in a separated pin buffer or is
represented by one of the synchronized interior clock pairs. -/
def Covers (G : DeletionArmBathGeometry F I) (t u gap : ℝ) (a x : Point) : Prop :=
  ∀ i s v, G.overlap i s v →
    ((s : ℝ) ≤ u ^ (1 / 4 : ℝ) / t ∧
      |G.elapsed i v - G.elapsed i (G.pin i false)| ≤ u ^ (1 / 4 : ℝ) ∧
      gap ≤ dist a (G.lift i (G.pin i false))) ∨
    (1 - u ^ (1 / 4 : ℝ) / t ≤ (s : ℝ) ∧
      |G.elapsed i v - G.elapsed i (G.pin i true)| ≤ u ^ (1 / 4 : ℝ) ∧
      gap ≤ dist x (G.lift i (G.pin i true))) ∨
    ∃ k q, G.piece k = i ∧ G.armClock k q = s ∧ G.frozenClock k q = v

/-- The dilute probability bound for the frozen bath with interval cap
`C`, duration cap `T`, and interaction range at most `u^(4/5)`. -/
def bathLoss (T C u : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((C * (T + 1) * (6 * (Real.sqrt (2 * Real.pi))⁻¹) ^ 3) *
    u ^ (11 / 40 : ℝ))

private theorem abs_coord_le_openArmLiftedNorm (z : Point) (j : Fin 3) :
    |z j| ≤ openArmLiftedNorm z := by
  rw [← Real.norm_eq_abs]
  exact PiLp.norm_apply_le (WithLp.toLp 2 z : EuclideanSpace ℝ (Fin 3)) j

/-- A frozen piece with the physical Euclidean oscillation bounds has the
coordinate oscillation bounds used by the Gaussian contact test. -/
theorem regularPiece_of_euclidean {u : ℝ} {f : ℝ → Point} {piece : Set ℝ}
    (h : MarkedSegment.RegularPiece u
      (fun s ↦ (WithLp.toLp 2 (f s) : EuclideanSpace ℝ (Fin 3))) piece) :
    MarkedSegment.RegularPiece u f piece := by
  have transfer {δ d : ℝ} (hOsc : MarkedSegment.PieceOscillation
      (fun s ↦ (WithLp.toLp 2 (f s) : EuclideanSpace ℝ (Fin 3))) piece δ d) :
      MarkedSegment.PieceOscillation f piece δ d := by
    intro s hs v hv hTime
    have hDist := hOsc s hs v hv hTime
    rw [dist_eq_norm] at hDist ⊢
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _ |>.trans hDist)).mpr
    intro j
    exact (PiLp.norm_apply_le _ j).trans hDist
  exact ⟨transfer h.1, transfer h.2⟩

/-- A separation of the physical torus pins gives at least half that
separation in the coordinate metric used for the samples. -/
theorem pinGap_le_dist_of_torus (L : SideLength) (p q : Point) {gap : ℝ}
    (h : gap ≤ torusDistance L (fun j ↦ (p j : AddCircle L.val))
      (fun j ↦ (q j : AddCircle L.val))) : gap / 2 ≤ dist p q := by
  have hCoord (j : Fin 3) :
      dist (p j : AddCircle L.val) (q j : AddCircle L.val) ≤ dist p q := by
    rw [dist_eq_norm, ← AddCircle.coe_sub, dist_eq_norm]
    exact QuotientAddGroup.norm_mk_le_norm.trans (norm_le_pi_norm (p - q) j)
  have hTorus : torusDistance L (fun j ↦ (p j : AddCircle L.val))
      (fun j ↦ (q j : AddCircle L.val)) ≤ 2 * dist p q := by
    rw [torusDistance, Real.sqrt_le_left (by positivity)]
    calc
      _ ≤ ∑ _j : Fin 3, dist p q ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ dist_nonneg (hCoord j) 2
      _ ≤ _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
        nlinarith [sq_nonneg (dist p q)]
  linarith only [h, hTorus]

private theorem elapsed_mem (G : DeletionArmBathGeometry F I) (i : F)
    (h : 0 ≤ G.duration i) (v : Time) :
    G.elapsed i v ∈ Icc 0 (G.duration i) :=
  ⟨mul_nonneg h v.property.1, mul_le_of_le_one_right h v.property.2⟩

private theorem elapsed_sub_abs (G : DeletionArmBathGeometry F I) (i : F)
    (h : 0 ≤ G.duration i) (s v : Time) :
    |G.elapsed i s - G.elapsed i v| = G.duration i * |(s : ℝ) - (v : ℝ)| := by
  rw [elapsed, elapsed, ← mul_sub, abs_mul, abs_of_nonneg h]

/-- A retained arm and the common frozen lifts stay inside the same
half-period comparison chart. -/
theorem room (G : DeletionArmBathGeometry F I) (L : SideLength)
    {t period r u R frozenBound : ℝ} (a x : Point)
    (hLift : ∀ i s v, G.overlap i s v → openArmLiftedNorm (G.lift i v - a) ≤ frozenBound)
    (hSide : 10 * r + frozenBound ≤ L.val / 2)
    {ω : Noise} (hω : ω ∈ deletionArmGood t period a x r u R) :
    ∀ i s v, G.overlap i s v → ∀ j, |leg t a x ω s j - G.lift i v j| ≤ L.val / 2 := by
  intro i s v hOverlap j
  have hArm : openArmLiftedNorm (leg t a x ω s - a) ≤ 10 * r := hω.1.1.1 s
  have hA := (abs_coord_le_openArmLiftedNorm (leg t a x ω s - a) j).trans hArm
  have hF := (abs_coord_le_openArmLiftedNorm (G.lift i v - a) j).trans (hLift i s v hOverlap)
  change |leg t a x ω s j - a j| ≤ 10 * r at hA
  change |G.lift i v j - a j| ≤ frozenBound at hF
  rw [show leg t a x ω s j - G.lift i v j =
    (leg t a x ω s j - a j) + -(G.lift i v j - a j) by ring]
  exact (abs_add_le _ _).trans ((add_le_add hA (by rwa [abs_neg])).trans hSide)

/-- The samples retain the actual bridge variance floor from the normalized
interior buffer. -/
theorem variance (G : DeletionArmBathGeometry F I) {t T u : ℝ} (ht : 0 < t)
    (hInterior : ∀ i q, u ^ (1 / 4 : ℝ) / t ≤ (G.armClock i q : ℝ) ∧
      u ^ (1 / 4 : ℝ) / t ≤ 1 - (G.armClock i q : ℝ)) :
    ∀ j, u ^ (1 / 4 : ℝ) ≤ (legVariance t ((G.mesh T u).armTime j) : ℝ) := by
  intro j
  change u ^ (1 / 4 : ℝ) ≤ (legVariance t (G.armClock j.1 (OAI.HardSphere.PathCutoff.meshTime j.2 0)) : ℝ)
  have h := hInterior j.1 (OAI.HardSphere.PathCutoff.meshTime j.2 0)
  exact deletionArmBuffer_le_legVariance ht.le _ (by simpa only [mul_comm t] using (div_le_iff₀ ht).mp h.1)
    (by simpa only [mul_comm t] using (div_le_iff₀ ht).mp h.2)

private theorem binCount_bounds {T u : ℝ} (hT : 0 < T) (hu : 0 < u) (hu₁ : u ≤ 1) :
    0 < deletionArmBinCount T u (7 / 4) ∧
      T / (deletionArmBinCount T u (7 / 4) : ℝ) ≤ u ^ (7 / 4 : ℝ) ∧
      (deletionArmBinCount T u (7 / 4) : ℝ) ≤ (T + 1) * u ^ (-(7 / 4) : ℝ) := by
  let n := deletionArmBinCount T u (7 / 4)
  let δ := u ^ (7 / 4 : ℝ)
  have hδ : 0 < δ := Real.rpow_pos_of_pos hu _
  have hδ₁ : δ ≤ 1 := Real.rpow_le_one hu.le hu₁ (by norm_num)
  have hn : 0 < n := Nat.ceil_pos.mpr (div_pos hT hδ)
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlo : T / δ ≤ (n : ℝ) := Nat.le_ceil _
  have hhi : (n : ℝ) ≤ T / δ + 1 := (Nat.ceil_lt_add_one (div_nonneg hT.le hδ.le)).le
  refine ⟨hn, (div_le_iff₀ hn').mpr (by simpa only [mul_comm] using (div_le_iff₀ hδ).mp hlo), ?_⟩
  rw [Real.rpow_neg hu.le, ← div_eq_mul_inv]
  apply (le_div_iff₀ hδ).mpr
  have h := mul_le_mul_of_nonneg_right hhi hδ.le
  rw [add_mul, div_mul_cancel₀ _ hδ.ne', one_mul] at h
  exact h.trans (add_le_add_right hδ₁ _)

/-- The number of samples uses the interval cap and the common physical
duration cap. -/
theorem card_mesh_le [Fintype I] {T C u : ℝ} (hT : 0 < T) (hu : 0 < u) (hu₁ : u ≤ 1)
    (hCard : (Fintype.card I : ℝ) ≤ C) :
    (Fintype.card (I × Fin (deletionArmBinCount T u (7 / 4))) : ℝ) ≤
      (C * (T + 1)) * u ^ (-(7 / 4) : ℝ) := by
  rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, mul_assoc]
  exact mul_le_mul hCard (binCount_bounds hT hu hu₁).2.2 (by positivity)
    ((Nat.cast_nonneg (Fintype.card I)).trans hCard)

private def withPins (t period : ℝ) (a x : Point) (r u R : ℝ) : Set Noise :=
  deletionArmGood t period a x r u R ∩ {ω | leg t a x ω 0 = a ∧ leg t a x ω 1 = x}

private theorem measurableSet_withPins (t period : ℝ) (a x : Point) (r u R : ℝ) :
    MeasurableSet (withPins t period a x r u R) :=
  (measurableSet_deletionArmGood t period a x r u R).inter
    ((isClosed_eq ((continuous_eval_const 0).comp (leg_continuous t a x)) continuous_const).inter
      (isClosed_eq ((continuous_eval_const 1).comp (leg_continuous t a x)) continuous_const)).measurableSet

private theorem withPins_ae (t period : ℝ) (a x : Point) (r u R : ℝ) :
    ∀ᵐ ω ∂law, (ω ∈ withPins t period a x r u R) ↔ (ω ∈ deletionArmGood t period a x r u R) := by
  have h : ∀ᵐ ω ∂law, ∀ j : Fin 3, (ω j) 0 = 0 ∧ (ω j) 1 = 0 :=
    ae_all_iff.mpr fun j ↦
      (measurePreserving_eval (fun _ : Fin 3 ↦ bridgeLaw) j).quasiMeasurePreserving.ae bridge_endpoints
  filter_upwards [h] with ω hω
  have hp : pinned ω = ω := funext fun j ↦ center_eq (hω j).1 (hω j).2
  have h0 := pinned_leg_zero t a x ω
  have h1 := pinned_leg_one t a x ω
  rw [hp] at h0 h1
  simp [withPins, h0, h1]

private theorem withPins_contacts_subset_samples
    (G : DeletionArmBathGeometry F I)
    {t T period r u R gap : ℝ} (a x : Point)
    (ht : 0 < t) (htT : t ≤ T) (hu : 0 < u) (hu₁ : u ≤ 1)
    (hr : 0 ≤ r) (hChord : openArmLiftedNorm (x - a) ≤ 6 * r)
    (hCoarse : u ^ (1 / 4 : ℝ) ≤ t)
    (hCoarseDrift : 6 * r * u ^ (1 / 4 : ℝ) ≤ t * (u ^ (1 / 16 : ℝ) / 20))
    (hFineDrift : 6 * r * u ^ (7 / 4 : ℝ) ≤ t * (u ^ (4 / 5 : ℝ) / 2))
    (hDuration : ∀ i, 0 ≤ G.duration i ∧ G.duration i ≤ T)
    (hFrozen : ∀ i, MarkedSegment.RegularPiece u (G.frozen i) (Icc 0 (G.duration i)))
    (hCover : G.Covers t u gap a x)
    (hSep : R + 2 * (u ^ (1 / 16 : ℝ) / 10) < gap)
    (hArmClock : ∀ i (s q : Time), |(G.armClock i s : ℝ) - (G.armClock i q : ℝ)| ≤
      |(s : ℝ) - (q : ℝ)|)
    (hFrozenClock : ∀ i (s q : Time), |(G.frozenClock i s : ℝ) - (G.frozenClock i q : ℝ)| ≤
      |(s : ℝ) - (q : ℝ)|) :
    let m := G.mesh T u
    let arm := fun (ω : Noise) s ↦ leg t a x ω s
    withPins t period a x r u R ∩ m.contacts arm G.lift R ⊆
      ⋃ j, m.sample arm G.lift (R + 2 * u ^ (4 / 5 : ℝ)) j := by
  intro m arm
  have hCh : ∀ j, |x j - a j| ≤ 6 * r := fun j ↦
    (abs_coord_le_openArmLiftedNorm (x - a) j).trans hChord
  have hFine : u ^ (7 / 4 : ℝ) ≤ t :=
    (Real.rpow_le_rpow_of_exponent_ge hu hu₁ (by norm_num : (1 / 4 : ℝ) ≤ 7 / 4)).trans hCoarse
  obtain ⟨hn, hStep, _⟩ := binCount_bounds (ht.trans_le htT) hu hu₁
  rintro ω ⟨hω, i, s, v, hOverlap, hContact⟩
  have hCoarseMod {q s : Time} (hs : t * |(q : ℝ) - (s : ℝ)| ≤ u ^ (1 / 4 : ℝ)) :
      dist (leg t a x ω q) (leg t a x ω s) ≤ u ^ (1 / 16 : ℝ) / 10 :=
    deletionArmBasicGood_coarse ht hu hCoarse a x hω.1.1
      (by positivity : 0 ≤ 6 * r) hCh hCoarseDrift hs
  have hFineMod {q s : Time} (hs : t * |(q : ℝ) - (s : ℝ)| ≤ u ^ (7 / 4 : ℝ)) :
      dist (leg t a x ω q) (leg t a x ω s) ≤ u ^ (4 / 5 : ℝ) :=
    deletionArmBasicGood_fine ht hu hFine a x hω.1.1
      (by positivity : 0 ≤ 6 * r) hCh hFineDrift hs
  have excludePin (p : Point) (b : Bool)
      (hBuffer : |G.elapsed i v - G.elapsed i (G.pin i b)| ≤ u ^ (1 / 4 : ℝ))
      (hGap : gap ≤ dist p (G.lift i (G.pin i b)))
      (hArm : dist p (arm ω s) ≤ u ^ (1 / 16 : ℝ) / 10) : False := by
    have hF := (hFrozen i).1 _ (G.elapsed_mem i (hDuration i).1 v) _
      (G.elapsed_mem i (hDuration i).1 (G.pin i b)) hBuffer
    change dist (G.lift i v) (G.lift i (G.pin i b)) ≤ _ at hF
    have hTri := dist_triangle4 p (arm ω s) (G.lift i v) (G.lift i (G.pin i b))
    linarith only [hGap, hSep, hArm, hF, hTri, hContact]
  rcases hCover i s v hOverlap with h | h | ⟨k, q, hPiece, hS, hV⟩
  · have hClock : t * |((0 : Time) : ℝ) - (s : ℝ)| ≤ u ^ (1 / 4 : ℝ) := by
      change t * |0 - (s : ℝ)| ≤ _
      rw [zero_sub, abs_neg, abs_of_nonneg s.property.1, mul_comm]
      exact (le_div_iff₀ ht).mp h.1
    have hPin := hCoarseMod hClock
    rw [hω.2.1] at hPin
    exact (excludePin a false h.2.1 h.2.2 hPin).elim
  · have hClock : t * |((1 : Time) : ℝ) - (s : ℝ)| ≤ u ^ (1 / 4 : ℝ) := by
      change t * |1 - (s : ℝ)| ≤ _
      rw [abs_of_nonneg (sub_nonneg.mpr s.property.2)]
      have hClock := (le_div_iff₀ ht).mp (show 1 - (s : ℝ) ≤ u ^ (1 / 4 : ℝ) / t by linarith [h.1])
      simpa only [mul_comm t] using hClock
    have hPin := hCoarseMod hClock
    rw [hω.2.2] at hPin
    exact (excludePin x true h.2.1 h.2.2 hPin).elim
  · obtain ⟨j, hJ, hArm, hF⟩ := openArmOverlapMesh_covers G.overlap G.pin G.piece
      G.armClock G.frozenClock hn (armScale := 1) (frozenScale := 1) zero_le_one zero_le_one
      (by simpa only [one_mul] using hArmClock)
      (by simpa only [one_mul] using hFrozenClock) k q
    change m.piece j = G.piece k at hJ
    change |(G.armClock k q : ℝ) - (m.armTime j : ℝ)| ≤ _ at hArm
    change |(G.frozenClock k q : ℝ) - (m.frozenTime j : ℝ)| ≤ _ at hF
    rw [hS] at hArm
    rw [hV] at hF
    have hTime {d c : ℝ} (hd : 0 ≤ d) (hdT : d ≤ T) (hc : 0 ≤ c)
        (hC : c ≤ 1 / (deletionArmBinCount T u (7 / 4) : ℝ)) :
        d * c ≤ u ^ (7 / 4 : ℝ) :=
      (mul_le_mul hdT hC hc (ht.trans_le htT).le).trans
        (by simpa only [mul_one_div] using hStep)
    have hArmTime := hTime ht.le htT (abs_nonneg _) hArm
    rw [abs_sub_comm] at hArmTime
    have hArmDist := hFineMod hArmTime
    have hFTime := hTime (hDuration i).1 (hDuration i).2 (abs_nonneg _) hF
    rw [← G.elapsed_sub_abs i (hDuration i).1] at hFTime
    have hFDist := (hFrozen i).2 _ (G.elapsed_mem i (hDuration i).1 v) _
      (G.elapsed_mem i (hDuration i).1 (m.frozenTime j)) hFTime
    change dist (G.lift i v) (G.lift i (m.frozenTime j)) ≤ _ at hFDist
    refine mem_iUnion.mpr ⟨j, ?_⟩
    change dist (arm ω (m.armTime j)) (G.lift (m.piece j) (m.frozenTime j)) ≤ _
    rw [hJ, hPiece]
    have hTri := dist_triangle4 (arm ω (m.armTime j)) (arm ω s) (G.lift i v)
      (G.lift i (m.frozenTime j))
    linarith only [hTri, hContact, hArmDist, hFDist]

private theorem retainedLiftedKernel_withPins [Fintype F] {J : Type*} [Fintype J]
    (m : OpenArmBathMesh F J) (L : SideLength) (interaction : Interaction)
    (phaseLaw : F → Measure (Time × Time)) (t period : ℝ) (a x : Point)
    (frozen : F → Time → Point) (r u R : ℝ) :
    m.retainedLiftedKernel L interaction phaseLaw t a x frozen (withPins t period a x r u R) =
      m.retainedLiftedKernel L interaction phaseLaw t a x frozen (deletionArmGood t period a x r u R) := by
  unfold OpenArmBathMesh.retainedLiftedKernel
  congr 1
  apply lintegral_congr_ae
  filter_upwards [withPins_ae t period a x r u R] with ω hω
  cases interaction
  · simp only [OpenArmBathMesh.torusWeight, openArmBathSoftWeight, Set.indicator]
    split_ifs <;> tauto
  · simp only [OpenArmBathMesh.torusWeight, Set.indicator]
    split_ifs <;> simp only [mem_sdiff] at * <;> tauto

/-- The physical overlap geometry supplies the sample radius, variance,
sample count and pointwise comparison needed for the retained kernel. -/
theorem retainedLiftedKernel_bounds [Fintype F] [Fintype I]
    (G : DeletionArmBathGeometry F I) (L : SideLength) (interaction : Interaction)
    (phaseLaw : F → Measure (Time × Time))
    (hPhase : ∀ i, ∀ᵐ p ∂phaseLaw i, G.overlap i p.1 p.2)
    {t T period r u C gap frozenBound : ℝ} (a x : Point)
    (ht : 0 < t) (htT : t ≤ T) (hu : 0 < u) (hu₁ : u ≤ 1)
    (hr : 0 ≤ r) (hChord : openArmLiftedNorm (x - a) ≤ 6 * r)
    (hCoarse : u ^ (1 / 4 : ℝ) ≤ t)
    (hCoarseDrift : 6 * r * u ^ (1 / 4 : ℝ) ≤ t * (u ^ (1 / 16 : ℝ) / 20))
    (hFineDrift : 6 * r * u ^ (7 / 4 : ℝ) ≤ t * (u ^ (4 / 5 : ℝ) / 2))
    (hDuration : ∀ i, 0 ≤ G.duration i ∧ G.duration i ≤ T)
    (hFrozen : ∀ i, MarkedSegment.RegularPiece u (G.frozen i) (Icc 0 (G.duration i)))
    (hCover : G.Covers t u gap a x)
    (hSep : confinementRange interaction + 2 * (u ^ (1 / 16 : ℝ) / 10) < gap)
    (hRadius : confinementRange interaction ≤ u ^ (4 / 5 : ℝ))
    (hArmClock : ∀ i (s q : Time), |(G.armClock i s : ℝ) - (G.armClock i q : ℝ)| ≤
      |(s : ℝ) - (q : ℝ)|)
    (hFrozenClock : ∀ i (s q : Time), |(G.frozenClock i s : ℝ) - (G.frozenClock i q : ℝ)| ≤
      |(s : ℝ) - (q : ℝ)|)
    (hInterior : ∀ i q, u ^ (1 / 4 : ℝ) / t ≤ (G.armClock i q : ℝ) ∧
      u ^ (1 / 4 : ℝ) / t ≤ 1 - (G.armClock i q : ℝ))
    (hLift : ∀ i s v, G.overlap i s v → openArmLiftedNorm (G.lift i v - a) ≤ frozenBound)
    (hSide : 10 * r + frozenBound ≤ L.val / 2)
    (hCard : (Fintype.card I : ℝ) ≤ C)
    (qualityLoss η : ℝ≥0∞)
    (hQuality : law (deletionArmGood t period a x r u (confinementRange interaction))ᶜ ≤ qualityLoss)
    (hFrac : η ≤ 1 - (qualityLoss + bathLoss T C u)) :
    let k := (G.mesh T u).retainedLiftedKernel L interaction phaseLaw t a x G.lift
      (deletionArmGood t period a x r u (confinementRange interaction))
    η * deletionArmDirectGaussian t (fun j ↦ x j - a j) ≤ k ∧
      k ≤ freeTorusHeatKernel L t (fun j ↦ (a j : AddCircle L.val)) (fun j ↦ (x j : AddCircle L.val)) := by
  let m := G.mesh T u
  let R := confinementRange interaction
  let good := withPins t period a x r u R
  have hQuality' : law goodᶜ ≤ qualityLoss := by
    have hEq : law goodᶜ = law (deletionArmGood t period a x r u R)ᶜ := by
      apply measure_congr
      filter_upwards [withPins_ae t period a x r u R] with ω hω
      simpa only [mem_compl_iff] using propext (not_congr hω)
    exact hEq.trans_le hQuality
  have hR : R + 2 * u ^ (4 / 5 : ℝ) ≤ 3 * u ^ (4 / 5 : ℝ) := by linarith only [hRadius]
  have hR₀ : 0 ≤ R + 2 * u ^ (4 / 5 : ℝ) :=
    add_nonneg (confinementRange_pos interaction).le (by positivity)
  have hB : 0 ≤ C * (T + 1) := mul_nonneg ((Nat.cast_nonneg (Fintype.card I)).trans hCard)
    (by linarith only [ht, htT])
  have hFrac' : η ≤ 1 - (qualityLoss + ENNReal.ofReal
      ((C * (T + 1) * (2 * 3 * (Real.sqrt (2 * Real.pi))⁻¹) ^ 3) * u ^ (11 / 40 : ℝ))) := by
    simpa only [bathLoss, show (2 : ℝ) * 3 = 6 by norm_num] using hFrac
  have h := m.retainedLiftedKernel_bounds L interaction phaseLaw hPhase t a x G.lift good
    (measurableSet_withPins t period a x r u R)
    (fun ω hω ↦ G.room L a x hLift hSide hω.1) hu hB hR₀ hR
    (card_mesh_le (ht.trans_le htT) hu hu₁ hCard) (G.variance ht hInterior)
    (G.withPins_contacts_subset_samples a x ht htT hu hu₁ hr hChord hCoarse hCoarseDrift
      hFineDrift hDuration hFrozen hCover hSep hArmClock hFrozenClock)
    qualityLoss hQuality' η hFrac'
  dsimp only at h
  rw [retainedLiftedKernel_withPins m L interaction phaseLaw t period a x G.lift r u R] at h
  exact h

end DeletionArmBathGeometry

end
end BoseEinstein
