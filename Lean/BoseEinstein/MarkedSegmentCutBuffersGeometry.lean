import BoseEinstein.MarkedSegmentCutBuffers
import BoseEinstein.BridgeDisintegration
import OAI.Analysis.HardSphere.Geometry.EuclideanTorus

/-!
# Geometry at the pins of marked arms

Regularity is imposed on each elementary piece. At a pin the corresponding
endpoint of any other piece on the same side supplies the separation.
The contact test away from the pins uses the finer oscillation bound.
-/

namespace BoseEinstein.MarkedSegment

open OAI.HardSphere OAI.HardSphere.Wiener

noncomputable section

variable {X : Type*} [PseudoMetricSpace X]

/-- Oscillation bound for a piece, using its elapsed time in physical units. -/
def PieceOscillation (ω : ℝ → X) (piece : Set ℝ) (duration displacement : ℝ) : Prop :=
  ∀ s ∈ piece, ∀ t ∈ piece, |s - t| ≤ duration → dist (ω s) (ω t) ≤ displacement

/-- The two oscillation tests on an elementary piece. -/
def RegularPiece (u : ℝ) (ω : ℝ → X) (piece : Set ℝ) : Prop :=
  PieceOscillation ω piece (u ^ (1 / 4 : ℝ)) (u ^ (1 / 16 : ℝ) / 10) ∧
  PieceOscillation ω piece (u ^ (7 / 4 : ℝ)) (u ^ (4 / 5 : ℝ))

/-- At the same side of a cut, separation of the two distinct pins
keeps the full buffers outside the interaction radius. The pieces may be
read in different elapsed-time coordinates. -/
theorem no_contact_in_pin_buffer {u R : ℝ} {ω η : ℝ → X} {I J : Set ℝ}
    (hω : RegularPiece u ω I) (hη : RegularPiece u η J)
    {a b s t : ℝ} (ha : a ∈ I) (hb : b ∈ J) (hs : s ∈ I) (ht : t ∈ J)
    (hsa : |s - a| ≤ u ^ (1 / 4 : ℝ)) (htb : |t - b| ≤ u ^ (1 / 4 : ℝ))
    (hsep : u ^ (1 / 16 : ℝ) ≤ dist (ω a) (η b))
    (hR : R < 4 * u ^ (1 / 16 : ℝ) / 5) :
    R < dist (ω s) (η t) := by
  have h₁ := hω.1 s hs a ha hsa
  have h₂ := hη.1 t ht b hb htb
  have h₃ := dist_triangle4 (ω a) (ω s) (η t) (η b)
  rw [dist_comm (ω a) (ω s)] at h₃
  linarith

/-- A true contact triggers the widened contact test at the nearby mesh
time, provided the comparison stays in the corresponding pieces. -/
theorem mesh_contact_of_contact {u R : ℝ} {ω η : ℝ → X} {I J : Set ℝ}
    (hω : RegularPiece u ω I) (hη : RegularPiece u η J)
    {s t s' t' : ℝ} (hs : s ∈ I) (ht : t ∈ J) (hs' : s' ∈ I) (ht' : t' ∈ J)
    (hss' : |s - s'| ≤ u ^ (7 / 4 : ℝ)) (htt' : |t - t'| ≤ u ^ (7 / 4 : ℝ))
    (hcontact : dist (ω s) (η t) ≤ R) :
    dist (ω s') (η t') ≤ R + 2 * u ^ (4 / 5 : ℝ) := by
  have h₁ := hω.2 s hs s' hs' hss'
  have h₂ := hη.2 t ht t' ht' htt'
  have h₃ := dist_triangle4 (ω s') (ω s) (η t) (η t')
  rw [dist_comm (ω s') (ω s)] at h₃
  linarith

/-- Any short-diameter segment is an admissible geometric candidate at
both anchors. Every point in the entire segment lies in the tested site
ball when the marked midpoint is within `r / 2` of the site. -/
theorem short_segment_geometry {ω : ℝ → X} {I : Set ℝ} {r a m b : ℝ} {z : X}
    (hr : 0 < r) (ha : a ∈ I) (hm : m ∈ I) (hb : b ∈ I)
    (hmark : dist (ω m) z ≤ r / 2)
    (hdiam : ∀ s ∈ I, ∀ t ∈ I, dist (ω s) (ω t) ≤ r / 8) :
    dist (ω m) (ω a) ≤ 6 * r ∧ dist (ω m) (ω b) ≤ 6 * r ∧
      ∀ s ∈ I, dist (ω s) (ω a) < 10 * r ∧
        dist (ω s) (ω b) < 10 * r ∧ dist (ω s) z < 200 * r := by
  refine ⟨?_, ?_, fun s hs ↦ ⟨?_, ?_, ?_⟩⟩
  · linarith [hdiam m hm a ha]
  · linarith [hdiam m hm b hb]
  · linarith [hdiam s hs a ha]
  · linarith [hdiam s hs b hb]
  · linarith [dist_triangle (ω s) (ω m) z, hdiam s hs m hm]

/-- A piece that can interact with a confined arm must visit the larger
ball used in the freezing test. -/
theorem frozen_visits_of_contact {r R : ℝ} {anchor x y : X}
    (hr : 0 < r) (hR : R ≤ r) (hconf : dist x anchor ≤ 10 * r)
    (hcontact : dist x y ≤ R) :
    dist y anchor < 12 * r := by
  have h := dist_triangle y x anchor
  rw [dist_comm y x] at h
  linarith

/-- The anchor cutoff controlling all possible interactions of two arms
is independent of their eventual endpoint assignment. -/
theorem anchors_close_of_contact {r R : ℝ} {a b x y : X}
    (hR : R ≤ r) (hx : dist x a ≤ 10 * r) (hy : dist y b ≤ 10 * r)
    (hcontact : dist x y ≤ R) :
    dist a b ≤ 21 * r := by
  have h := dist_triangle4 a x y b
  rw [dist_comm a x] at h
  linarith

/-- The variance parameter of a bridge marginal, with the heat convention
in which variance is twice the heat time. -/
def markedBridgeHeatTime (T v : ℝ) : ℝ := v * (1 - v / T)

/-- Away from both pins the bridge has at least half of the buffer
duration in heat time. This also applies at intermediate elementary cuts. -/
theorem markedBridgeHeatTime_ge {T v δ : ℝ} (hT : 0 < T) (hδ : 0 ≤ δ)
    (hv : δ ≤ v) (hv' : δ ≤ T - v) :
    δ / 2 ≤ markedBridgeHeatTime T v := by
  have he : markedBridgeHeatTime T v = v * (T - v) / T := by
    unfold markedBridgeHeatTime
    rw [mul_div_assoc, sub_div, div_self hT.ne']
  rw [he, le_div_iff₀ hT]
  rcases le_total v (T - v) with h | h
  · have h₁ : T / 2 ≤ T - v := by linarith
    have h₂ := mul_le_mul hv h₁ (by positivity : 0 ≤ T / 2) (hδ.trans hv)
    nlinarith only [h₂]
  · have h₁ : T / 2 ≤ v := by linarith
    have h₂ := mul_le_mul h₁ hv' hδ (hδ.trans hv)
    nlinarith only [h₂]

/-- Distinct equal-phase times in a half-integer number of periods have
separation at least one period and at least half a period left over.
The same buffer bound can therefore be applied to bridge differences. -/
theorem wholeArm_self_heatTime_ge {β s t : ℝ} {k : ℕ} (hβ : 0 < β)
    (hst : s < t) (hs : 0 ≤ s) (ht : t ≤ (halfPieces k : ℝ) * β / 2)
    (hp : EqualPhase β t s) :
    β / 4 ≤ markedBridgeHeatTime ((halfPieces k : ℝ) * β / 2) (t - s) := by
  obtain ⟨j, hj⟩ := hp
  have hjpos : 0 < (j : ℝ) := by
    by_contra! h
    have hn := mul_nonpos_of_nonpos_of_nonneg h hβ.le
    linarith
  have hjnat : 1 ≤ j := by
    have : (0 : ℤ) < j := by exact_mod_cast hjpos
    omega
  have hjle : j ≤ (k : ℤ) := by
    by_contra! h
    have h' : (k : ℤ) + 1 ≤ j := by omega
    have h'' : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast h'
    have hmul := mul_le_mul_of_nonneg_right h'' hβ.le
    norm_num [halfPieces] at ht
    nlinarith only [hmul, hj, ht, hs, hβ]
  have hk : 0 < (halfPieces k : ℝ) := by
    have hk' : 0 < halfPieces k := by unfold halfPieces; omega
    exact_mod_cast hk'
  have hv : β / 2 ≤ t - s := by
    have h₁ : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hjnat
    have h₂ := mul_le_mul_of_nonneg_right h₁ hβ.le
    linarith
  have hv' : β / 2 ≤ (halfPieces k : ℝ) * β / 2 - (t - s) := by
    have h₁ : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjle
    have h₂ := mul_le_mul_of_nonneg_right h₁ hβ.le
    norm_num [halfPieces]
    nlinarith only [h₂, hj]
  calc
    β / 4 = (β / 2) / 2 := by ring
    _ ≤ _ := markedBridgeHeatTime_ge (by positivity) (by positivity) hv hv'

/-- The unfolded displacement of a physical bridge from its own start. -/
def markedBridgeDisplacement (b : Box) (T : ℝ) (p : BridgeSample b)
    (i : Fin b.particles) (v : Time) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun j ↦ (v : ℝ) * p.1.1 (i, j) + Real.sqrt (2 * T) * p.1.2 (i, j) v

/-- Projection to the torus only reduces the length of an unfolded bridge
increment. Thus either lifted regularity test transfers to torus positions. -/
theorem markedBridge_distance_le_lift (b : Box) (T : ℝ) (p : BridgeSample b)
    (i : Fin b.particles) (s t : Time) :
    torusDistance b.side (bridgeTrajectory b T p s i) (bridgeTrajectory b T p t i) ≤
      dist (markedBridgeDisplacement b T p i s) (markedBridgeDisplacement b T p i t) := by
  have hcoord (j : Fin 3) :
      dist (bridgeTrajectory b T p s i j) (bridgeTrajectory b T p t i j) ≤
        dist (markedBridgeDisplacement b T p i s j) (markedBridgeDisplacement b T p i t j) := by
    change dist (p.2 i j +
        ((markedBridgeDisplacement b T p i s j : ℝ) : AddCircle b.side.val))
        (p.2 i j + ((markedBridgeDisplacement b T p i t j : ℝ) : AddCircle b.side.val)) ≤ _
    rw [dist_add_left, dist_eq_norm, ← AddCircle.coe_sub, Real.dist_eq, ← Real.norm_eq_abs]
    exact QuotientAddGroup.norm_mk_le_norm
  unfold torusDistance
  rw [PiLp.dist_eq_of_L2]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro j _
  exact (sq_le_sq₀ dist_nonneg dist_nonneg).mpr (hcoord j)

/-- Regularity of the actual lifted bridge implies the two contact-test
moduli for its projected trajectory, including after reparametrization. -/
theorem markedBridge_regularPiece_project (b : Box) (T : ℝ) (p : BridgeSample b)
    (i : Fin b.particles) (q : ℝ → Time) {u : ℝ} {I : Set ℝ}
    (h : RegularPiece u (fun v ↦ markedBridgeDisplacement b T p i (q v)) I) :
    RegularPiece u (fun v ↦ euclideanTorusPoint b.side (bridgeTrajectory b T p (q v) i)) I := by
  have htransfer {δ d : ℝ}
      (hOsc : PieceOscillation (fun v ↦ markedBridgeDisplacement b T p i (q v)) I δ d) :
      PieceOscillation (fun v ↦ euclideanTorusPoint b.side (bridgeTrajectory b T p (q v) i))
        I δ d := by
    intro s hs t ht hst
    rw [euclideanTorusPoint_dist]
    exact (markedBridge_distance_le_lift b T p i (q s) (q t)).trans (hOsc s hs t ht hst)
  exact ⟨htransfer h.1, htransfer h.2⟩

/-- On the direct lift, an endpoint within `6r` leaves a margin of `4r`
for the scaled centered bridge. -/
theorem markedBridge_lift_confined (b : Box) (T : ℝ) (p : BridgeSample b)
    (i : Fin b.particles) (v : Time) {r : ℝ}
    (hEnd : ‖(WithLp.toLp 2 fun j : Fin 3 ↦ p.1.1 (i, j) :
      EuclideanSpace ℝ (Fin 3))‖ ≤ 6 * r)
    (hNoise : ‖(WithLp.toLp 2 fun j : Fin 3 ↦ Real.sqrt (2 * T) * p.1.2 (i, j) v :
      EuclideanSpace ℝ (Fin 3))‖ < 4 * r) :
    ‖markedBridgeDisplacement b T p i v‖ < 10 * r := by
  have hv : (0 : ℝ) ≤ v := v.property.1
  have hv' : (v : ℝ) ≤ 1 := v.property.2
  let d : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun j ↦ p.1.1 (i, j)
  let w : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun j ↦ Real.sqrt (2 * T) * p.1.2 (i, j) v
  change ‖d‖ ≤ 6 * r at hEnd
  change ‖w‖ < 4 * r at hNoise
  have h : markedBridgeDisplacement b T p i v = (v : ℝ) • d + w := by ext j; rfl
  rw [h]
  apply lt_of_le_of_lt (norm_add_le _ _)
  rw [norm_smul, Real.norm_of_nonneg hv]
  have hm : (v : ℝ) * ‖d‖ ≤ ‖d‖ := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hv' (norm_nonneg d)
  linarith

/-- The direct-lift confinement event implies the required torus
confinement at the same anchor. -/
theorem markedBridge_torus_confined (b : Box) (T : ℝ) (p : BridgeSample b)
    (i : Fin b.particles) (v : Time) {r : ℝ}
    (hStart : ∀ j : Fin 3, p.1.2 (i, j) 0 = 0)
    (hEnd : ‖(WithLp.toLp 2 fun j : Fin 3 ↦ p.1.1 (i, j) :
      EuclideanSpace ℝ (Fin 3))‖ ≤ 6 * r)
    (hNoise : ‖(WithLp.toLp 2 fun j : Fin 3 ↦ Real.sqrt (2 * T) * p.1.2 (i, j) v :
      EuclideanSpace ℝ (Fin 3))‖ < 4 * r) :
    torusDistance b.side (bridgeTrajectory b T p v i) (p.2 i) < 10 * r := by
  have hs : markedBridgeDisplacement b T p i 0 = 0 := by
    ext j
    change (0 : ℝ) * p.1.1 (i, j) + Real.sqrt (2 * T) * p.1.2 (i, j) 0 = 0
    simp [hStart j]
  have ha : bridgeTrajectory b T p 0 i = p.2 i := by
    ext j
    change p.2 i j + ((markedBridgeDisplacement b T p i 0 j : ℝ) :
      AddCircle b.side.val) = p.2 i j
    rw [hs]
    simp
  have h := markedBridge_distance_le_lift b T p i v 0
  rw [ha, hs, dist_zero_right] at h
  exact h.trans_lt (markedBridge_lift_confined b T p i v hEnd hNoise)

end

end BoseEinstein.MarkedSegment
