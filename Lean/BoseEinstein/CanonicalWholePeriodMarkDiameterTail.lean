import BoseEinstein.CanonicalWholePeriodDisjointCoefficient
import BoseEinstein.MarkedSegmentWienerLocal
import BoseEinstein.OpenArmWholePeriodPhysicalPieces

/-! # Localized free-bridge estimate for whole-period marked segments -/

namespace BoseEinstein

open Classical MeasureTheory Set Filter
open OAI.HardSphere OAI.HardSphere.Wiener
open MarkedSegment
open scoped ENNReal
open private wholePeriodPieceFromHalves from BoseEinstein.CanonicalWholePeriodEligibleDiameter

noncomputable section

namespace MarkedSegment

/-- Read a chronological half-period at its normalized time on the full
anchor-to-anchor segment. -/
def wholePeriodSegmentPieceTime (k : ℕ) (n : Fin (2 * halfPieces k)) (s : Time) : Time :=
  ⟨((n.val : ℝ) + (s : ℝ)) / (2 * (halfPieces k : ℝ)), by
    have hP : 0 < (halfPieces k : ℝ) := by unfold halfPieces; positivity
    have hn : (n.val : ℝ) + 1 ≤ 2 * (halfPieces k : ℝ) := by
      exact_mod_cast (show n.val + 1 ≤ 2 * halfPieces k from n.isLt)
    exact ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) s.property.1) (by positivity),
      (div_le_one (by positivity)).2 (by linarith [s.property.2])⟩⟩

def wholePeriodSegmentCenterPiece (k : ℕ) : Fin (2 * halfPieces k) :=
  ⟨halfPieces k, by unfold halfPieces; omega⟩

@[simp] theorem wholePeriodSegmentPieceTime_center (k : ℕ) :
    wholePeriodSegmentPieceTime k (wholePeriodSegmentCenterPiece k) 0 = wholePeriodMidpoint := by
  apply Subtype.ext
  have hP : 0 < (halfPieces k : ℝ) := by unfold halfPieces; positivity
  change ((halfPieces k : ℝ) + 0) / (2 * (halfPieces k : ℝ)) = 1 / 2
  rw [add_zero]
  field_simp

/-- The successive closed half-period cuts cover the full bridge. -/
theorem wholePeriodSegmentPieceTime_surjective (k : ℕ) (u : Time) :
    ∃ (n : Fin (2 * halfPieces k)) (s : Time), wholePeriodSegmentPieceTime k n s = u := by
  let N := 2 * halfPieces k
  have hN : 0 < N := by unfold N halfPieces; omega
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hNcast : (N : ℝ) = 2 * (halfPieces k : ℝ) := by simp [N]
  by_cases hu : (u : ℝ) = 1
  · let n : Fin N := ⟨N - 1, by omega⟩
    refine ⟨n, 1, Subtype.ext ?_⟩
    change (((N - 1 : ℕ) : ℝ) + 1) / (2 * (halfPieces k : ℝ)) = (u : ℝ)
    rw [← hNcast, ← Nat.cast_one (R := ℝ), ← Nat.cast_add, Nat.sub_add_cancel (by omega), hu]
    exact div_self hN'.ne'
  · let x := (u : ℝ) * (N : ℝ)
    have hx₀ : 0 ≤ x := mul_nonneg u.property.1 hN'.le
    have hxN : x < (N : ℝ) := by
      dsimp only [x]
      simpa using mul_lt_mul_of_pos_right (lt_of_le_of_ne u.property.2 hu) hN'
    let n : Fin N := ⟨⌊x⌋₊, (Nat.floor_lt hx₀).2 hxN⟩
    have hlo : (n.val : ℝ) ≤ x := Nat.floor_le hx₀
    have hhi : x < (n.val : ℝ) + 1 := Nat.lt_floor_add_one x
    let s : Time := ⟨x - (n.val : ℝ), ⟨sub_nonneg.mpr hlo, by linarith only [hhi]⟩⟩
    refine ⟨n, s, Subtype.ext ?_⟩
    change ((n.val : ℝ) + (x - (n.val : ℝ))) / (2 * (halfPieces k : ℝ)) = (u : ℝ)
    rw [← hNcast, add_sub_cancel, mul_div_cancel_right₀ _ hN'.ne']

/-- The full anchored segment lasts the odd number of complete periods
specified by the extraction. -/
def wholePeriodSegmentDuration (T : Temperature) (k : ℕ) : ℝ :=
  (halfPieces k : ℝ) * T.val⁻¹

theorem wholePeriodSegmentDuration_pos (T : Temperature) (k : ℕ) :
    0 < wholePeriodSegmentDuration T k := by
  exact mul_pos (by unfold halfPieces; positivity) (inv_pos.mpr T.property)

/-- The warm rounding rule keeps the whole segment duration between
one and three times the prescribed quadratic time. -/
theorem wholePeriodSegmentDuration_floor_bounds (T : Temperature) {t₀ r : ℝ}
    (ht₀ : 0 < t₀) (hPeriod : T.val⁻¹ ≤ t₀ * r ^ 2) :
    let k := ⌊t₀ * r ^ 2 / T.val⁻¹⌋₊
    t₀ * r ^ 2 ≤ wholePeriodSegmentDuration T k ∧
      wholePeriodSegmentDuration T k ≤ 3 * t₀ * r ^ 2 := by
  intro k
  have hβ : 0 < T.val⁻¹ := inv_pos.mpr T.property
  have hUpper : (k : ℝ) * T.val⁻¹ ≤ t₀ * r ^ 2 :=
    (le_div_iff₀ hβ).mp (Nat.floor_le (by positivity))
  have hLower : t₀ * r ^ 2 < ((k : ℝ) + 1) * T.val⁻¹ :=
    (div_lt_iff₀ hβ).mp (Nat.lt_floor_add_one _)
  simp only [wholePeriodSegmentDuration, halfPieces, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
  exact ⟨by nlinarith only [hLower, hβ], by nlinarith only [hUpper, hPeriod]⟩

/-- In physical time the cut indexed by the marking vertex is time zero
relative to that vertex and halfway between the two anchors. -/
theorem wholePeriodSegmentPieceTime_physical (T : Temperature) (k : ℕ)
    (n : Fin (2 * halfPieces k)) (s : Time) :
    wholePeriodSegmentDuration T k * (wholePeriodSegmentPieceTime k n s : ℝ) -
        wholePeriodSegmentDuration T k / 2 =
      wholeCutTime T.val⁻¹ k n.val + (s : ℝ) * (T.val⁻¹ / 2) := by
  have hP : 0 < (halfPieces k : ℝ) := by unfold halfPieces; positivity
  change (halfPieces k : ℝ) * T.val⁻¹ *
      (((n.val : ℝ) + (s : ℝ)) / (2 * (halfPieces k : ℝ))) -
      (halfPieces k : ℝ) * T.val⁻¹ / 2 =
      ((n.val : ℝ) - halfPieces k) * (T.val⁻¹ / 2) + (s : ℝ) * (T.val⁻¹ / 2)
  field_simp
  ring

/-- The projected segment test at the mark's phase-zero vertex, read at
half the full bridge duration. -/
def wholePeriodMarkDiameterEvent (L : SideLength) (A : Set (Torus L)) (R : ℝ) :
    Set (ConfigurationPath 1 L) :=
  {ω | ω wholePeriodMidpoint 0 ∈ A ∧
    ∃ s u : Time, R < torusDistance L (ω s 0) (ω u 0)}

set_option maxHeartbeats 1000000 in
theorem measurableSet_wholePeriodMarkDiameterEvent (L : SideLength) {A : Set (Torus L)}
    (hA : MeasurableSet A) (R : ℝ) :
    MeasurableSet (wholePeriodMarkDiameterEvent L A R) := by
  have hVisit : MeasurableSet {ω : ConfigurationPath 1 L | ω wholePeriodMidpoint 0 ∈ A} :=
    ((continuous_apply 0).comp (continuous_eval_const wholePeriodMidpoint)).measurable hA
  have hDiameter : IsOpen {ω : ConfigurationPath 1 L |
      ∃ s u : Time, R < torusDistance L (ω s 0) (ω u 0)} := by
    rw [show {ω : ConfigurationPath 1 L | ∃ s u : Time, R < torusDistance L (ω s 0) (ω u 0)} =
        ⋃ s : Time, ⋃ u : Time, {ω : ConfigurationPath 1 L | R < torusDistance L (ω s 0) (ω u 0)} by
      ext ω
      simp only [mem_ofPred_eq, mem_iUnion]]
    refine isOpen_iUnion fun s ↦ isOpen_iUnion fun u ↦ ?_
    let f (ω : ConfigurationPath 1 L) : Torus L × Torus L := (ω s 0, ω u 0)
    have hf : Continuous f := ((continuous_apply 0).comp (continuous_eval_const s)).prodMk
      ((continuous_apply 0).comp (continuous_eval_const u))
    have hd : Continuous (fun ω : ConfigurationPath 1 L ↦ torusDistance L (f ω).1 (f ω).2) :=
      (continuous_torusDistance L).comp hf
    change IsOpen {ω : ConfigurationPath 1 L | (fun _ : ConfigurationPath 1 L ↦ R) ω <
      (fun ω : ConfigurationPath 1 L ↦ torusDistance L (f ω).1 (f ω).2) ω}
    exact isOpen_lt continuous_const hd
  exact hVisit.inter hDiameter.measurableSet

/-- The Bernoulli weight of the midpoint mark, restricted to the diameter
and midpoint-location event. -/
def wholePeriodMarkDiameterWeight (L : SideLength) (A : Set (Torus L)) (R : ℝ)
    (α : Icc (0 : ℝ) 1) : ConfigurationPath 1 L → ℝ≥0∞ :=
  (wholePeriodMarkDiameterEvent L A R).indicator (fun _ ↦ (unitInterval.toNNReal α : ℝ≥0∞))

theorem measurable_wholePeriodMarkDiameterWeight (L : SideLength) {A : Set (Torus L)}
    (hA : MeasurableSet A) (R : ℝ) (α : Icc (0 : ℝ) 1) :
    Measurable (wholePeriodMarkDiameterWeight L A R α) :=
  measurable_const.indicator (measurableSet_wholePeriodMarkDiameterEvent L hA R)

/-- The stronger Euclidean diameter restriction, summed over every winding
and weighted by the probability of the independent central mark. -/
def wholePeriodLiftedMarkDiameterKernel (L : SideLength) (t : ℝ)
    (A : Set (Torus L)) (R : ℝ) (α : Icc (0 : ℝ) 1)
    (p : LabelledEndpoints ⟨1, L⟩) : ℝ≥0∞ :=
  (unitInterval.toNNReal α : ℝ≥0∞) *
    liftedBridgeEndpointMass L t (localizedDiameter L t R A wholePeriodMidpoint p.1) p

theorem bridgeEndpointKernel_wholePeriodMarkDiameterWeight_le_lifted
    (L : SideLength) (t : ℝ) {A : Set (Torus L)} (hA : MeasurableSet A) (R : ℝ)
    (α : Icc (0 : ℝ) 1) (p : LabelledEndpoints ⟨1, L⟩) :
    bridgeEndpointKernel ⟨1, L⟩ t (wholePeriodMarkDiameterWeight L A R α) p ≤
      wholePeriodLiftedMarkDiameterKernel L t A R α p := by
  unfold bridgeEndpointKernel wholePeriodLiftedMarkDiameterKernel liftedBridgeEndpointMass
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro n
  let z := windingDisplacement ⟨1, L⟩ p n
  let γ (β : CoordinatePaths 1) := bridgeTrajectory ⟨1, L⟩ t ((z, β), p.1)
  let E := γ ⁻¹' wholePeriodMarkDiameterEvent L A R
  have hγ : Measurable γ := (continuous_bridgeTrajectory ⟨1, L⟩ t).measurable.comp
    ((measurable_const.prodMk measurable_id).prodMk measurable_const)
  have hE : MeasurableSet E := hγ (measurableSet_wholePeriodMarkDiameterEvent L hA R)
  have hSub : E ⊆ localizedDiameter L t R A wholePeriodMidpoint p.1 z := by
    rintro β ⟨hVisit, s, u, hLarge⟩
    exact ⟨hVisit, s, u, hLarge.trans_le
      (torusDistance_bridgeTrajectory_le_liftedEuclideanSeparation L t p.1 z β s u)⟩
  change displacementPDF ⟨1, L⟩ t z *
      (∫⁻ β, E.indicator (fun _ ↦ (unitInterval.toNNReal α : ℝ≥0∞)) β ∂coordinateBridge 1) ≤ _
  rw [lintegral_indicator_const hE]
  calc
    _ ≤ displacementPDF ⟨1, L⟩ t z * ((unitInterval.toNNReal α : ℝ≥0∞) *
        coordinateBridge 1 (localizedDiameter L t R A wholePeriodMidpoint p.1 z)) :=
      mul_le_mul' le_rfl (mul_le_mul' le_rfl (measure_mono hSub))
    _ = _ := by dsimp only [z]; ac_rfl

/-- Uniform all-winding comparator at the scale of the marked segment.
The coefficient multiplying the broadened localized heat kernel contains
one factor of the mark density and exponential decay in the ratio
between the squared site scale and the segment duration. -/
theorem exists_wholePeriodLiftedMarkDiameterKernel_le :
    ∃ (c : ℝ) (C : ℝ≥0∞), 0 < c ∧ C < ∞ ∧
      ∀ (T : Temperature) (k : ℕ) {t₀ r a : ℝ}, 0 < t₀ → 0 < r → 0 < a →
        wholePeriodSegmentDuration T k ≤ a * t₀ * r ^ 2 →
        ∀ (L : SideLength) (A : Set (Torus L)) (d : Torus L → ℝ),
          (∀ x, 0 ≤ d x) → (∀ x y, y ∈ A → d x ≤ torusDistance L x y) →
          ∀ (α : Icc (0 : ℝ) 1) (p : LabelledEndpoints ⟨1, L⟩),
            let t := wholePeriodSegmentDuration T k
            wholePeriodLiftedMarkDiameterKernel L t A (r / 8) α p ≤
              (unitInterval.toNNReal α : ℝ≥0∞) * C * ENNReal.ofReal (Real.exp (-c / (a * t₀))) *
                (ENNReal.ofReal (Real.exp (-(64 * c) * d (p.1 0) ^ 2 / t)) *
                  freeTorusHeatKernel L (2 * t) (p.1 0) (p.2 0) *
                  ENNReal.ofReal (Real.exp (-(64 * c) * d (p.2 0) ^ 2 / t))) := by
  obtain ⟨c, C, hc, hC, hTail⟩ := exists_localizedDiameter_kernel_tail
  refine ⟨c / 64, C, by positivity, hC, ?_⟩
  intro T k t₀ r a ht₀ hr ha hTime L A d hd₀ hd α p t
  have ht : 0 < t := wholePeriodSegmentDuration_pos T k
  have hDecay : -c * (r / 8) ^ 2 / t ≤ -(c / 64) / (a * t₀) := by
    apply (div_le_iff₀ ht).mpr
    have hNeg : -(c / 64) / (a * t₀) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)
    calc
      _ = (-(c / 64) / (a * t₀)) * (a * t₀ * r ^ 2) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonpos_left hTime hNeg
  have hEq : 64 * (c / 64) = c := by ring
  simp only [wholePeriodLiftedMarkDiameterKernel, hEq]
  calc
    _ ≤ (unitInterval.toNNReal α : ℝ≥0∞) *
        (C * ENNReal.ofReal (Real.exp (-c * (r / 8) ^ 2 / t)) *
          (ENNReal.ofReal (Real.exp (-c * d (p.1 0) ^ 2 / t)) *
            freeTorusHeatKernel L (2 * t) (p.1 0) (p.2 0) *
            ENNReal.ofReal (Real.exp (-c * d (p.2 0) ^ 2 / t)))) :=
      mul_le_mul' le_rfl (hTail ht (by positivity) L A d hd₀ hd wholePeriodMidpoint p)
    _ ≤ _ := by
      rw [← mul_assoc (unitInterval.toNNReal α : ℝ≥0∞),
        ← mul_assoc (unitInterval.toNNReal α : ℝ≥0∞) C]
      exact mul_le_mul' (mul_le_mul' le_rfl
        (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hDecay))) le_rfl

end MarkedSegment

namespace MarkedSegment

/-- The observable on chronological elementary paths. These are the paths
left in the extracted string before integrating out its internal joints. -/
def wholePeriodMarkPieceWeight (L : SideLength) (k : ℕ) (A : Set (Torus L)) (R : ℝ)
    (α : Icc (0 : ℝ) 1) (γ : Fin (2 * halfPieces k) → ConfigurationPath 1 L) : ℝ≥0∞ :=
  {γ : Fin (2 * halfPieces k) → ConfigurationPath 1 L |
    γ (wholePeriodSegmentCenterPiece k) 0 0 ∈ A ∧
      ∃ n m : Fin (2 * halfPieces k), ∃ s u : Time,
        R < torusDistance L (γ n s 0) (γ m u 0)}.indicator
          (fun _ ↦ (unitInterval.toNNReal α : ℝ≥0∞)) γ

set_option maxHeartbeats 1000000 in
theorem measurable_wholePeriodMarkPieceWeight (L : SideLength) (k : ℕ)
    {A : Set (Torus L)} (hA : MeasurableSet A) (R : ℝ) (α : Icc (0 : ℝ) 1) :
    Measurable (wholePeriodMarkPieceWeight L k A R α) := by
  let E := Fin (2 * halfPieces k) → ConfigurationPath 1 L
  have hEval (n : Fin (2 * halfPieces k)) (s : Time) :
      Continuous (fun γ : E ↦ γ n s 0) :=
    (continuous_apply 0).comp ((continuous_eval_const s).comp (continuous_apply n))
  have hVisit : MeasurableSet {γ : E | γ (wholePeriodSegmentCenterPiece k) 0 0 ∈ A} :=
    (hEval _ _).measurable hA
  have hDiameter : IsOpen {γ : E | ∃ n m : Fin (2 * halfPieces k), ∃ s u : Time,
      R < torusDistance L (γ n s 0) (γ m u 0)} := by
    rw [show {γ : E | ∃ n m : Fin (2 * halfPieces k), ∃ s u : Time,
        R < torusDistance L (γ n s 0) (γ m u 0)} =
        ⋃ n : Fin (2 * halfPieces k), ⋃ m : Fin (2 * halfPieces k), ⋃ s : Time, ⋃ u : Time,
          {γ : E | R < torusDistance L (γ n s 0) (γ m u 0)} by
      ext γ
      simp only [mem_ofPred_eq, mem_iUnion]]
    refine isOpen_iUnion fun n ↦ isOpen_iUnion fun m ↦ isOpen_iUnion fun s ↦ isOpen_iUnion fun u ↦ ?_
    let f (γ : E) : Torus L × Torus L := (γ n s 0, γ m u 0)
    have hf : Continuous f := (hEval n s).prodMk (hEval m u)
    have hd : Continuous (fun γ : E ↦ torusDistance L (f γ).1 (f γ).2) :=
      (continuous_torusDistance L).comp hf
    change IsOpen {γ : E | (fun _ : E ↦ R) γ <
      (fun γ : E ↦ torusDistance L (f γ).1 (f γ).2) γ}
    exact isOpen_lt continuous_const hd
  exact measurable_const.indicator (hVisit.inter hDiameter.measurableSet)

def wholePeriodMarkLengths (d : {t : ℝ // 0 < t}) (k : ℕ) :=
  List.replicate (2 * halfPieces k - 1) d

theorem wholePeriodMarkLengths_count (d : {t : ℝ // 0 < t}) (k : ℕ) :
    (wholePeriodMarkLengths d k).length + 1 = 2 * halfPieces k := by
  simp only [wholePeriodMarkLengths, List.length_replicate]
  unfold halfPieces
  omega

private theorem wholePeriodMarkLengths_duration (d : {t : ℝ // 0 < t}) (k : ℕ) :
    (openArmChainDuration d (wholePeriodMarkLengths d k)).val =
      (2 * (halfPieces k : ℝ)) * d.val := by
  have hCount : (((2 * halfPieces k - 1 : ℕ) + 1 : ℕ) : ℝ) = 2 * (halfPieces k : ℝ) := by
    exact_mod_cast (show 2 * halfPieces k - 1 + 1 = 2 * halfPieces k by
      simpa only [wholePeriodMarkLengths, List.length_replicate] using wholePeriodMarkLengths_count d k)
  simp only [Nat.cast_add, Nat.cast_one] at hCount
  rw [wholePeriodMarkLengths, openArmChainDuration_replicate, hCount]

private theorem openArmChainPieceTime_wholePeriodMarkLengths (d : {t : ℝ // 0 < t}) (k : ℕ)
    (n : Fin (2 * halfPieces k)) (s : Time) :
    openArmChainPieceTime d (wholePeriodMarkLengths d k)
      (n.cast (wholePeriodMarkLengths_count d k).symm) s = wholePeriodSegmentPieceTime k n s := by
  let i := n.cast (wholePeriodMarkLengths_count d k).symm
  have h := (openArmChainPieceTime_physical d (wholePeriodMarkLengths d k) i s).trans
    (openArmChainPieceElapsed_replicate d (2 * halfPieces k - 1) i s)
  rw [wholePeriodMarkLengths_duration] at h
  apply Subtype.ext
  change (openArmChainPieceTime d (wholePeriodMarkLengths d k) i s : ℝ) =
    ((n.val : ℝ) + (s : ℝ)) / (2 * (halfPieces k : ℝ))
  have hP : 0 < (halfPieces k : ℝ) := by unfold halfPieces; positivity
  apply (eq_div_iff (by positivity : 2 * (halfPieces k : ℝ) ≠ 0)).mpr
  have hd := d.property
  change 2 * (halfPieces k : ℝ) * d.val *
      (openArmChainPieceTime d (wholePeriodMarkLengths d k) i s : ℝ) =
      ((n.val : ℝ) + (s : ℝ)) * d.val at h
  apply mul_right_cancel₀ hd.ne'
  convert h using 1
  ring

private theorem measurable_openArmChainPiece (b : Box) (n : ℕ) (i : Fin (n + 1)) :
    Measurable (fun p : OpenArmChainSample b n ↦ openArmChainPiece b n p i) := by
  induction n with
  | zero => exact measurable_id
  | succ n ih =>
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact measurable_snd.fst
    · exact (ih j).comp measurable_snd.snd

/-- Free joint integral of the original elementary pieces of a selected
string, with its physical midpoint and diameter test. -/
def wholePeriodMarkPinnedChainMass (L : SideLength) (T : Temperature) (k : ℕ)
    (A : Set (Torus L)) (R : ℝ) (α : Icc (0 : ℝ) 1) (e : LabelledEndpoints ⟨1, L⟩) : ℝ≥0∞ :=
  let d : {t : ℝ // 0 < t} := ⟨T.val⁻¹ / 2, div_pos (inv_pos.mpr T.property) (by norm_num)⟩
  let lengths := wholePeriodMarkLengths d k
  lintegral_openArmPinnedChain ⟨1, L⟩ d lengths e
    (fun γ ↦ wholePeriodMarkPieceWeight L k A R α (fun n ↦
      openArmChainPiece ⟨1, L⟩ lengths.length γ (n.cast (wholePeriodMarkLengths_count d k).symm)))

/-- Integrate the exact local mark observable against the free pinned
elementary pieces of the entire string, including all interior joint
positions. The result is the localized weighted one-bridge kernel. -/
theorem lintegral_wholePeriodMarkPieceWeight_eq_bridgeEndpointKernel (L : SideLength)
    (T : Temperature) (k : ℕ) {A : Set (Torus L)} (hA : MeasurableSet A) (R : ℝ)
    (α : Icc (0 : ℝ) 1) (e : LabelledEndpoints ⟨1, L⟩) :
    wholePeriodMarkPinnedChainMass L T k A R α e =
      bridgeEndpointKernel ⟨1, L⟩ (wholePeriodSegmentDuration T k) (wholePeriodMarkDiameterWeight L A R α) e := by
  let d : {t : ℝ // 0 < t} := ⟨T.val⁻¹ / 2, div_pos (inv_pos.mpr T.property) (by norm_num)⟩
  let lengths := wholePeriodMarkLengths d k
  let f (γ : OpenArmChainSample ⟨1, L⟩ lengths.length) :=
    wholePeriodMarkPieceWeight L k A R α (fun n ↦
      openArmChainPiece ⟨1, L⟩ lengths.length γ (n.cast (wholePeriodMarkLengths_count d k).symm))
  have hf : Measurable f := (measurable_wholePeriodMarkPieceWeight L k hA R α).comp
    (measurable_pi_iff.mpr fun n ↦ measurable_openArmChainPiece ⟨1, L⟩ lengths.length _)
  have hDuration : (openArmChainDuration d lengths).val = wholePeriodSegmentDuration T k := by
    rw [wholePeriodMarkLengths_duration]
    change (2 * (halfPieces k : ℝ)) * (T.val⁻¹ / 2) = (halfPieces k : ℝ) * T.val⁻¹
    ring
  have hCut (ω : ConfigurationPath 1 L) :
      f (openArmChainCut ⟨1, L⟩ d lengths ω) = wholePeriodMarkDiameterWeight L A R α ω := by
    classical
    have hRead (n : Fin (2 * halfPieces k)) (s : Time) :
        openArmChainPiece ⟨1, L⟩ lengths.length (openArmChainCut ⟨1, L⟩ d lengths ω)
          (n.cast (wholePeriodMarkLengths_count d k).symm) s =
            ω (wholePeriodSegmentPieceTime k n s) := by
      rw [openArmChainPiece_apply_cut, openArmChainPieceTime_wholePeriodMarkLengths]
    have hDiam : (∃ n m : Fin (2 * halfPieces k), ∃ s u : Time,
        R < torusDistance L (ω (wholePeriodSegmentPieceTime k n s) 0)
          (ω (wholePeriodSegmentPieceTime k m u) 0)) ↔
        ∃ s u : Time, R < torusDistance L (ω s 0) (ω u 0) := by
      constructor
      · rintro ⟨n, m, s, u, h⟩
        exact ⟨_, _, h⟩
      · rintro ⟨s, u, h⟩
        obtain ⟨n, s', rfl⟩ := wholePeriodSegmentPieceTime_surjective k s
        obtain ⟨m, u', rfl⟩ := wholePeriodSegmentPieceTime_surjective k u
        exact ⟨n, m, s', u', h⟩
    unfold f wholePeriodMarkPieceWeight wholePeriodMarkDiameterWeight wholePeriodMarkDiameterEvent
    simp only [indicator_apply, mem_ofPred_eq, hRead, wholePeriodSegmentPieceTime_center, hDiam]
  change lintegral_openArmPinnedChain ⟨1, L⟩ d lengths e f = _
  rw [← lintegral_openArmChainCut ⟨1, L⟩ d lengths e hf, hDuration]
  simp_rw [hCut]
  exact (bridgeEndpointKernel_eq_mul_pinnedPathWeightMean ⟨1, L⟩
    (wholePeriodSegmentDuration_pos T k)
    ((measurable_wholePeriodMarkDiameterWeight L hA R α).comp measurable_snd) e).symm

/-- The free string integral at the rounded warm duration satisfies the
localized bridge bound with one Bernoulli factor per marked midpoint. -/
theorem exists_wholePeriodMarkPinnedChainMass_le :
    ∃ (c c' : ℝ) (C : ℝ≥0∞), 0 < c ∧ 0 < c' ∧ C < ∞ ∧
      ∀ (T : Temperature) {t₀ r : ℝ}, 0 < t₀ → 0 < r → T.val⁻¹ ≤ t₀ * r ^ 2 →
        ∀ (L : SideLength) {A : Set (Torus L)}, MeasurableSet A →
          ∀ (d : Torus L → ℝ), (∀ x, 0 ≤ d x) →
            (∀ x y, y ∈ A → d x ≤ torusDistance L x y) →
            ∀ (α : Icc (0 : ℝ) 1) (p : LabelledEndpoints ⟨1, L⟩),
              let k := ⌊t₀ * r ^ 2 / T.val⁻¹⌋₊
              let t := wholePeriodSegmentDuration T k
              wholePeriodMarkPinnedChainMass L T k A (r / 8) α p ≤
                (unitInterval.toNNReal α : ℝ≥0∞) * C * ENNReal.ofReal (Real.exp (-c / t₀)) *
                  (ENNReal.ofReal (Real.exp (-c' * d (p.1 0) ^ 2 / t)) *
                    freeTorusHeatKernel L (2 * t) (p.1 0) (p.2 0) *
                    ENNReal.ofReal (Real.exp (-c' * d (p.2 0) ^ 2 / t))) := by
  obtain ⟨c, C, hc, hC, hBound⟩ := exists_wholePeriodLiftedMarkDiameterKernel_le
  refine ⟨c / 3, 64 * c, C, by positivity, by positivity, hC, ?_⟩
  intro T t₀ r ht₀ hr hPeriod L A hA d hd₀ hd α p k t
  rw [lintegral_wholePeriodMarkPieceWeight_eq_bridgeEndpointKernel L T k hA (r / 8) α p]
  refine (bridgeEndpointKernel_wholePeriodMarkDiameterWeight_le_lifted L t hA (r / 8) α p).trans ?_
  have hTime := (wholePeriodSegmentDuration_floor_bounds T ht₀ hPeriod).2
  simpa only [show -(c / 3) / t₀ = -c / (3 * t₀) by ring] using
    hBound T k ht₀ hr (by norm_num : (0 : ℝ) < 3) hTime L A d hd₀ hd α p

end MarkedSegment

/-- Read an original canonical half-period in the chronological direction
agreed with by the fixed-cut string law. -/
def canonicalWholePeriodChronologicalPiece (b : Box) (T : Temperature) (k : ℕ)
    (i : Fin b.particles) (p : CanonicalLoopSample b) (n : Fin (2 * halfPieces k)) (s : Time) :
    Torus b.side :=
  let q := wholePeriodPieceSlot p.1 k i n.val
  canonicalLoopHalfPath b T (!q.1) p (if q.1 then reverseTime s else s) q.2

theorem canonicalWholePeriodDiameterFail_iff_chronological (b : Box) (T : Temperature)
    (k : ℕ) (R : ℝ) (i : Fin b.particles) (p : CanonicalLoopSample b) :
    canonicalWholePeriodDiameterFail b T k R i p ↔
      ∃ n m : Fin (2 * halfPieces k), ∃ s u : Time,
        R < torusDistance b.side (canonicalWholePeriodChronologicalPiece b T k i p n s)
          (canonicalWholePeriodChronologicalPiece b T k i p m u) := by
  let ρ (n : Fin (2 * halfPieces k)) (s : Time) :=
    if (wholePeriodPieceSlot p.1 k i n.val).1 then reverseTime s else s
  have hρ (n : Fin (2 * halfPieces k)) (s : Time) : ρ n (ρ n s) = s := by
    by_cases h : (wholePeriodPieceSlot p.1 k i n.val).1 <;> simp [ρ, h]
  unfold canonicalWholePeriodDiameterFail
  constructor
  · rintro ⟨n, m, s, u, h⟩
    refine ⟨n, m, ρ n s, ρ m u, ?_⟩
    change R < torusDistance b.side
      (wholePeriodPieceFromHalves b p.1 k i n (ρ n (ρ n s)) (fun a ↦ canonicalLoopHalfPath b T a p))
      (wholePeriodPieceFromHalves b p.1 k i m (ρ m (ρ m u)) (fun a ↦ canonicalLoopHalfPath b T a p))
    simpa only [hρ]
  · rintro ⟨n, m, s, u, h⟩
    exact ⟨n, m, ρ n s, ρ m u, h⟩

/-- The chronological segment's middle cut reads the actual location used
by the canonical mark filter. -/
theorem canonicalWholePeriodChronologicalPiece_center_ae (b : Box) (v : Interaction)
    (T : Temperature) (k : ℕ) :
    ∀ᵐ p ∂canonicalLoopMeasure b v T, ∀ i : Fin b.particles,
      canonicalWholePeriodChronologicalPiece b T k i p (wholePeriodSegmentCenterPiece k) 0 =
        canonicalPhaseZeroPosition b i p := by
  filter_upwards [canonicalLoopHalfPath_endpoints_ae b v T false] with p hp i
  have he := congrFun (congrArg Prod.snd hp) i
  simpa [canonicalWholePeriodChronologicalPiece, wholePeriodSegmentCenterPiece,
    pathEndpoints, canonicalPhaseZeroPosition] using he

/-- The exact weight of the physical midpoint mark, as read from any
full segment with the original canonical half-period records. -/
theorem canonicalWholePeriodMarkDiameterWeight_eq_ae (b : Box) (v : Interaction)
    (T : Temperature) (k : ℕ) (A : Set (Torus b.side)) (R : ℝ) (α : Icc (0 : ℝ) 1) :
    ∀ᵐ p ∂canonicalLoopMeasure b v T, ∀ (i : Fin b.particles) (ω : ConfigurationPath 1 b.side),
      (∀ n s, ω (wholePeriodSegmentPieceTime k n s) 0 =
        canonicalWholePeriodChronologicalPiece b T k i p n s) →
      wholePeriodMarkDiameterWeight b.side A R α ω =
        if canonicalPhaseZeroPosition b i p ∈ A ∧ canonicalWholePeriodDiameterFail b T k R i p
        then (unitInterval.toNNReal α : ℝ≥0∞) else 0 := by
  classical
  filter_upwards [canonicalWholePeriodChronologicalPiece_center_ae b v T k] with p hp i ω hω
  have hCenter : ω wholePeriodMidpoint 0 = canonicalPhaseZeroPosition b i p := by
    simpa only [wholePeriodSegmentPieceTime_center] using
      (hω (wholePeriodSegmentCenterPiece k) 0).trans (hp i)
  have hDiam : (∃ s u : Time, R < torusDistance b.side (ω s 0) (ω u 0)) ↔
      canonicalWholePeriodDiameterFail b T k R i p := by
    rw [canonicalWholePeriodDiameterFail_iff_chronological]
    constructor
    · rintro ⟨s, u, h⟩
      obtain ⟨n, s', rfl⟩ := wholePeriodSegmentPieceTime_surjective k s
      obtain ⟨m, u', rfl⟩ := wholePeriodSegmentPieceTime_surjective k u
      exact ⟨n, m, s', u', by simpa only [hω] using h⟩
    · rintro ⟨n, m, s, u, h⟩
      exact ⟨wholePeriodSegmentPieceTime k n s, wholePeriodSegmentPieceTime k m u,
        by simpa only [hω]⟩
  have hEvent : ω ∈ wholePeriodMarkDiameterEvent b.side A R ↔
      canonicalPhaseZeroPosition b i p ∈ A ∧ canonicalWholePeriodDiameterFail b T k R i p := by
    exact (congrArg (fun y : Torus b.side ↦ y ∈ A) hCenter).to_iff.and hDiam
  unfold wholePeriodMarkDiameterWeight
  by_cases h : canonicalPhaseZeroPosition b i p ∈ A ∧ canonicalWholePeriodDiameterFail b T k R i p
  · rw [indicator_of_mem (hEvent.mpr h), ite_eq_left h]
  · rw [indicator_of_notMem (fun hm ↦ h (hEvent.mp hm)), ite_eq_right h]

/-- The original elementary paths of the selected window, reindexed by
their order along the segment. -/
def canonicalWholePeriodMarkPieces (b : Box) (T : Temperature) (k : ℕ)
    (i : Fin b.particles) (p : CanonicalLoopSample b) :
    Fin (2 * halfPieces k) → ConfigurationPath 1 b.side := fun n ↦
  ⟨fun s _ ↦ canonicalWholePeriodChronologicalPiece b T k i p n s, by
    apply continuous_pi
    intro _
    let q := wholePeriodPieceSlot p.1 k i n.val
    change Continuous (fun s : Time ↦ canonicalLoopHalfPath b T (!q.1) p
      (if q.1 then reverseTime s else s) q.2)
    refine ((continuous_apply q.2).comp (canonicalLoopHalfPath b T (!q.1) p).continuous).comp ?_
    cases q.1
    · exact continuous_id
    · exact reverseTime.continuous⟩

private theorem canonicalWholePeriodMarkPieceWeight_eq_ae (b : Box) (v : Interaction)
    (T : Temperature) (k : ℕ) (A : Set (Torus b.side)) (R : ℝ) (α : Icc (0 : ℝ) 1) :
    ∀ᵐ p ∂canonicalLoopMeasure b v T, ∀ (i : Fin b.particles),
      wholePeriodMarkPieceWeight b.side k A R α (canonicalWholePeriodMarkPieces b T k i p) =
        if canonicalPhaseZeroPosition b i p ∈ A ∧ canonicalWholePeriodDiameterFail b T k R i p
        then (unitInterval.toNNReal α : ℝ≥0∞) else 0 := by
  classical
  filter_upwards [canonicalWholePeriodChronologicalPiece_center_ae b v T k] with p hp i
  have hEvent : (canonicalWholePeriodMarkPieces b T k i p ∈
      {γ : Fin (2 * halfPieces k) → ConfigurationPath 1 b.side |
      γ (wholePeriodSegmentCenterPiece k) 0 0 ∈ A ∧
        ∃ n m : Fin (2 * halfPieces k), ∃ s u : Time,
          R < torusDistance b.side (γ n s 0) (γ m u 0)}) ↔
      canonicalPhaseZeroPosition b i p ∈ A ∧ canonicalWholePeriodDiameterFail b T k R i p := by
    change (canonicalWholePeriodChronologicalPiece b T k i p (wholePeriodSegmentCenterPiece k) 0 ∈ A ∧
      (∃ n m : Fin (2 * halfPieces k), ∃ s u : Time,
        R < torusDistance b.side (canonicalWholePeriodChronologicalPiece b T k i p n s)
          (canonicalWholePeriodChronologicalPiece b T k i p m u))) ↔ _
    rw [hp i, ← canonicalWholePeriodDiameterFail_iff_chronological]
  unfold wholePeriodMarkPieceWeight
  by_cases h : canonicalPhaseZeroPosition b i p ∈ A ∧ canonicalWholePeriodDiameterFail b T k R i p
  · rw [indicator_of_mem (hEvent.mpr h), ite_eq_left h]
  · rw [indicator_of_notMem (fun hm ↦ h (hEvent.mp hm)), ite_eq_right h]

/-- The inclusive canonical factorial coefficient can be integrated
with a product of the exact local piece weights on the disjoint windows.
The candidate collection then depends only on the long-cycle test. -/
theorem lintegral_canonicalWholePeriodDiameterCoefficient_eq_pieceWeights (b : Box)
    (v : Interaction) (T : Temperature) (A : Set (Torus b.side)) (Q k : ℕ) (R : ℝ)
    (α : Icc (0 : ℝ) 1) (n : ℕ) :
    (∫⁻ p, ∑ S ∈ admissibleCollections p.1 (halfPieces k + 1) (k + 1)
      (canonicalTerminalLargeDiameterLabels b T A Q k R p) n,
      ∏ _i ∈ S, (unitInterval.toNNReal α : ℝ≥0∞) ∂canonicalLoopMeasure b v T) =
    ∫⁻ p, ∑ S ∈ admissibleCollections p.1 (halfPieces k + 1) (k + 1)
      (canonicalTerminalLongLabels b univ Q p) n,
      ∏ i ∈ S, wholePeriodMarkPieceWeight b.side k A R α
        (canonicalWholePeriodMarkPieces b T k i p) ∂canonicalLoopMeasure b v T := by
  classical
  apply lintegral_congr_ae
  filter_upwards [canonicalWholePeriodMarkPieceWeight_eq_ae b v T k A R α] with p hp
  let C := canonicalTerminalLongLabels b univ Q p
  let F (i : Fin b.particles) :=
    canonicalPhaseZeroPosition b i p ∈ A ∧ canonicalWholePeriodDiameterFail b T k R i p
  let L := admissibleCollections p.1 (halfPieces k + 1) (k + 1) (C.filter F) n
  let U := admissibleCollections p.1 (halfPieces k + 1) (k + 1) C n
  have hC : canonicalTerminalLargeDiameterLabels b T A Q k R p = C.filter F := by
    ext i
    simp only [canonicalTerminalLargeDiameterLabels, canonicalTerminalLongLabels, C, F,
      Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  rw [hC]
  change (∑ S ∈ L, ∏ _i ∈ S, (unitInterval.toNNReal α : ℝ≥0∞)) =
    ∑ S ∈ U, ∏ i ∈ S, wholePeriodMarkPieceWeight b.side k A R α (canonicalWholePeriodMarkPieces b T k i p)
  have hSub : L ⊆ U := by
    intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hCard, hDisjoint⟩
    rcases Finset.mem_powersetCard.mp hCard with ⟨hIn, hSize⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨fun i hi ↦ (Finset.mem_filter.mp (hIn hi)).1, hSize⟩, hDisjoint⟩
  calc
    _ = ∑ S ∈ L, ∏ i ∈ S, wholePeriodMarkPieceWeight b.side k A R α
        (canonicalWholePeriodMarkPieces b T k i p) := by
      apply Finset.sum_congr rfl
      intro S hS
      apply Finset.prod_congr rfl
      intro i hi
      have hIn := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).1
      rw [hp i, ite_eq_left (Finset.mem_filter.mp (hIn hi)).2]
    _ = _ := by
      apply Finset.sum_subset hSub
      intro S hS hNot
      rcases Finset.mem_filter.mp hS with ⟨hCard, hDisjoint⟩
      rcases Finset.mem_powersetCard.mp hCard with ⟨hIn, hSize⟩
      have hBad : ∃ i ∈ S, ¬ F i := by
        by_contra! hForall
        exact hNot (Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨fun i hi ↦ Finset.mem_filter.mpr ⟨hIn hi, hForall i hi⟩, hSize⟩, hDisjoint⟩)
      obtain ⟨i, hi, hBad⟩ := hBad
      exact Finset.prod_eq_zero hi ((hp i).trans (ite_eq_right hBad))

end
end BoseEinstein
