import BoseEinstein.OpenArmWholePeriodOpenEdgeRegularity
import BoseEinstein.OpenArmWholePeriodMutualMeshClocks

/-! The explicit synchronized finite contact cover of a whole-period edge. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory Set MarkedSegment OpenArmFreezeContext OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.Bridge
open OAI.HardSphere.PathCutoff
open scoped ENNReal Classical

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

local notation "L" => b.side
local notation "T" => s.armDuration.val
local notation "h" => s.halfTime.val
local notation "C" => s.MutualMeshClockTag
local notation "Pin" => LabelledEndpoints (Box.mk 1 b.side)

/-- The mesh coefficient is controlled only by the elementary arm count
and the half-period duration. -/
def wholePeriodMutualMeshCoefficient : ℝ := (Fintype.card (C × C) : ℝ) * (h + 1)

/-- Only pins approached together at an actual physical comparable time
need to be separated. -/
def WholePeriodMutualPinGap (F : Finset s.Active) (e : s.MutualEdge F) (pin₁ pin₂ : Pin) (buffer gap : ℝ) : Prop :=
  ∀ n (p : Time × Time), p ∈ (s.freezeMutualTimes F e).overlap n → ∀ a c : Bool,
    T * |(p.1 : ℝ) - (subperiodBufferPin a : ℝ)| ≤ buffer →
    T * |(p.2 : ℝ) - (subperiodBufferPin c : ℝ)| ≤ buffer →
    gap ≤ torusDistance L (subperiodBufferPosition pin₁ a) (subperiodBufferPosition pin₂ c)

private theorem mutualMeshClock_pin_elapsed_mem (i : C) (q : Time) (a : Bool) {buffer : ℝ}
    (hBuffer : buffer < h) (hNear : T * |(s.mutualMeshClock i q : ℝ) - (subperiodBufferPin a : ℝ)| ≤ buffer) :
    T * (subperiodBufferPin a : ℝ) ∈ s.mutualMeshClockInterval i := by
  let p := s.mutualMeshClock i q
  let j := if i.1 then i.2 else i.2.rev
  have hp := s.mutualMeshClock_elapsed_mem i q
  change T * (p : ℝ) ∈ Icc ((j.val : ℝ) * h) (((j.val : ℝ) + 1) * h) at hp
  change T * (subperiodBufferPin a : ℝ) ∈ Icc ((j.val : ℝ) * h) (((j.val : ℝ) + 1) * h)
  cases a
  · change T * |(p : ℝ) - 0| ≤ buffer at hNear
    rw [sub_zero, abs_of_nonneg p.property.1] at hNear
    have hj : (j.val : ℝ) < 1 := (mul_lt_mul_iff_of_pos_right s.halfTime.property).mp (by simpa only [one_mul] using hp.1.trans_lt (hNear.trans_lt hBuffer))
    have hj' : j.val = 0 := by exact Nat.lt_one_iff.mp (by exact_mod_cast hj)
    simp only [hj', subperiodBufferPin, Bool.false_eq_true, ite_false, show ((0 : Time) : ℝ) = 0 from rfl,
      Nat.cast_zero, mul_zero, zero_mul, zero_add, one_mul]
    exact ⟨le_rfl, s.halfTime.property.le⟩
  · change T * |(p : ℝ) - 1| ≤ buffer at hNear
    rw [abs_of_nonpos (sub_nonpos.mpr p.property.2), neg_sub, mul_sub, mul_one] at hNear
    have hT := s.armDuration_val
    have hh : ((halfPieces k : ℝ) - 1) * h < ((j.val : ℝ) + 1) * h := by
      nlinarith only [hNear, hp.2, hBuffer, hT]
    have hj : (halfPieces k : ℝ) - 1 < (j.val : ℝ) + 1 := (mul_lt_mul_iff_of_pos_right s.halfTime.property).mp hh
    have hj' : (halfPieces k : ℝ) < (j.val : ℝ) + 2 := by linarith only [hj]
    have hj'' : halfPieces k < j.val + 2 := by exact_mod_cast hj'
    have hJ : j.val + 1 = halfPieces k := by
      have hm : j.val < halfPieces k := j.isLt.trans_le (le_of_eq s.pieceCount)
      omega
    have hJ' : (j.val : ℝ) + 1 = halfPieces k := by exact_mod_cast hJ
    change T * 1 ∈ Icc ((j.val : ℝ) * h) (((j.val : ℝ) + 1) * h)
    rw [mul_one, hT, ← hJ']
    exact ⟨mul_le_mul_of_nonneg_right (by linarith) s.halfTime.property.le, le_rfl⟩

private theorem legVariance_ge_of_buffer_slack {t buffer : ℝ} (ht : 0 < t) (hb : 0 ≤ buffer)
    (hCap : buffer ≤ t / 4) (p : Time) (hLeft : 3 * buffer / 4 ≤ t * (p : ℝ))
    (hRight : 3 * buffer / 4 ≤ t * (1 - (p : ℝ))) : buffer ≤ (legVariance t p : ℝ) := by
  let a := (3 * buffer / 4) / t
  have hA₁ : a ≤ (p : ℝ) := (div_le_iff₀ ht).mpr (by simpa only [mul_comm] using hLeft)
  have hA₂ : a ≤ 1 - (p : ℝ) := (div_le_iff₀ ht).mpr (by simpa only [mul_comm] using hRight)
  have hA : a ≤ 3 / 16 := by
    apply (div_le_iff₀ ht).mpr
    linarith only [hCap]
  have hProd : a * (1 - a) ≤ (p : ℝ) * (1 - (p : ℝ)) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hA₁) (sub_nonneg.mpr hA₂)]
  have hEq : t * a = 3 * buffer / 4 := by
    dsimp only [a]
    field_simp
  rw [legVariance_val ht.le]
  calc
    _ ≤ 2 * (3 * buffer / 4) * (1 - a) := by nlinarith only [mul_nonneg hb (sub_nonneg.mpr hA), hb]
    _ = 2 * t * (a * (1 - a)) := by rw [← hEq]; ring
    _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hProd (by positivity : 0 ≤ 2 * t)

private theorem exists_halfPeriod_meshTime (u : ℝ) (hu : 0 < u) (q : Time) :
    ∃ i : Fin (deletionArmBinCount h u (7 / 4)), h * |(q : ℝ) - (meshTime i 0 : ℝ)| ≤ u ^ (7 / 4 : ℝ) := by
  let N := deletionArmBinCount h u (7 / 4)
  have hd : 0 < u ^ (7 / 4 : ℝ) := Real.rpow_pos_of_pos hu _
  have hN : 0 < N := Nat.ceil_pos.mpr (div_pos s.halfTime.property hd)
  have hStep : h / (N : ℝ) ≤ u ^ (7 / 4 : ℝ) := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr hN)).mpr
    rw [mul_comm]
    exact (div_le_iff₀ hd).mp (Nat.le_ceil _)
  obtain ⟨i, p, rfl⟩ := mesh_covers hN q
  refine ⟨i, ?_⟩
  have hD : |(meshTime i p : ℝ) - (meshTime i 0 : ℝ)| ≤ 1 / (N : ℝ) := by
    change |((i.val : ℝ) + (p : ℝ)) / N - ((i.val : ℝ) + 0) / N| ≤ _
    rw [add_zero, ← sub_div, add_sub_cancel_left, abs_div, abs_of_nonneg p.property.1, abs_of_nonneg (Nat.cast_nonneg N)]
    exact div_le_div_of_nonneg_right p.property.2 (Nat.cast_nonneg _)
  exact (mul_le_mul_of_nonneg_left hD s.halfTime.property.le).trans (by simpa only [mul_one_div] using hStep)

set_option maxHeartbeats 1650000 in
/-- Sample both actual half-period clocks on the same mesh, retaining
only pairs with a sufficient variance in at least one path. This covers
every contact of regular paths with separated simultaneous pinned ends. -/
theorem exists_wholePeriodMutualContactCover (F : Finset s.Active) (e : s.MutualEdge F) (pin₁ pin₂ : Pin)
    {u radius gap : ℝ} (hu : 0 < u) (hu₁ : u ≤ 1) (hBuffer : u ^ (1 / 4 : ℝ) < h)
    (hCap : u ^ (1 / 4 : ℝ) ≤ T / 4) (hFine : u ^ (7 / 4 : ℝ) ≤ u ^ (1 / 4 : ℝ) / 4)
    (hGap : radius + 2 * (u ^ (1 / 16 : ℝ) / 10) < gap)
    (hPins : s.WholePeriodMutualPinGap F e pin₁ pin₂ (u ^ (1 / 4 : ℝ)) gap) :
    ∃ (J : Type) (_ : Fintype J) (mesh : J → Time × Time),
      (Fintype.card J : ℝ) ≤ s.wholePeriodMutualMeshCoefficient * u ^ (-(7 / 4) : ℝ) ∧
      (∀ j, u ^ (1 / 4 : ℝ) ≤ (legVariance T (mesh j).1 : ℝ) ∨ u ^ (1 / 4 : ℝ) ≤ (legVariance T (mesh j).2 : ℝ)) ∧
      (s.wholePeriodPinnedRegularPath u pin₁ ×ˢ s.wholePeriodPinnedRegularPath u pin₂) ∩
        openArmCanonicalContact L (s.freezeMutualTimes F e).overlap radius ⊆
          ⋃ j, deletionArmPairBall L (mesh j) (radius + 2 * u ^ (4 / 5 : ℝ)) := by
  let w := u ^ (1 / 4 : ℝ)
  let d := u ^ (7 / 4 : ℝ)
  let I := (C × C) × Fin (deletionArmBinCount h u (7 / 4))
  let M (j : I) := (s.mutualMeshClock j.1.1 (meshTime j.2 0), s.mutualMeshClock j.1.2 (meshTime j.2 0))
  let J := {j : I // w ≤ (legVariance T (M j).1 : ℝ) ∨ w ≤ (legVariance T (M j).2 : ℝ)}
  let mesh (j : J) := M j.val
  have hCount : (Fintype.card I : ℝ) ≤ s.wholePeriodMutualMeshCoefficient * u ^ (-(7 / 4) : ℝ) :=
    DeletionArmBathGeometry.card_mesh_le (I := C × C) s.halfTime.property hu hu₁ le_rfl
  refine ⟨J, inferInstance, mesh, (Nat.cast_le.mpr (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)).trans hCount,
    fun j ↦ j.property, ?_⟩
  rintro ⟨γ₁, γ₂⟩ ⟨⟨hγ₁, hγ₂⟩, n, p, hp, hHit⟩
  obtain ⟨i, j, q, rfl⟩ := s.freezeMutualTimes_overlap_exists_clocks F e n p hp
  let a := s.mutualMeshClock i q
  let c := s.mutualMeshClock j q
  let close (p : Time) (b : Bool) := T * |(p : ℝ) - (subperiodBufferPin b : ℝ)| ≤ w
  have hPinAt (pin : Pin) (γ : ConfigurationPath 1 L) (hγ : γ ∈ s.wholePeriodPinnedRegularPath u pin) (b : Bool) :
      γ (subperiodBufferPin b) 0 = subperiodBufferPosition pin b := by
    cases b
    · exact congrFun (congrArg Prod.fst hγ.1) 0
    · exact congrFun (congrArg Prod.snd hγ.1) 0
  have hNo : (∃ b, close a b) → ¬ (∃ b, close c b) := by
    rintro ⟨b₁,hb₁⟩ ⟨b₂,hb₂⟩
    have hd₁ := (hγ₁.2 _ (s.mutualMeshClockInterval_mem i)).1 a (subperiodBufferPin b₁)
      (s.mutualMeshClock_elapsed_mem i q) (s.mutualMeshClock_pin_elapsed_mem i q b₁ hBuffer hb₁) hb₁
    have hd₂ := (hγ₂.2 _ (s.mutualMeshClockInterval_mem j)).1 c (subperiodBufferPin b₂)
      (s.mutualMeshClock_elapsed_mem j q) (s.mutualMeshClock_pin_elapsed_mem j q b₂ hBuffer hb₂) hb₂
    rw [hPinAt pin₁ γ₁ hγ₁, torusDistance_comm L] at hd₁
    rw [hPinAt pin₂ γ₂ hγ₂] at hd₂
    have hP := hPins n (a,c) hp b₁ b₂ hb₁ hb₂
    change torusDistance L (γ₁ a 0) (γ₂ c 0) ≤ radius at hHit
    have hT₁ := torusDistance_triangle L (subperiodBufferPosition pin₁ b₁) (γ₁ a 0) (subperiodBufferPosition pin₂ b₂)
    have hT₂ := torusDistance_triangle L (γ₁ a 0) (γ₂ c 0) (subperiodBufferPosition pin₂ b₂)
    linarith only [hd₁, hd₂, hP, hHit, hT₁, hT₂, hGap]
  obtain ⟨p, hpStep⟩ := s.exists_halfPeriod_meshTime u hu q
  let a' := s.mutualMeshClock i (meshTime p 0)
  let c' := s.mutualMeshClock j (meshTime p 0)
  have hs₁ : T * |(a : ℝ) - (a' : ℝ)| ≤ d := (s.mutualMeshClock_physical_abs_sub i q _).trans_le hpStep
  have hs₂ : T * |(c : ℝ) - (c' : ℝ)| ≤ d := (s.mutualMeshClock_physical_abs_sub j q _).trans_le hpStep
  have hVar (t₀ t₁ : Time) (ht₀ : ¬ ∃ b, close t₀ b) (hStep : T * |(t₀ : ℝ) - (t₁ : ℝ)| ≤ d) :
      w ≤ (legVariance T t₁ : ℝ) := by
    have hLeft : w < T * (t₀ : ℝ) := by
      have h' := lt_of_not_ge (fun hz ↦ ht₀ ⟨false, hz⟩)
      change w < T * |(t₀ : ℝ) - 0| at h'
      simpa only [sub_zero, abs_of_nonneg t₀.property.1] using h'
    have hRight : w < T * (1 - (t₀ : ℝ)) := by
      have h' := lt_of_not_ge (fun hz ↦ ht₀ ⟨true, hz⟩)
      change w < T * |(t₀ : ℝ) - 1| at h'
      rwa [abs_of_nonpos (sub_nonpos.mpr t₀.property.2), neg_sub] at h'
    have hD₀ := mul_le_mul_of_nonneg_left (le_abs_self ((t₀ : ℝ) - (t₁ : ℝ))) s.armDuration.property.le
    have hD₁ := mul_le_mul_of_nonneg_left (neg_le_abs ((t₀ : ℝ) - (t₁ : ℝ))) s.armDuration.property.le
    exact legVariance_ge_of_buffer_slack s.armDuration.property (Real.rpow_nonneg hu.le _) hCap t₁
      (by nlinarith only [hLeft, hStep, hFine, hD₀]) (by nlinarith only [hRight, hStep, hFine, hD₁])
  have hKeep : w ≤ (legVariance T a' : ℝ) ∨ w ≤ (legVariance T c' : ℝ) := by
    by_cases ha : ∃ b, close a b
    · exact Or.inr (hVar c c' (hNo ha) hs₂)
    · exact Or.inl (hVar a a' ha hs₁)
  refine mem_iUnion.mpr ⟨⟨((i,j),p), hKeep⟩, ?_⟩
  have hd₁ := (hγ₁.2 _ (s.mutualMeshClockInterval_mem i)).2 a a'
    (s.mutualMeshClock_elapsed_mem i q) (s.mutualMeshClock_elapsed_mem i (meshTime p 0)) hs₁
  have hd₂ := (hγ₂.2 _ (s.mutualMeshClockInterval_mem j)).2 c c'
    (s.mutualMeshClock_elapsed_mem j q) (s.mutualMeshClock_elapsed_mem j (meshTime p 0)) hs₂
  rw [torusDistance_comm L] at hd₁
  change torusDistance L (γ₁ a' 0) (γ₂ c' 0) ≤ radius + 2 * u ^ (4 / 5 : ℝ)
  change torusDistance L (γ₁ a 0) (γ₂ c 0) ≤ radius at hHit
  have hT₁ := torusDistance_triangle L (γ₁ a' 0) (γ₁ a 0) (γ₂ c' 0)
  have hT₂ := torusDistance_triangle L (γ₁ a 0) (γ₂ c 0) (γ₂ c' 0)
  linarith only [hd₁, hd₂, hHit, hT₁, hT₂]

end
end BoseEinstein.OpenArmWholePeriodStitch
