import BoseEinstein.SparseProbeWholePeriodHardSphere
import BoseEinstein.SparseProbeRetainedDensity

/-! The long warm replacement window has a rounded healing-time clock. -/

namespace BoseEinstein

open Filter MeasureTheory Set MarkedSegment OAI.HardSphere OAI.HardSphere.Wiener
open scoped Topology

noncomputable section

/-- Round down the healing-time duration to an odd number of half-periods. -/
def sparseWholePeriodArmIndex (u β τ : ℝ) : ℕ := ⌊τ / (u * β) - 1 / 2⌋₊

theorem sparseWholePeriodArmClock_duration_bounds {u β τ : ℝ}
    (hu : 0 < u) (hβ : 0 < β) (hτ : 0 < τ) (hSmall : u * β ≤ τ / 2) :
    (halfPieces (sparseWholePeriodArmIndex u β τ) : ℝ) * (β / 2) ∈ Icc (τ / (2 * u)) (τ / u) := by
  let q := τ / (u * β)
  let k := sparseWholePeriodArmIndex u β τ
  have hβ' : β ≤ τ / (2 * u) := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [hSmall]
  have hq : 0 ≤ q - 1 / 2 := by
    apply sub_nonneg.mpr
    exact (le_div_iff₀ (mul_pos hu hβ)).mpr (by linarith only [hSmall, hτ])
  have hfloor : (k : ℝ) ≤ q - 1 / 2 := Nat.floor_le hq
  have hceil : q - 1 / 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hqId : β * q = τ / u := by dsimp only [q]; field_simp
  have hlo := mul_lt_mul_of_pos_left hceil hβ
  have hhi := mul_le_mul_of_nonneg_left hfloor hβ.le
  change (halfPieces k : ℝ) * (β / 2) ∈ Icc (τ / (2 * u)) (τ / u)
  have hhalf : τ / u = 2 * (τ / (2 * u)) := by ring
  simp only [halfPieces, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, mem_Icc]
  constructor <;> nlinarith only [hlo, hhi, hqId, hhalf, hβ']

/-- The exact root window has two equal warm arms. Its cycle cutoff still
diverges when one whole period is small compared to healing time. -/
theorem tendsto_sparseWholePeriodArmClock_cutoff_atTop {ι : Type*} {F : Filter ι}
    {u β : ι → ℝ} {τ : ℝ} (hτ : 0 < τ)
    (hPos : ∀ᶠ i in F, 0 < u i * β i) (hRate : Tendsto (fun i ↦ u i * β i) F (𝓝 0)) :
    Tendsto (fun i ↦ halfPieces (sparseWholePeriodArmIndex (u i) (β i) τ)) F atTop := by
  apply tendsto_atTop.mpr
  intro n
  have hThreshold : 0 < τ / ((n : ℝ) + 1) := by positivity
  filter_upwards [hPos, hRate.eventually_lt_const hThreshold] with i hPosi hi
  have hFloor : n ≤ sparseWholePeriodArmIndex (u i) (β i) τ := by
    apply Nat.le_floor
    have h := (lt_div_iff₀ (show 0 < (n : ℝ) + 1 by positivity)).mp hi
    rw [le_sub_iff_add_le]
    exact (le_div_iff₀ hPosi).mpr (by nlinarith only [h, hPosi])
  unfold halfPieces
  omega

/-- The number of whole periods in the two warm arms is exactly the
eligibility cutoff of the stitched physical law. -/
theorem sparseWholePeriodArmClock_cutoff_eq (b : Box) (T : Temperature) (k : ℕ)
    (σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles) (hLong : halfPieces k < rootedCycleLength σ root) :
    let s := sparseWholePeriodStitch b T k σ root hLong
    2 * s.armDuration.val = (halfPieces k : ℝ) * T.val⁻¹ := by
  intro s
  rw [s.armDuration_val]
  change 2 * ((halfPieces k : ℝ) * (T.val⁻¹ / 2)) = _
  ring

namespace OpenArmWholePeriodStitch

open private armStart armEnd armVertex armOffset from BoseEinstein.OpenArmWholePeriodStitchFibres

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

/-- The two warm anchor labels are permutations of the original midpoint labels. -/
def sparseWholePeriodAnchorLabel (incoming : Bool) : Equiv.Perm (Fin b.particles) :=
  if incoming then wholePeriodCenteredStart s.closure k
  else (s.closure ^ halfPieces k) * wholePeriodCenteredStart s.closure k

private theorem sparseWholePeriodAnchor_eq_freezePins (root : s.Active) (e : LabelledEndpoints b) (d : Bool) :
    s.sparseWholePeriodAnchor root (s.splitRootExposed root (s.vertexRecords e).2).2 d =
      (s.freezePins (root, d) (s.vertexRecords e).2).1 0 := by
  let q := s.splitRootExposed root (s.vertexRecords e).2
  have h := congrArg (fun p : LabelledEndpoints ⟨1, b.side⟩ ↦ p.1 0)
    (s.freezePins_sparseRootInsert_eq root q.2 d q.1)
  change (s.freezePins (root, d) ((s.splitRootExposed root).symm q)).1 0 =
    s.sparseWholePeriodAnchor root q.2 d at h
  dsimp only [q] at h
  rw [MeasurableEquiv.symm_apply_apply] at h
  exact h.symm

/-- A true warm anchor is one old particle at the common midpoint cut,
with the specified orbit shift. This identifies the cut whose physical
one-body estimates control crowded and close anchor losses. -/
theorem sparseWholePeriodAnchor_eq_midpoint (root : s.Active) (e : LabelledEndpoints b) (d : Bool) :
    s.sparseWholePeriodAnchor root (s.splitRootExposed root (s.vertexRecords e).2).2 d =
      e.1 (s.sparseWholePeriodAnchorLabel d root.val) := by
  rw [s.sparseWholePeriodAnchor_eq_freezePins, s.freezePins_eq_exposed, s.vertexRecords_exposed]
  cases d
  · change wholePeriodVertexPosition b s.first e
      (wholePeriodPieceSlot s.closure k root.val (halfPieces k + halfPieces k)) = _
    rw [← two_mul, wholePeriodPieceSlot_even_centeredStart]
    rfl
  · change wholePeriodVertexPosition b s.first e (wholePeriodPieceSlot s.closure k root.val (2 * 0)) = _
    rw [wholePeriodPieceSlot_even_centeredStart, pow_zero, Equiv.Perm.one_apply]
    rfl

end OpenArmWholePeriodStitch
end
end BoseEinstein
