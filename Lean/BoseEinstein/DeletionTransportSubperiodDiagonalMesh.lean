import BoseEinstein.DeletionTransportSubperiodPairDilute
import BoseEinstein.DeletionTransportArmBathFromGeometry

/-! # The diagonal mesh of a physical subperiod edge -/

namespace BoseEinstein

open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.Bridge OAI.HardSphere.PathCutoff

noncomputable section

set_option maxHeartbeats 1000000 in
/-- Partition the physical diagonal into two common endpoint buffers and
a uniform mesh of the remaining interval. Its variance floor and count
are the ones needed for the dilute mean estimate on either branch. -/
theorem exists_subperiodDiagonalMesh (L : SideLength) {t u gap : ℝ}
    (ht : 0 < t) (hu : 0 < u) (hu₁ : u ≤ 1) (hBuffer : 2 * u ^ (1 / 4 : ℝ) < t)
    (p q : LabelledEndpoints ⟨1, L⟩)
    (hPins : ∀ a, gap ≤ torusDistance L (subperiodBufferPosition p a) (subperiodBufferPosition q a)) :
    let N := deletionArmBinCount t u (7 / 4)
    ∃ mesh : Fin N → Time,
      (Fintype.card (Fin N) : ℝ) ≤ (t + 1) * u ^ (-(7 / 4) : ℝ) ∧
      (∀ i, u ^ (1 / 4 : ℝ) ≤ (legVariance t (mesh i) : ℝ)) ∧
      (∀ s : Time,
        (∃ a c, |(s : ℝ) - (subperiodBufferPin a : ℝ)| ≤ u ^ (1 / 4 : ℝ) / t ∧
          |(s : ℝ) - (subperiodBufferPin c : ℝ)| ≤ u ^ (1 / 4 : ℝ) / t ∧
          gap ≤ torusDistance L (subperiodBufferPosition p a) (subperiodBufferPosition q c)) ∨
        ∃ i, |(s : ℝ) - (mesh i : ℝ)| ≤ u ^ (7 / 4 : ℝ) / t) := by
  intro N
  let c := u ^ (1 / 4 : ℝ) / t
  let w := 1 - 2 * c
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hc₂ : 2 * c < 1 := by
    dsimp only [c]
    rw [← mul_div_assoc, div_lt_iff₀ ht, one_mul]
    exact hBuffer
  have hw : 0 < w := by dsimp only [w]; linarith only [hc₂]
  have hw₁ : w ≤ 1 := by dsimp only [w]; linarith only [hc]
  have hmem (s : Time) : c + w * (s : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨add_nonneg hc (mul_nonneg hw.le s.property.1), ?_⟩
    have h := mul_le_of_le_one_right hw.le s.property.2
    dsimp only [w] at h
    linarith only [h, hc]
  let C (s : Time) : Time := ⟨c + w * (s : ℝ), hmem s⟩
  have hC (s q : Time) : |(C s : ℝ) - (C q : ℝ)| ≤ 1 * |(s : ℝ) - (q : ℝ)| := by
    change |c + w * (s : ℝ) - (c + w * (q : ℝ))| ≤ _
    rw [show c + w * (s : ℝ) - (c + w * (q : ℝ)) = w * ((s : ℝ) - (q : ℝ)) by ring,
      abs_mul, abs_of_pos hw]
    exact mul_le_mul_of_nonneg_right hw₁ (abs_nonneg _)
  have hδ : 0 < u ^ (7 / 4 : ℝ) := Real.rpow_pos_of_pos hu _
  have hN : 0 < N := Nat.ceil_pos.mpr (div_pos ht hδ)
  have hStep : t / (N : ℝ) ≤ u ^ (7 / 4 : ℝ) := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr hN)).mpr
    rw [mul_comm]
    exact (div_le_iff₀ hδ).mp (Nat.le_ceil _)
  have hCount : (N : ℝ) ≤ (t + 1) * u ^ (-(7 / 4) : ℝ) := by
    simpa only [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul] using
      DeletionArmBathGeometry.card_mesh_le (I := Unit) ht hu hu₁ (C := 1) (by simp)
  let mesh (i : Fin N) := C (meshTime i 0)
  refine ⟨mesh, by simpa only [Fintype.card_fin] using hCount, ?_, ?_⟩
  · intro i
    have hVar₀ : c ≤ (mesh i : ℝ) := by
      change c ≤ c + w * (meshTime i 0 : ℝ)
      exact le_add_of_nonneg_right (mul_nonneg hw.le (meshTime i 0).property.1)
    have hVar₁ : c ≤ 1 - (mesh i : ℝ) := by
      change c ≤ 1 - (c + w * (meshTime i 0 : ℝ))
      have h := mul_le_of_le_one_right hw.le (meshTime i 0).property.2
      dsimp only [w] at h
      linarith only [h]
    exact deletionArmBuffer_le_legVariance ht.le _ (by simpa only [mul_comm t] using (div_le_iff₀ ht).mp hVar₀)
      (by simpa only [mul_comm t] using (div_le_iff₀ ht).mp hVar₁)
  · intro s
    by_cases hS : (s : ℝ) ≤ c
    · have hS' : |(s : ℝ) - (subperiodBufferPin false : ℝ)| ≤ c := by
        change |(s : ℝ) - 0| ≤ c
        rwa [sub_zero, abs_of_nonneg s.property.1]
      exact Or.inl ⟨false, false, hS', hS', hPins false⟩
    by_cases hE : 1 - (s : ℝ) ≤ c
    · have hE' : |(s : ℝ) - (subperiodBufferPin true : ℝ)| ≤ c := by
        change |(s : ℝ) - 1| ≤ c
        rwa [abs_of_nonpos (sub_nonpos.mpr s.property.2), neg_sub]
      exact Or.inl ⟨true, true, hE', hE', hPins true⟩
    let k : Time := ⟨((s : ℝ) - c) / w,
      div_nonneg (sub_nonneg.mpr (le_of_lt (lt_of_not_ge hS))) hw.le,
      (div_le_iff₀ hw).mpr (by dsimp only [w]; linarith only [lt_of_not_ge hE])⟩
    have hk : C k = s := by
      apply Subtype.ext
      change c + w * (((s : ℝ) - c) / w) = (s : ℝ)
      rw [mul_div_cancel₀ _ hw.ne']
      ring
    obtain ⟨⟨_, i⟩, _, hi, _⟩ := openArmOverlapMesh_covers
      (fun (_ : Unit) (_ _ : Time) ↦ True) (fun _ ↦ subperiodBufferPin)
      (fun (_ : Unit) ↦ ()) (fun _ ↦ C) (fun _ ↦ C) hN zero_le_one zero_le_one
      (fun _ ↦ hC) (fun _ ↦ hC) () k
    change |(C k : ℝ) - (mesh i : ℝ)| ≤ 1 / (N : ℝ) at hi
    rw [hk] at hi
    refine Or.inr ⟨i, hi.trans ?_⟩
    rw [le_div_iff₀ ht, mul_comm, mul_one_div]
    exact hStep


section ActualModels

open MeasureTheory OpenArmFreezeContext CanonicalSubperiodPair
open scoped ENNReal

variable (b : Box) (v : Interaction) {r : ℝ} (hr : 0 < r)
  (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : CanonicalSubperiodLift b)

local notation "density" => canonicalSubperiodRecordedArmDensity b v hr τ σ Finset.univ F radius
  regularity clearance anchorCap visitorCap baseline fill
local notation "cutModel" => canonicalSubperiodCutoffEndpointModel b v hr τ σ F radius regularity clearance
  anchorCap visitorCap baseline fill

set_option maxHeartbeats 1000000 in
/-- Closed cutoff edge estimate with an explicit mesh size, from separation
of the two measured anchor pins and the two proposed mark pins. -/
theorem integral_canonicalSubperiodCutoffEndpointModel_deficit_le_of_separatedPins
    (e : SubperiodFrozenMarkExterior b F) (u : UnfrozenMarkPositions b F)
    (k : Edge τ σ F) (hk : k ∈ (cutModel e).edges)
    (hSide : 2 * (31 * radius) ≤ b.side.val / 2) (hu : 0 < regularity) (hu₁ : regularity ≤ 1)
    (hBuffer : 2 * regularity ^ (1 / 4 : ℝ) < r)
    (hRange : confinementRange v ≤ regularity ^ (4 / 5 : ℝ))
    {gap : ℝ} (hSep : confinementRange v + 2 * (regularity ^ (1 / 16 : ℝ) / 10) < gap) :
    let l := left τ σ F k
    let j := right τ σ F k
    let p (i : RemainingArm F) := (e, u (canonicalSubperiodRemainingPair b F i))
    let z (i : RemainingArm F) := canonicalSubperiodArmRecord b F (p i)
    let pin (i : RemainingArm F) := subperiodOuterArmEndpoint b τ σ (subperiodCanonicalAssignment τ σ)
      i.val (z i).1
    (∀ i : ends τ σ F k, canonicalSubperiodArmHeat b r τ σ e.1.1 i.val.val (p i).2 *
      (2 : ℝ≥0∞)⁻¹ ≤ density i (p i)) →
    (∀ a, gap ≤ torusDistance b.side (subperiodBufferPosition (pin l) a) (subperiodBufferPosition (pin j) a)) →
    (∫ a, deficit τ σ F v r k (fun i ↦ a i.val) ∂(cutModel e).sample u) ≤
      (2 * (r + 1) * (6 * (Real.sqrt (2 * Real.pi))⁻¹) ^ 3) * regularity ^ (11 / 40 : ℝ) := by
  intro l j p z pin hFraction hPins
  obtain ⟨q, hCount, hVar, hMesh⟩ := exists_subperiodDiagonalMesh b.side hr hu hu₁ hBuffer
    (pin l) (pin j) hPins
  exact integral_canonicalSubperiodCutoffEndpointModel_deficit_le_dilute b v hr τ σ F radius regularity
    clearance anchorCap visitorCap baseline fill e u k hk hSide hu q hCount hVar hRange hSep hFraction hMesh

set_option maxHeartbeats 1000000 in
/-- Split cutoff edge estimate with the same explicit mesh, using the
actual measured pins of the split survivor sample. -/
theorem integral_subperiodSplitCutoffEndpointModel_deficit_le_of_separatedPins
    (root : Fin b.particles) (x y : Torus b.side) (z : SubperiodSplitFrozenArray b root F)
    (hRoot : root ∉ F) (k : Edge τ σ F)
    (hk : k ∈ cutoffEdges (subperiodSplitFreezeData b root x y r radius regularity clearance anchorCap visitorCap)
      τ σ F z.1)
    (hSide : 2 * (31 * radius) ≤ b.side.val / 2) (hu : 0 < regularity) (hu₁ : regularity ≤ 1)
    (hBuffer : 2 * regularity ^ (1 / 4 : ℝ) < r)
    (hRange : confinementRange v ≤ regularity ^ (4 / 5 : ℝ))
    {gap : ℝ} (hSep : confinementRange v + 2 * (regularity ^ (1 / 16 : ℝ) / 10) < gap) :
    let l := left τ σ F k
    let j := right τ σ F k
    let pin (i : RemainingArm F) := subperiodSplitArmPins b root τ σ x y i.val z.1
    let D := subperiodSplitFreezeData b root x y r radius regularity clearance anchorCap visitorCap
    let M := subperiodSplitEndpointModel b root v hr τ σ Finset.univ F radius regularity clearance
      anchorCap visitorCap baseline fill (cutoffEdges D τ σ F z.1) z
    (∀ i : ends τ σ F k, (2 : ℝ≥0∞)⁻¹ ≤
      subperiodSplitTestedArmMeasure b root v τ σ F hr x y radius regularity clearance
        anchorCap visitorCap baseline Finset.univ fill z i Set.univ) →
    (∀ a, gap ≤ torusDistance b.side (subperiodBufferPosition (pin l) a) (subperiodBufferPosition (pin j) a)) →
    (∫ a, deficit τ σ F v r k (fun i ↦ a i.val)
      ∂M.sample (subperiodSplitObservedEndpoints b root F x y z)) ≤
      (2 * (r + 1) * (6 * (Real.sqrt (2 * Real.pi))⁻¹) ^ 3) * regularity ^ (11 / 40 : ℝ) := by
  intro l j pin D M hFraction hPins
  obtain ⟨q, hCount, hVar, hMesh⟩ := exists_subperiodDiagonalMesh b.side hr hu hu₁ hBuffer
    (pin l) (pin j) hPins
  exact integral_subperiodSplitCutoffEndpointModel_deficit_le_dilute b v hr τ σ F radius regularity
    clearance anchorCap visitorCap baseline fill root x y z hRoot k hk hSide hu q hCount hVar hRange hSep hFraction hMesh

end ActualModels

end
end BoseEinstein
