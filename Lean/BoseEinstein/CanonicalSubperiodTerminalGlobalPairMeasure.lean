import BoseEinstein.CanonicalSubperiodTerminalRootFreeMeasure
import BoseEinstein.CanonicalSubperiodTerminalPairNameMeasure

/-! # Global canonical unary law grouped by physical pairing -/

namespace BoseEinstein

open MeasureTheory OpenArmFreezeContext
open scoped ENNReal Classical

noncomputable section

variable {J : Type*} [Fintype J] [DecidableEq J] (D : Finset J)

local notation "P" => Equiv.Perm J
local notation "Free" => CanonicalFreeMarks D
local notation "Key" => CanonicalRecordedAnchors D
local notation "Rep" => canonicalRecordedAnchorRepresentative D

private def recordedFibreEquiv : (Σ k : Key, CanonicalAssignmentFibre D (Rep k)) ≃ P :=
  (Equiv.sigmaCongrRight fun k ↦ (canonicalFreeAssignmentEquiv D (Rep k)).symm).trans
    ((Equiv.sigmaEquivProd _ _).trans (canonicalAssignmentRecordedFreeEquiv D))

private theorem recordedFibreEquiv_val (k : Key) (a : CanonicalAssignmentFibre D (Rep k)) :
    recordedFibreEquiv D ⟨k, a⟩ = a.val := by
  change canonicalAssignmentRecordedFreeEquiv D (k, (canonicalFreeAssignmentEquiv D (Rep k)).symm a) = a.val
  rw [canonicalAssignmentRecordedFreeEquiv_apply]
  exact congrArg Subtype.val ((canonicalFreeAssignmentEquiv D (Rep k)).apply_symm_apply a)

set_option maxHeartbeats 1300000 in
/-- Keep the unit canonical multiplicities while replacing the two
permutations by recorded anchors, physical pairing and original names.
The distinguished original name is then indexed by its incoming anchor. -/
theorem sum_canonicalPermutations_pairing_names
    {M : Type*} [AddCommMonoid M] (f : P → P → Free → M) :
    (∑ τ : P, ∑ σ : P, ∑ i : Free, f τ σ i) =
      ∑ k : Key, ∑ m : Key,
        let τ := Rep k
        let σ := Rep m
        let L := CanonicalAvailableAnchors D τ
        let R := CanonicalAvailableAnchors D σ
        ∑ π : L ≃ R, ∑ j : L, ∑ n : Free ≃ L,
          let ac := (canonicalFreeAssignmentPairNames D τ σ).symm (π, n)
          f ac.1.val ac.2.val (n.symm j) := by
  let g (τ σ : P) := ∑ i : Free, f τ σ i
  let E := recordedFibreEquiv D
  have hKeys : (∑ τ : P, ∑ σ : P, g τ σ) =
      ∑ k : Key, ∑ a : CanonicalAssignmentFibre D (Rep k),
        ∑ m : Key, ∑ c : CanonicalAssignmentFibre D (Rep m), g a.val c.val := by
    rw [← E.sum_comp (fun τ ↦ ∑ σ : P, g τ σ), Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro a _
    rw [recordedFibreEquiv_val]
    rw [← E.sum_comp (g a.val), Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun c _ ↦
      congrArg (g a.val) (recordedFibreEquiv_val D m c)
  change (∑ τ : P, ∑ σ : P, g τ σ) = _
  rw [hKeys]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  let τ := Rep k
  let σ := Rep m
  let L := CanonicalAvailableAnchors D τ
  let R := CanonicalAvailableAnchors D σ
  let pair := canonicalFreeAssignmentPairNames D τ σ
  calc
    (∑ a : CanonicalAssignmentFibre D τ, ∑ c : CanonicalAssignmentFibre D σ, g a.val c.val) =
        ∑ ac : CanonicalAssignmentFibre D τ × CanonicalAssignmentFibre D σ, g ac.1.val ac.2.val :=
      (Fintype.sum_prod_type' _).symm
    _ = ∑ pn : (L ≃ R) × (Free ≃ L), g (pair.symm pn).1.val (pair.symm pn).2.val :=
      (pair.symm.sum_comp (fun ac ↦ g ac.1.val ac.2.val)).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro π _
      calc
        _ = ∑ n : Free ≃ L, ∑ j : L, f (pair.symm (π, n)).1.val (pair.symm (π, n)).2.val (n.symm j) :=
          Finset.sum_congr rfl fun n _ ↦
            (n.symm.sum_comp (f (pair.symm (π, n)).1.val (pair.symm (π, n)).2.val)).symm
        _ = _ := Finset.sum_comm


section Physical

variable (b : Box) (v : Interaction) (l : ℝ) {r : ℝ} (hr : 0 < r)
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : SubperiodSplitArm b)

local instance globalPairMeasureEquivMeasurableSpace {A B : Type} : MeasurableSpace (A ≃ B) := ⊤
local instance globalPairMeasureEquivMeasurableSingleton {A B : Type} :
    MeasurableSingletonClass (A ≃ B) := ⟨fun _ ↦ trivial⟩

local notation "Pos" => Torus b.side
local notation "Ω" => SubperiodRemainder b
local notation "Jb" => Fin b.particles
local notation "FrozenSets" => Finset.powerset (Finset.univ : Finset Jb)
local notation "labelLaw" => canonicalSubperiodTerminalAssignmentUnaryDeletion v l hr radius regularity
  clearance anchorCap visitorCap baseline fill

/-- The terminal unary measure at fixed pairing samples independent
uniform names after the physical deletion. -/
def canonicalSubperiodPairTerminalHomeOrbitMeasure (F : Finset Jb) (s : RemainingArm F → Bool)
    (τ σ : Equiv.Perm Jb) (π : CanonicalAvailableAnchors (subperiodSplitRecordedMarkSet b F s) τ ≃
      CanonicalAvailableAnchors (subperiodSplitRecordedMarkSet b F s) σ)
    (q : ℝ) {m : ℕ} (site : Fin 3 → Fin m) (width denom : ℝ) (Q : Set Pos) : Measure Ω :=
  let D := subperiodSplitRecordedMarkSet b F s
  let n₀ := canonicalRepresentativeFreeAnchors D τ
  let c := (Fintype.card (CanonicalFreeMarks D ≃ CanonicalAvailableAnchors D τ) : ℝ≥0∞)⁻¹
  let ν := canonicalSubperiodFixedPairEndpointLaw b F τ σ s v l hr radius regularity clearance
    anchorCap visitorCap baseline fill q π n₀
  ∑ j : CanonicalAvailableAnchors D τ,
    let w := canonicalSubperiodPairTerminalUnaryWeight b F s τ σ v hr radius regularity clearance
      anchorCap visitorCap baseline fill π n₀ j site width denom Q
    let erase := fun p ↦ canonicalSubperiodPairNamedErase b F s τ σ π p.1 j p.2
    (((c • Measure.count).prod (ν.withDensity w)).map erase)

set_option maxHeartbeats 1400000 in
private theorem pairTerminalHomeOrbitMeasure_scale_eq
    (F : Finset Jb) (s : RemainingArm F → Bool) (τ σ : Equiv.Perm Jb)
    (π : CanonicalAvailableAnchors (subperiodSplitRecordedMarkSet b F s) τ ≃
      CanonicalAvailableAnchors (subperiodSplitRecordedMarkSet b F s) σ)
    (hl : 0 < l) (q : ℝ) {m : ℕ} (site : Fin 3 → Fin m) (width : ℝ) {denom : ℝ}
    (hDenom : 0 < denom) (Q : Set Pos) :
    let D := subperiodSplitRecordedMarkSet b F s
    (Fintype.card (CanonicalFreeMarks D ≃ CanonicalAvailableAnchors D τ) : ℝ≥0∞) •
      canonicalSubperiodPairTerminalHomeOrbitMeasure b v l hr radius regularity clearance anchorCap
        visitorCap baseline fill F s τ σ π q site width denom Q =
      ∑ j : CanonicalAvailableAnchors D τ, ∑ n : CanonicalFreeMarks D ≃ CanonicalAvailableAnchors D τ,
        let t := canonicalSubperiodPairNamedTag b F s τ σ π n j
        let a := canonicalSubperiodPairNamedAssignment b F s τ σ π n j
        (labelLaw t a q width Q {y | a ∈ subperiodTerminalSiteRetention site t y} (ENNReal.ofReal denom)⁻¹).map
          (Sigma.mk t) := by
  intro D
  let n₀ := canonicalRepresentativeFreeAnchors D τ
  have : Nonempty (CanonicalFreeMarks D ≃ CanonicalAvailableAnchors D τ) := ⟨n₀⟩
  have hCard : 0 < Fintype.card (CanonicalFreeMarks D ≃ CanonicalAvailableAnchors D τ) := Fintype.card_pos
  have h₀ : (Fintype.card (CanonicalFreeMarks D ≃ CanonicalAvailableAnchors D τ) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast hCard.ne'
  unfold canonicalSubperiodPairTerminalHomeOrbitMeasure
  dsimp only
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [canonicalSubperiodPairTerminalUnaryMeasure_uniform b F s τ σ v l hr radius regularity clearance
    anchorCap visitorCap baseline fill hl q π n₀ j site width hDenom Q]
  dsimp only
  rw [smul_smul, ENNReal.mul_inv_cancel h₀ (by simp), one_smul]


set_option maxHeartbeats 1800000 in
private theorem terminalPairOrbit_reindex_fixedRecord
    (F : FrozenSets) (s : RemainingArm F.val → Bool) (hl : 0 < l) (q : ℝ)
    {m : ℕ} (site : Fin 3 → Fin m) (width : ℝ) {denom : ℝ} (hDenom : 0 < denom) (Q : Set Pos) :
    let D := subperiodSplitRecordedMarkSet b F.val s
    (∑ τ : Equiv.Perm Jb, ∑ σ : Equiv.Perm Jb, ∑ i : CanonicalFreeMarks D,
      let p : SubperiodRootFreeAssignment b := ⟨F, s, τ, σ⟩
      let t := subperiodRootFreeAssignment_tag b p i
      let a := subperiodRootFreeAssignment_assign b p i
      (labelLaw t a q width Q {y | a ∈ subperiodTerminalSiteRetention site t y} (ENNReal.ofReal denom)⁻¹).map
        (Sigma.mk t)) =
    ∑ k : CanonicalRecordedAnchors D, ∑ m : CanonicalRecordedAnchors D,
      let τ := canonicalRecordedAnchorRepresentative D k
      let σ := canonicalRecordedAnchorRepresentative D m
      ∑ π : CanonicalAvailableAnchors D τ ≃ CanonicalAvailableAnchors D σ,
        (Fintype.card (CanonicalFreeMarks D ≃ CanonicalAvailableAnchors D τ) : ℝ≥0∞) •
          canonicalSubperiodPairTerminalHomeOrbitMeasure b v l hr radius regularity clearance anchorCap
            visitorCap baseline fill F.val s τ σ π q site width denom Q := by
  intro D
  let f (τ σ : Equiv.Perm Jb) (i : CanonicalFreeMarks D) :=
    let p : SubperiodRootFreeAssignment b := ⟨F, s, τ, σ⟩
    let t := subperiodRootFreeAssignment_tag b p i
    let a := subperiodRootFreeAssignment_assign b p i
    (labelLaw t a q width Q {y | a ∈ subperiodTerminalSiteRetention site t y} (ENNReal.ofReal denom)⁻¹).map
      (Sigma.mk t)
  change (∑ τ : Equiv.Perm Jb, ∑ σ : Equiv.Perm Jb, ∑ i : CanonicalFreeMarks D, f τ σ i) = _
  rw [sum_canonicalPermutations_pairing_names D f]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro π _
  exact (pairTerminalHomeOrbitMeasure_scale_eq b v l hr radius regularity clearance anchorCap visitorCap
    baseline fill F.val s (canonicalRecordedAnchorRepresentative D k) (canonicalRecordedAnchorRepresentative D m)
    π hl q site width hDenom Q).symm

set_option maxHeartbeats 2000000 in
/-- The actual globally normalized terminal unary measure can be produced
by first sampling the physical pairing, then a physical endpoint label,
and assigning the original names independently after deletion. -/
theorem canonicalSubperiodTerminalUnaryRemainderMeasure_eq_pairOrbitSum
    (hl : 0 < l) (T : Temperature) {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1)
    {m : ℕ} (site : Fin 3 → Fin m) (width : ℝ) {α : ℝ} (hα : 0 < α)
    (Q : Set Pos) (hQ : 0 < (volume : Measure Pos).real Q) :
    let normalization := (ENNReal.ofReal (interactionPartitionFunction b v T))⁻¹ *
      (b.particles.factorial : ℝ≥0∞)⁻¹ * (b.particles.factorial : ℝ≥0∞)⁻¹
    canonicalSubperiodTerminalUnaryRemainderMeasure v l hr radius regularity clearance anchorCap
      visitorCap baseline fill T (subperiodTerminalSiteRetention site) q width α Q =
    normalization • ∑ F : FrozenSets, ∑ s : RemainingArm F.val → Bool,
      let D := subperiodSplitRecordedMarkSet b F.val s
      ∑ k : CanonicalRecordedAnchors D, ∑ m : CanonicalRecordedAnchors D,
        let τ := canonicalRecordedAnchorRepresentative D k
        let σ := canonicalRecordedAnchorRepresentative D m
        ∑ π : CanonicalAvailableAnchors D τ ≃ CanonicalAvailableAnchors D σ,
          (Fintype.card (CanonicalFreeMarks D ≃ CanonicalAvailableAnchors D τ) : ℝ≥0∞) •
            canonicalSubperiodPairTerminalHomeOrbitMeasure b v l hr radius regularity clearance anchorCap
              visitorCap baseline fill F.val s τ σ π q site width (α * (volume : Measure Pos).real Q) Q := by
  intro normalization
  rw [canonicalSubperiodTerminalUnaryRemainderMeasure_eq_rootFreeSum b v l hr radius regularity clearance
    anchorCap visitorCap baseline fill hl T (subperiodTerminalSiteRetention site)
    (measurableSet_mem_subperiodTerminalSiteRetention site) hq hq₁ width hα Q hQ]
  dsimp only
  congr 1
  let f (p : SubperiodRootFreeAssignment b) :=
    ∑ i : SubperiodRootFreeLabel b p,
      let t := subperiodRootFreeAssignment_tag b p i
      let a := subperiodRootFreeAssignment_assign b p i
      (labelLaw t a q width Q {y | a ∈ subperiodTerminalSiteRetention site t y}
        (ENNReal.ofReal (α * (volume : Measure Pos).real Q))⁻¹).map (Sigma.mk t)
  change (∑ p, f p) = _
  rw [show (∑ p, f p) = ∑ F : FrozenSets, ∑ ss : (Σ _ : RemainingArm F.val → Bool, Equiv.Perm Jb × Equiv.Perm Jb),
      f ⟨F, ss⟩ from Fintype.sum_sigma f]
  apply Finset.sum_congr rfl
  intro F _
  rw [Fintype.sum_sigma (fun ss : (Σ _ : RemainingArm F.val → Bool, Equiv.Perm Jb × Equiv.Perm Jb) ↦ f ⟨F, ss⟩)]
  apply Finset.sum_congr rfl
  intro s _
  rw [Fintype.sum_prod_type]
  exact terminalPairOrbit_reindex_fixedRecord b v l hr radius regularity clearance anchorCap visitorCap
    baseline fill F s hl q site width (mul_pos hα hQ) Q

end Physical

end
end BoseEinstein
