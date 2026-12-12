import BoseEinstein.OpenArmWholePeriodElementaryLaw
import BoseEinstein.MarkedSegmentWholePeriodExtraction

/-! # Volume coordinates for whole-period arm joints -/

namespace BoseEinstein

open MeasureTheory

noncomputable section

namespace MarkedSegment

variable {ι : Type*}

/-- A strict internal joint of the incoming or outgoing arm. The
outgoing side here is indexed chronologically from the central mark. -/
def wholePeriodArmJointAddress (σ : Equiv.Perm ι) (k : ℕ) (active : Set ι)
    (p : active × (Bool × Fin (halfPieces k - 1))) : Bool × ι :=
  wholePeriodPieceSlot σ k p.1.val
    (if p.2.1 then p.2.2.val + 1 else halfPieces k + p.2.2.val + 1)

private theorem eq_of_wholePeriodVertexAddress_eq {σ : Equiv.Perm ι} {k : ℕ} {mark : ι → Bool}
    {x y : ι} {n m : ℕ} (hx : Eligible σ (halfPieces k) mark x) (hy : Eligible σ (halfPieces k) mark y)
    (hn : n ≤ 2 * halfPieces k) (hm : m ≤ 2 * halfPieces k)
    (h : wholePeriodPieceSlot σ k x n = wholePeriodPieceSlot σ k y m) :
    x = y ∧ n = m := by
  have hPhase : n % 2 ≠ 0 ↔ m % 2 ≠ 0 := by
    have hDecide := Bool.eq_iff_iff.mp (congrArg Prod.fst h)
    change decide (n % 2 ≠ 0) = true ↔ decide (m % 2 ≠ 0) = true at hDecide
    exact ⟨fun hn ↦ of_decide_eq_true (hDecide.mp (decide_eq_true hn)),
      fun hm ↦ of_decide_eq_true (hDecide.mpr (decide_eq_true hm))⟩
  have hTag : n % 2 = m % 2 := by omega
  have hLabel := congrArg (fun p : Bool × ι ↦ p.2) h
  exact eq_of_wholeCut_eq hx hy hn hm (Prod.ext hTag hLabel)

theorem wholePeriodArmJointAddress_injective {σ : Equiv.Perm ι} {k : ℕ} {mark : ι → Bool}
    {active : Set ι} (hActive : ∀ x ∈ active, Eligible σ (halfPieces k) mark x) :
    Function.Injective (wholePeriodArmJointAddress σ k active) := by
  rintro ⟨x, c, i⟩ ⟨y, d, j⟩ h
  have hi := i.isLt
  have hj := j.isLt
  change wholePeriodPieceSlot σ k x.val (if c then i.val + 1 else halfPieces k + i.val + 1) =
    wholePeriodPieceSlot σ k y.val (if d then j.val + 1 else halfPieces k + j.val + 1) at h
  obtain ⟨hxy, hIndex⟩ := eq_of_wholePeriodVertexAddress_eq (hActive _ x.property) (hActive _ y.property)
    (by split <;> omega) (by split <;> omega) h
  have hLocal : c = d ∧ i.val = j.val := by
    cases c <;> cases d <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hIndex <;>
      constructor <;> first | rfl | omega
  exact Prod.ext (Subtype.ext hxy) (Prod.ext hLocal.1 (Fin.ext hLocal.2))

/-- The pins and central mark of an eligible arm remain in the exposed
complement when all eligible strict internal joints are integrated. -/
theorem wholePeriodBoundary_not_mem_armJointRange {σ : Equiv.Perm ι} {k : ℕ} {mark : ι → Bool}
    {active : Set ι} (hActive : ∀ x ∈ active, Eligible σ (halfPieces k) mark x)
    (x : active) {n : ℕ} (hBoundary : n = 0 ∨ n = halfPieces k ∨ n = 2 * halfPieces k) :
    wholePeriodPieceSlot σ k x.val n ∉ Set.range (wholePeriodArmJointAddress σ k active) := by
  rintro ⟨⟨y, c, i⟩, h⟩
  have hi := i.isLt
  change wholePeriodPieceSlot σ k y.val (if c then i.val + 1 else halfPieces k + i.val + 1) =
    wholePeriodPieceSlot σ k x.val n at h
  have hn : n ≤ 2 * halfPieces k := by rcases hBoundary with rfl | rfl | rfl <;> omega
  obtain ⟨_, hIndex⟩ := eq_of_wholePeriodVertexAddress_eq (hActive _ y.property) (hActive _ x.property)
    (by split <;> omega) hn h
  split at hIndex <;> omega

/-- All remaining vertices, including the anchors and the central marks. -/
def wholePeriodArmJointComplement (σ : Equiv.Perm ι) (k : ℕ) (active : Set ι) : Set (Bool × ι) :=
  (Set.range (wholePeriodArmJointAddress σ k active))ᶜ

/-- Every original endpoint vertex has exactly one place: an internal
arm joint or an endpoint in the complement. -/
def wholePeriodArmJointVertices {σ : Equiv.Perm ι} {k : ℕ} {mark : ι → Bool}
    {active : Set ι} (hActive : ∀ x ∈ active, Eligible σ (halfPieces k) mark x) :
    (active × (Bool × Fin (halfPieces k - 1))) ⊕ wholePeriodArmJointComplement σ k active ≃ Bool × ι := by
  classical
  exact ((Equiv.ofInjective _ (wholePeriodArmJointAddress_injective hActive)).sumCongr (Equiv.refl _)).trans
    (Equiv.Set.sumCompl _)

@[simp] theorem wholePeriodArmJointVertices_inl {σ : Equiv.Perm ι} {k : ℕ} {mark : ι → Bool} {active : Set ι}
    (hActive : ∀ x ∈ active, Eligible σ (halfPieces k) mark x)
    (p : active × (Bool × Fin (halfPieces k - 1))) :
    wholePeriodArmJointVertices hActive (.inl p) = wholePeriodArmJointAddress σ k active p := rfl

@[simp] theorem wholePeriodArmJointVertices_inr {σ : Equiv.Perm ι} {k : ℕ} {mark : ι → Bool} {active : Set ι}
    (hActive : ∀ x ∈ active, Eligible σ (halfPieces k) mark x)
    (p : wholePeriodArmJointComplement σ k active) : wholePeriodArmJointVertices hActive (.inr p) = p.val := rfl

end MarkedSegment

private def wholePeriodPhases (I : Type*) : I ⊕ I ≃ Bool × I where
  toFun := Sum.elim (fun i ↦ (false, i)) (fun i ↦ (true, i))
  invFun p := if p.1 then .inr p.2 else .inl p.2
  left_inv p := by cases p <;> rfl
  right_inv p := by rcases p with ⟨c, i⟩; cases c <;> rfl

/-- The phase-and-label vertex coordinates of the two original cut
configurations, absorbing the first assignment into phase zero. -/
def wholePeriodVertexEquiv (b : Box) (τ : Equiv.Perm (Fin b.particles)) :
    LabelledEndpoints b ≃ᵐ (Bool × Fin b.particles → Torus b.side) :=
  ((MeasurableEquiv.refl (Configuration b)).prodCongr (relabelConfiguration b τ)).trans
    (splitPi (wholePeriodPhases (Fin b.particles))).symm

theorem wholePeriodVertexEquiv_apply (b : Box) (τ : Equiv.Perm (Fin b.particles))
    (e : LabelledEndpoints b) : wholePeriodVertexEquiv b τ e = wholePeriodVertexPosition b τ e := by
  let E := splitPi (wholePeriodPhases (Fin b.particles)) (A := Torus b.side)
  apply E.injective
  change E (E.symm (e.1, relabelConfiguration b τ e.2)) = E (wholePeriodVertexPosition b τ e)
  rw [E.apply_symm_apply]
  apply Prod.ext <;> funext i
  · exact (splitPi_fst_apply (wholePeriodPhases (Fin b.particles)) (wholePeriodVertexPosition b τ e) i).symm
  · exact (splitPi_snd_apply (wholePeriodPhases (Fin b.particles)) (wholePeriodVertexPosition b τ e) i).symm

theorem measurePreserving_wholePeriodVertexEquiv (b : Box) (τ : Equiv.Perm (Fin b.particles)) :
    MeasurePreserving (wholePeriodVertexEquiv b τ) (EndpointVolume b)
      (Measure.pi fun _ : Bool × Fin b.particles ↦ (volume : Measure (Torus b.side))) := by
  have hSplit : MeasurePreserving (splitPi (wholePeriodPhases (Fin b.particles)))
      (Measure.pi fun _ : Bool × Fin b.particles ↦ (volume : Measure (Torus b.side)))
      (EndpointVolume b) := by
    simpa only [EndpointVolume, volume_pi] using
      measurePreserving_splitPi (volume : Measure (Torus b.side)) (wholePeriodPhases (Fin b.particles))
  exact (hSplit.symm (splitPi (wholePeriodPhases (Fin b.particles)))).comp
    ((MeasurePreserving.id _).prod (measurePreserving_relabelConfiguration b τ))

/-- Endpoint volume splits exactly into independent volumes on the
eligible arms' strict internal joints and all remaining vertices. -/
theorem measurePreserving_wholePeriodArmJointVolumes (b : Box) (τ σ : Equiv.Perm (Fin b.particles))
    {k : ℕ} {mark : Fin b.particles → Bool} {active : Set (Fin b.particles)}
    [Fintype active] [Fintype (MarkedSegment.wholePeriodArmJointComplement (τ.symm * σ) k active)]
    (hActive : ∀ x ∈ active, MarkedSegment.Eligible (τ.symm * σ) (MarkedSegment.halfPieces k) mark x) :
    MeasurePreserving (splitPi (MarkedSegment.wholePeriodArmJointVertices hActive) ∘ wholePeriodVertexEquiv b τ)
      (EndpointVolume b)
      ((Measure.pi fun _ : active × (Bool × Fin (MarkedSegment.halfPieces k - 1)) ↦
        (volume : Measure (Torus b.side))).prod
        (Measure.pi fun _ : MarkedSegment.wholePeriodArmJointComplement (τ.symm * σ) k active ↦
          (volume : Measure (Torus b.side)))) := by
  classical
  exact (measurePreserving_splitPi (volume : Measure (Torus b.side))
    (MarkedSegment.wholePeriodArmJointVertices hActive)).comp (measurePreserving_wholePeriodVertexEquiv b τ)

end
end BoseEinstein
