import BoseEinstein.MarkedSegmentWholePeriodExtraction

/-! # Preserving ordered exterior components during relinking -/

namespace BoseEinstein.MarkedSegment

open Set

variable {ι : Type*}

private theorem wholePeriodHalfStep_eq_of_exterior (σ incoming outgoing : Equiv.Perm ι)
    (k : ℕ) {active : Set ι} (hIn : ∀ x ∉ active, incoming x = x) (hOut : ∀ x ∉ active, outgoing x = x)
    {p : Bool × ι} (hp : p ∈ wholePeriodExteriorSlots σ k active) :
    wholePeriodHalfStep σ incoming outgoing p = wholePeriodHalfStep σ (Equiv.refl ι) (Equiv.refl ι) p := by
  have hEdge := relinkedWholePeriodEdge_eq_of_exterior σ incoming outgoing k hIn hOut hp
  have h := relinkedWholePeriodEdge_eq_halfStep σ incoming outgoing p
  rw [hEdge] at h
  exact h

/-- A consecutive exterior component has the same ordered cut vertices after relinking,
including its final vertex. -/
theorem relinkedWholePeriodExterior_iterate_eq (σ incoming outgoing : Equiv.Perm ι)
    (k : ℕ) {active : Set ι} (hIn : ∀ x ∉ active, incoming x = x) (hOut : ∀ x ∉ active, outgoing x = x)
    (start : Bool × ι) (length : ℕ)
    (hExterior : ∀ j < length,
      (wholePeriodHalfStep σ (Equiv.refl ι) (Equiv.refl ι))^[j] start ∈ wholePeriodExteriorSlots σ k active) :
    ∀ j ≤ length, (wholePeriodHalfStep σ incoming outgoing)^[j] start =
      (wholePeriodHalfStep σ (Equiv.refl ι) (Equiv.refl ι))^[j] start := by
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih =>
    have hLt : j < length := hj
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih hLt.le]
    exact wholePeriodHalfStep_eq_of_exterior σ incoming outgoing k hIn hOut (hExterior j hLt)

/-- An ordered exterior component keeps the whole trajectory of each elementary piece. -/
theorem relinkedWholePeriodExterior_component_paths {X : Type*} (γ : ι → ℝ → X) (β : ℝ)
    (σ incoming outgoing : Equiv.Perm ι) (k : ℕ) {active : Set ι}
    (hIn : ∀ x ∉ active, incoming x = x) (hOut : ∀ x ∉ active, outgoing x = x)
    (start : Bool × ι) (length : ℕ)
    (hExterior : ∀ j < length,
      (wholePeriodHalfStep σ (Equiv.refl ι) (Equiv.refl ι))^[j] start ∈ wholePeriodExteriorSlots σ k active) :
    ∀ j < length, relinkedWholePeriodHalfPath γ β outgoing ((wholePeriodHalfStep σ incoming outgoing)^[j] start) =
      wholePeriodPhysicalHalfPath γ β ((wholePeriodHalfStep σ (Equiv.refl ι) (Equiv.refl ι))^[j] start) := by
  intro j hj
  rw [relinkedWholePeriodExterior_iterate_eq σ incoming outgoing k hIn hOut start length hExterior j hj.le]
  let p := (wholePeriodHalfStep σ (Equiv.refl ι) (Equiv.refl ι))^[j] start
  have hEdge := relinkedWholePeriodEdge_eq_of_exterior σ incoming outgoing k hIn hOut (hExterior j hj)
  have hPath := relinkedWholePeriodHalfPath_eq γ β σ incoming outgoing p
  change relinkedWholePeriodEdge σ incoming outgoing p = originalWholePeriodEdge σ p at hEdge
  rw [hEdge] at hPath
  exact hPath

end BoseEinstein.MarkedSegment
