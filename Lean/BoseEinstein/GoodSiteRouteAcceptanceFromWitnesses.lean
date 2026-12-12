import BoseEinstein.GoodSiteRouteEnvironmentMoment
import BoseEinstein.GoodSiteWitnessSparsityHierarchy

/-! # Acceptance from the balanced fine-site badness estimate -/

namespace BoseEinstein.GoodSiteRouting

open GoodSiteWitness MeasureTheory
open scoped ENNReal
open private cast_child_value from BoseEinstein.GoodSiteWitnessSparsityHierarchy

noncomputable section

private theorem recursiveBad_cast {b l l' : ℕ} (h : l = l')
    (f : (j : ℕ) → Child (b ^ j) → Prop) (d : ℕ) (v : Child (b ^ l)) :
    recursiveBad f d l' (Equiv.cast (congrArg (fun j ↦ Child (b ^ j)) h) v) ↔ recursiveBad f d l v := by
  subst l'
  rfl

/-- The joint coarse-level hypothesis of route acceptance follows from a
balanced witness forest rooted at the prescribed separated coarse cubes. -/
theorem measure_recursiveBad_coarse_le_of_balanced {Ω : Type*} [MeasurableSpace Ω] {b : ℕ}
    (hb : 0 < b) (μ : Measure Ω) [IsProbabilityMeasure μ] (H J : ℕ)
    (bad : Ω → GoodSiteWitness.Position → Prop) (p : ℝ≥0∞) {R ν : ℝ}
    (hR : R ≤ (b : ℝ) ^ J) (hν : 0 ≤ ν) (hνb : (b : ℝ) ^ ν = 2)
    (hBad : ∀ S : Finset GoodSiteWitness.Position, BalancedPeriodicSites (b ^ H) (b ^ J) R ν S →
      μ {ω | ∀ v ∈ S, bad ω v} ≤ p ^ S.card)
    (T : Finset (Child (b ^ H)))
    (hSep : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → ¬ PeriodicNear 30 u v) :
    μ {ω | ∀ u ∈ T, recursiveBad (fun _ v ↦ bad ω (fun i ↦ (v i).val)) J H u} ≤
      (((b : ℝ≥0∞) ^ 6) * p) ^ (2 ^ J * T.card) := by
  classical
  by_cases hT : T.Nonempty
  · have : Nonempty ↥T := hT.to_subtype
    let P : Placement ↥T b (b ^ H) J J :=
      ⟨⟨Subtype.val, Subtype.val_injective⟩, fun _ _ ↦ ⟨0, by simp⟩⟩
    have hl : H = H + (J - J) := by simp
    let e := Equiv.cast (congrArg (fun j ↦ Child (b ^ j)) hl)
    have hLattice (u : T) : P.latticeBlock u = e u.val := by
      funext i
      apply Fin.ext
      change (u.val i).val * b ^ (J - J) + 0 = (e u.val i).val
      have hh : (e u.val i).val = (u.val i).val := cast_child_value (congrArg (fun j ↦ b ^ j) hl) u.val i
      simp [hh]
    have hEvent : {ω | ∀ u : T, recursiveBad (fun _ v ↦ bad ω (fun i ↦ (v i).val)) J (H + (J - J))
        (P.latticeBlock u)} = {ω | ∀ u ∈ T, recursiveBad (fun _ v ↦ bad ω (fun i ↦ (v i).val)) J H u} := by
      ext ω
      simp only [Set.mem_ofPred_eq, hLattice]
      constructor
      · exact fun h u hu ↦ (recursiveBad_cast hl _ J u).1 (h ⟨u, hu⟩)
      · exact fun h u ↦ (recursiveBad_cast hl _ J u.val).2 (h u.val u.property)
    rw [← hEvent]
    simpa only [Fintype.card_coe] using P.measure_forall_recursiveBad_le hb (le_rfl : J ≤ J)
      (fun u v hne ↦ hSep u.val u.property v.val v.property (fun h ↦ hne (Subtype.ext h)))
      hR hν hνb μ bad p hBad
  · rw [Finset.not_nonempty_iff_eq_empty.mp hT]
    simp

/-- One balanced fine-site estimate supplies both joint inputs to the
uniform rejection bound. -/
theorem routeEnvironmentAcceptance_mass_ge_of_balanced {Ω : Type*} [MeasurableSpace Ω] {b : ℕ}
    (hb : 4 ≤ b) (μ : Measure Ω) [IsProbabilityMeasure μ] (H J : ℕ)
    (bad : Ω → GoodSiteWitness.Position → Prop) (hMeas : ∀ v, MeasurableSet {ω | bad ω v})
    (x y : ℕ → Child b) (p : ℝ≥0∞) {R ν : ℝ}
    (hR : R ≤ (b : ℝ) ^ J) (hν : 0 ≤ ν) (hνb : (b : ℝ) ^ ν = 2)
    (hBad : ∀ S : Finset GoodSiteWitness.Position, BalancedPeriodicSites (b ^ H) (b ^ J) R ν S →
      μ {ω | ∀ v ∈ S, bad ω v} ≤ p ^ S.card) :
    let p' := (b : ℝ≥0∞) ^ 6 * p
    let leaf (ω : Ω) (l : ℕ) (v : Child (b ^ l)) := bad ω (fun i ↦ (v i).val)
    p' < 1 → (b : ℝ≥0∞) ^ 6 * p' ^ (1 / (61 ^ 3 : ℝ)) < 1 →
    1 - rejectionBound b p'.toReal ≤
      μ.real {ω | Accepted (H + J) (recursivelyGood (H + J) (leaf ω))
        (routeObstacle (recursivelyGood (H + J) (leaf ω))) x y} := by
  intro p' leaf hp hq
  apply routeEnvironmentAcceptance_mass_ge hb x y μ H J leaf (fun _ _ ↦ hMeas _) hp hq
  · intro j hj l hl v
    have hl' : l = H + (J - j) := by omega
    subst l
    exact measure_recursiveBad_le_of_balanced (Nat.zero_lt_of_lt hb) hj.le v hR hν hνb μ bad p hBad
  · exact measure_recursiveBad_coarse_le_of_balanced (Nat.zero_lt_of_lt hb) μ H J bad p hR hν hνb hBad

end
end BoseEinstein.GoodSiteRouting
