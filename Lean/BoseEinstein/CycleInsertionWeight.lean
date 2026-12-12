import BoseEinstein.PathRestriction
import BoseEinstein.ConfinementGeometry

/-!
# Adding back a separated set of labelled paths

When the removed paths avoid all other paths at the same phase,
none of their pair terms changes the bath weight. The restriction
of the full path measure to this event therefore retains exactly
the bath interaction weight.
-/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

/-- The configurations in which pairs incident to removed labels are separated. -/
def avoidedContacts (b : Box) (v : Interaction) {k : ℕ} (a : Fin k ↪ Fin b.particles) :
    Set (Configuration b) := by
  classical
  exact ⋂ i : Fin b.particles, ⋂ j : Fin b.particles,
    if i ≠ j ∧ (i ∉ range a ∨ j ∉ range a) then
      (fun X : Configuration b ↦ torusDistance b.side (X i) (X j)) ⁻¹' Ioi (confinementRange v)
    else univ

theorem mem_avoidedContacts (b : Box) (v : Interaction) {k : ℕ} (a : Fin k ↪ Fin b.particles)
    (X : Configuration b) :
    X ∈ avoidedContacts b v a ↔
      ∀ i j : Fin b.particles, i ≠ j → (i ∉ range a ∨ j ∉ range a) →
        confinementRange v < torusDistance b.side (X i) (X j) := by
  classical
  simp only [avoidedContacts, mem_iInter]
  constructor
  · intro h i j hij hr
    have hp : i ≠ j ∧ (i ∉ range a ∨ j ∉ range a) := ⟨hij, hr⟩
    simpa only [ite_eq_left hp, mem_preimage, mem_Ioi] using h i j
  · intro h i j
    by_cases hp : i ≠ j ∧ (i ∉ range a ∨ j ∉ range a)
    · simpa only [ite_eq_left hp, mem_preimage, mem_Ioi] using h i j hp.1 hp.2
    · simp only [ite_eq_right hp, mem_univ]

theorem isOpen_avoidedContacts (b : Box) (v : Interaction) {k : ℕ} (a : Fin k ↪ Fin b.particles) :
    IsOpen (avoidedContacts b v a) := by
  classical
  unfold avoidedContacts
  refine isOpen_iInter_of_finite (fun i ↦ isOpen_iInter_of_finite (fun j ↦ ?_))
  by_cases hp : i ≠ j ∧ (i ∉ range a ∨ j ∉ range a)
  · rw [ite_eq_left hp]
    have hpair : Continuous (fun X : Configuration b ↦ (X i, X j)) :=
      (continuous_apply i).prodMk (continuous_apply j)
    exact isOpen_Ioi.preimage ((continuous_torusDistance b.side).comp hpair)
  · rw [ite_eq_right hp]
    exact isOpen_univ

/-- The entire path has separated contacts involving removed labels. -/
def avoidsRemovedPaths (b : Box) (v : Interaction) {k : ℕ} (a : Fin k ↪ Fin b.particles) :
    Set (ConfigurationPath b.particles b.side) :=
  {ω | range ω ⊆ avoidedContacts b v a}

theorem measurableSet_avoidsRemovedPaths (b : Box) (v : Interaction) {k : ℕ} (a : Fin k ↪ Fin b.particles) :
    MeasurableSet (avoidsRemovedPaths b v a) :=
  (ContinuousMap.isOpen_setOfPred_range_subset (isOpen_avoidedContacts b v a)).measurableSet

private theorem pairEnergy_restrict_eq_of_avoidedContacts (b : Box) (w : BoundedRepulsion)
    {k : ℕ} (a : Fin k ↪ Fin b.particles) (X : Configuration b)
    (hX : X ∈ avoidedContacts b (.bounded w) a) :
    (Interaction.bounded w).pairEnergy (b.withParticles k) (restrictConfiguration b a X) =
      (Interaction.bounded w).pairEnergy b X := by
  classical
  apply mul_left_cancel₀ (a := (2 : ℝ)) (by norm_num)
  rw [twice_boundedPairEnergy, twice_boundedPairEnergy]
  let F (p : Fin b.particles × Fin b.particles) : ℝ :=
    if p.1 ≠ p.2 then w.periodize b.side (X p.1 - X p.2) else 0
  let e : (Fin k × Fin k) ↪ (Fin b.particles × Fin b.particles) := a.prodMap a
  let G (p : Fin k × Fin k) : ℝ :=
    if p.1 ≠ p.2 then w.periodize b.side (X (a p.1) - X (a p.2)) else 0
  change (∑ i : Fin k, ∑ j : Fin k, G (i, j)) = ∑ i, ∑ j, F (i, j)
  rw [← Fintype.sum_prod_type G, ← Fintype.sum_prod_type F]
  have he (p : Fin k × Fin k) : G p = F (e p) := by
    change (if p.1 ≠ p.2 then w.periodize b.side (X (a p.1) - X (a p.2)) else 0) =
      (if a p.1 ≠ a p.2 then w.periodize b.side (X (a p.1) - X (a p.2)) else 0)
    exact if_congr a.injective.ne_iff.symm rfl rfl
  simp_rw [he]
  rw [← Finset.sum_map]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro p _ hp
  have hp' : p.1 ∉ range a ∨ p.2 ∉ range a := by
    by_contra h
    have h' : p.1 ∈ range a ∧ p.2 ∈ range a := by simpa only [not_or, not_not] using h
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := h'
    exact hp (Finset.mem_map.mpr ⟨(i, j), Finset.mem_univ _, Prod.ext hi hj⟩)
  by_cases hd : p.1 = p.2
  · exact ite_eq_right (not_not_intro hd)
  · exact (ite_eq_left hd).trans
      (boundedRepulsion_periodize_eq_zero_of_range_lt b.side w (X p.1) (X p.2) ((mem_avoidedContacts b (.bounded w) a X).mp hX p.1 p.2 hd hp'))

/-- On the avoidance event the full weight equals the bath weight. -/
theorem interactionPathWeight_eq_bath_of_avoids (b : Box) (v : Interaction) (t : ℝ)
    {k : ℕ} (a : Fin k ↪ Fin b.particles) (ω : ConfigurationPath b.particles b.side)
    (hω : ω ∈ avoidsRemovedPaths b v a) :
    interactionPathWeight b v t ω =
      interactionPathWeight (b.withParticles k) v t (restrictConfigurationPath b a ω) := by
  cases v with
  | bounded w =>
    have hE (s : Time) : (Interaction.bounded w).pairEnergy (b.withParticles k)
        (restrictConfigurationPath b a ω s) = (Interaction.bounded w).pairEnergy b (ω s) :=
      pairEnergy_restrict_eq_of_avoidedContacts b w a (ω s) (hω ⟨s, rfl⟩)
    change ENNReal.ofReal (softPathWeight b w t ω) =
      ENNReal.ofReal (softPathWeight (b.withParticles k) w t (restrictConfigurationPath b a ω))
    simp only [softPathWeight, hE]
  | hardSphere r =>
    classical
    let A := staysAllowed b.particles b.side r.val
    let B := staysAllowed k b.side r.val
    let ψ := restrictConfigurationPath b a ω
    have hA (s : Time) : ω s ∈ OAI.HardSphere.allowed b.particles b.side r.val ↔
        ψ s ∈ OAI.HardSphere.allowed k b.side r.val := by
      change ω s ∈ OAI.HardSphere.allowed b.particles b.side r.val ↔
        ψ s ∈ OAI.HardSphere.allowed (b.withParticles k).particles (b.withParticles k).side r.val
      rw [HardSphereCompatibility.allowed_eq b r, HardSphereCompatibility.allowed_eq (b.withParticles k) r]
      constructor
      · intro h
        exact (mem_hardSphereDomain_iff_ne (b.withParticles k) r.val (restrictConfiguration b a (ω s))).mpr
          (fun i j hne ↦ (mem_hardSphereDomain_iff_ne b r.val (ω s)).mp h (a i) (a j) (a.injective.ne hne))
      · intro h
        apply (mem_hardSphereDomain_iff_ne b r.val (ω s)).mpr
        intro i j hij
        by_cases hmem : i ∈ range a ∧ j ∈ range a
        · obtain ⟨⟨i', rfl⟩, ⟨j', rfl⟩⟩ := hmem
          exact (mem_hardSphereDomain_iff_ne (b.withParticles k) r.val
            (restrictConfiguration b a (ω s))).mp h i' j' (fun he ↦ hij (congrArg a he))
        · have hsep : ω s ∈ avoidedContacts b (.hardSphere r) a := hω ⟨s, rfl⟩
          exact (mem_avoidedContacts b (.hardSphere r) a (ω s)).mp hsep i j hij (not_and_or.mp hmem)
    have h : ω ∈ A ↔ ψ ∈ B := by
      simp only [A, B, staysAllowed, mem_ofPred_eq, range_subset_iff, hA]
    change A.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω = B.indicator (fun _ ↦ (1 : ℝ≥0∞)) ψ
    simp only [Set.indicator, h]

/-- Restricting to separated insertions gives a lower bound on the original weight. -/
theorem indicator_bathWeight_le_interactionPathWeight (b : Box) (v : Interaction) (t : ℝ)
    {k : ℕ} (a : Fin k ↪ Fin b.particles) (ω : ConfigurationPath b.particles b.side) :
    (avoidsRemovedPaths b v a).indicator
      (fun ω' ↦ interactionPathWeight (b.withParticles k) v t (restrictConfigurationPath b a ω')) ω ≤
      interactionPathWeight b v t ω := by
  classical
  by_cases hω : ω ∈ avoidsRemovedPaths b v a
  · rw [Set.indicator_of_mem hω, interactionPathWeight_eq_bath_of_avoids b v t a ω hω]
  · rw [Set.indicator_of_notMem hω]
    exact zero_le

end
end BoseEinstein
