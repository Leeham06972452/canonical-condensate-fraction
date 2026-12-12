import BoseEinstein.LabelledHeat

/-!
# Restricting paths to a set of particle labels

Deleting labels decreases the pair energy and relaxes the hard-sphere
survival condition. This gives the comparison of path weights used when
the interactions incident to a distinguished cycle are discarded.
-/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

/-- A different particle sector of the same position torus. -/
abbrev Box.withParticles (b : Box) (k : ℕ) : Box :=
  ⟨k, b.side⟩

/-- The positions carried by the retained labels. -/
def restrictConfiguration (b : Box) {k : ℕ} (a : Fin k → Fin b.particles)
    (X : Configuration b) : Configuration (b.withParticles k) :=
  X ∘ a

/-- Delete the other labelled trajectories at all times. -/
def restrictConfigurationPath (b : Box) {k : ℕ} (a : Fin k → Fin b.particles)
    (ω : ConfigurationPath b.particles b.side) : ConfigurationPath k b.side :=
  (⟨restrictConfiguration b a, continuous_pi (fun i ↦ continuous_apply (a i))⟩ :
    C(Configuration b, Configuration (b.withParticles k))).comp ω

@[simp] theorem restrictConfigurationPath_apply (b : Box) {k : ℕ} (a : Fin k → Fin b.particles)
    (ω : ConfigurationPath b.particles b.side) (s : Time) :
    restrictConfigurationPath b a ω s = restrictConfiguration b a (ω s) := rfl

theorem continuous_restrictConfigurationPath (b : Box) {k : ℕ} (a : Fin k → Fin b.particles) :
    Continuous (restrictConfigurationPath b a) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  apply continuous_pi
  intro i
  exact (continuous_apply (a i)).comp (continuous_fst.eval continuous_snd)

theorem pairEnergy_restrict_le (b : Box) (w : BoundedRepulsion) {k : ℕ}
    (a : Fin k ↪ Fin b.particles) (X : Configuration b) :
    (Interaction.bounded w).pairEnergy (b.withParticles k) (restrictConfiguration b a X) ≤
      (Interaction.bounded w).pairEnergy b X := by
  classical
  apply le_of_mul_le_mul_left _ (by norm_num : 0 < (2 : ℝ))
  rw [twice_boundedPairEnergy, twice_boundedPairEnergy]
  let F (p : Fin b.particles × Fin b.particles) : ℝ :=
    if p.1 ≠ p.2 then w.periodize b.side (X p.1 - X p.2) else 0
  let A : (Fin k × Fin k) ↪ (Fin b.particles × Fin b.particles) :=
    ⟨fun p ↦ (a p.1, a p.2), fun p q h ↦
      Prod.ext (a.injective (congrArg Prod.fst h)) (a.injective (congrArg Prod.snd h))⟩
  let f (p : Fin k × Fin k) : ℝ :=
    if p.1 ≠ p.2 then w.periodize b.side (restrictConfiguration b a X p.1 -
      restrictConfiguration b a X p.2) else 0
  change (∑ i : Fin k, ∑ j : Fin k, f (i, j)) ≤ ∑ i, ∑ j, F (i, j)
  rw [← Fintype.sum_prod_type f, ← Fintype.sum_prod_type F]
  have hF (p : Fin k × Fin k) : f p = F (A p) := by
    change (if p.1 ≠ p.2 then w.periodize b.side (X (a p.1) - X (a p.2)) else 0) =
      (if a p.1 ≠ a p.2 then w.periodize b.side (X (a p.1) - X (a p.2)) else 0)
    exact if_congr a.injective.ne_iff.symm rfl rfl
  simp_rw [hF]
  rw [← Finset.sum_map]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun p _ _ ↦ by
    unfold F
    split
    · exact w.periodize_nonneg _ _
    · exact le_rfl)

private theorem integrable_pathPairEnergy (b : Box) (w : BoundedRepulsion)
    (ω : ConfigurationPath b.particles b.side) :
    Integrable (fun s : Time ↦ (Interaction.bounded w).pairEnergy b (ω s)) := by
  obtain ⟨C, _, hC⟩ := (Interaction.bounded w).pairEnergy_bounded b
  have hm := ((Interaction.bounded w).measurable_pairEnergy b).comp ω.continuous.measurable
  exact (integrable_const C).mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall (fun s ↦ by
    rw [Real.norm_of_nonneg ((Interaction.bounded w).pairEnergy_nonneg b _)]
    exact hC _))

/-- Dropping all interactions involving deleted labels increases the path weight. -/
theorem interactionPathWeight_le_restrict (b : Box) (v : Interaction) {t : ℝ} (ht : 0 ≤ t)
    {k : ℕ} (a : Fin k ↪ Fin b.particles) (ω : ConfigurationPath b.particles b.side) :
    interactionPathWeight b v t ω ≤
      interactionPathWeight (b.withParticles k) v t (restrictConfigurationPath b a ω) := by
  cases v with
  | bounded w =>
    apply ENNReal.ofReal_le_ofReal
    simp only [softPathWeight]
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr ht)
    exact integral_mono (integrable_pathPairEnergy (b.withParticles k) w (restrictConfigurationPath b a ω))
      (integrable_pathPairEnergy b w ω) (fun s ↦ pairEnergy_restrict_le b w a (ω s))
  | hardSphere a₀ =>
    classical
    change (staysAllowed b.particles b.side a₀.val).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ≤
      (staysAllowed k b.side a₀.val).indicator (fun _ ↦ (1 : ℝ≥0∞)) (restrictConfigurationPath b a ω)
    by_cases hw : ω ∈ staysAllowed b.particles b.side a₀.val
    · have h : restrictConfigurationPath b a ω ∈ staysAllowed k b.side a₀.val := by
        intro P hP
        obtain ⟨s, rfl⟩ := hP
        have hω : ω s ∈ hardSphereDomain b a₀.val := by
          rw [← HardSphereCompatibility.allowed_eq b a₀]
          exact hw ⟨s, rfl⟩
        change restrictConfigurationPath b a ω s ∈ OAI.HardSphere.allowed
          (b.withParticles k).particles (b.withParticles k).side a₀.val
        rw [HardSphereCompatibility.allowed_eq (b.withParticles k) a₀]
        exact (mem_hardSphereDomain_iff_ne (b.withParticles k) a₀.val (restrictConfiguration b a (ω s))).mpr
          (fun i j hne ↦ (mem_hardSphereDomain_iff_ne b a₀.val (ω s)).mp hω
            (a i) (a j) (a.injective.ne hne))
      rw [Set.indicator_of_mem hw, Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem hw]
      exact zero_le

end
end BoseEinstein
