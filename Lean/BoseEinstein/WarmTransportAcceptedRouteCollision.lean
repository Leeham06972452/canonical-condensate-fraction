import BoseEinstein.DeletionTransportStratumSiteSampler
import BoseEinstein.GoodSiteRouteAcceptedMixture
import BoseEinstein.DeletionTransportTorusEncounterCounts

/-! # Noninitial label collisions for two accepted warm routes -/

namespace BoseEinstein

open GoodSiteRouting MeasureTheory Set
open scoped Classical ENNReal

noncomputable section

variable {J A : Type*} [Fintype J] [Fintype A] [DecidableEq J] [DecidableEq A]
  [MeasurableSpace A] [MeasurableSingletonClass A]

/-- Two route draws share a selected label other than the conditioned endpoint label. -/
def warmRouteLabelCollision (P Q : Finset J) (initial : J) : Set (J → A × A) :=
  {z | ((P.image (fun j ↦ (z j).1) ∩ Q.image (fun j ↦ (z j).2)).erase (z initial).1).Nonempty}

/-- At fixed paths, a shared noninitial label must be a match at one of the
shared noninitial sites. The union bound pays one atom bound per such site. -/
theorem warmRouteLabelCollision_real_le
    (μ ν : J → Measure A) [∀ j, IsProbabilityMeasure (μ j)] [∀ j, IsProbabilityMeasure (ν j)]
    (P Q : Finset J) (initial : J) (hInit : initial ∈ P) (home : A → J)
    (hLeft : ∀ j ∈ P, ∀ᵐ a ∂μ j, home a = j)
    (hRight : ∀ j ∈ Q, ∀ᵐ a ∂ν j, home a = j)
    {q : ℝ} (hq : 0 ≤ q) (hAtom : ∀ j ∈ (P ∩ Q).erase initial, ∀ a, (ν j).real {a} ≤ q) :
    (Measure.pi fun j ↦ (μ j).prod (ν j)).real (warmRouteLabelCollision P Q initial) ≤
      q * (((P ∩ Q).erase initial).card : ℝ) := by
  let ρ := Measure.pi fun j ↦ (μ j).prod (ν j)
  let D := (P ∩ Q).erase initial
  have hEq : warmRouteLabelCollision (A := A) P Q initial =ᵐ[ρ]
      ⋃ j ∈ D, deletionRouteLabelMatch j := by
    filter_upwards [ae_deletionRouteChoices_home μ ν P Q home hLeft hRight] with z hz
    apply propext
    change ((P.image (fun j ↦ (z j).1) ∩ Q.image (fun j ↦ (z j).2)).erase (z initial).1).Nonempty ↔
      z ∈ ⋃ j ∈ D, deletionRouteLabelMatch j
    rw [← Finset.card_pos,
      deletionNoninitialCommonLabels_card_eq_sharedMatches P Q initial _ _ home hz.1 hz.2 hInit,
      Finset.card_pos]
    simp only [Finset.Nonempty, Finset.mem_filter, mem_iUnion, deletionRouteLabelMatch, mem_ofPred_eq]
    exact ⟨fun ⟨j, hj, he⟩ ↦ ⟨j, hj, he⟩, fun ⟨j, hj, he⟩ ↦ ⟨j, hj, he⟩⟩
  rw [show (Measure.pi fun j ↦ (μ j).prod (ν j)) = ρ from rfl, measureReal_def,
    measure_congr hEq, ← measureReal_def]
  refine (measureReal_biUnion_finset_le D _).trans ?_
  calc
    (∑ j ∈ D, ρ.real (deletionRouteLabelMatch j)) ≤ ∑ _j ∈ D, q := by
      apply Finset.sum_le_sum
      intro j hj
      have hSingle := deletionRouteLabelMatches_joint_le μ ν {j} hq (by simpa using hAtom j hj)
      simpa [ρ] using hSingle
    _ = _ := by simp [D, mul_comm]

omit [Fintype J] [Fintype A] [MeasurableSingletonClass A] in
/-- Count the label-collision sites by the periodic radius-30 encounters. -/
theorem warmRouteSharedSites_card_le {base depth : ℕ}
    {Good : (j : ℕ) → Child (base ^ j) → Prop} {x y : ℕ → Child base}
    (p : GoodRoutePairState Good x y depth) (initial : Child (base ^ depth)) :
    (((p.1.val.val.support.toFinset ∩ p.2.val.val.support.toFinset).erase initial).card) ≤
      routePairEncounters 30 p := by
  let P := p.1.val.val.support.toFinset
  let Q := p.2.val.val.support.toFinset
  exact Finset.card_erase_le.trans (deletionCommonLabels_card_le_routeEncounterCount P Q id
    P Q (deletionTorusNearSites 30) (fun _ h ↦ h) (fun _ h ↦ h) (fun _ _ _ _ h ↦ h)
    (fun t ↦ (mem_deletionTorusNearSites 30 t t).mpr (fun i ↦ Or.inl (by simp))))

/-- Average over the independent draws from the exact accepted path sampler.
The bound is uniform in the hierarchy depth and in the separation of the endpoints. -/
theorem warmAcceptedRouteLabelCollision_real_le
    {base depth level : ℕ} {Good : (i : ℕ) → Child (base ^ i) → Prop}
    {O : (i : ℕ) → Child (base ^ i) → Option (Obstacle base)} {x y : ℕ → Child base}
    (hb : 4 ≤ base) (hj : level < depth) (hb30 : 30 < base)
    (hAccept : Accepted depth Good O x y)
    (hChild : ∀ j < depth, ∀ (v : Child (base ^ j)) (u : Child base),
      Good j v → Safe (O j v) u → Good (j + 1) (nextPoint base j (v, u)))
    (hContract : Real.exp 1 * (12279600 / (base : ℝ)) < 1)
    {κ : ℝ} (hκ : 0 < κ)
    (hSmall : κ * (379 * (base : ℝ) * 61 ^ 3) ≤ (319 * (10233 * (base : ℝ)))⁻¹)
    (rootSite : Child (base ^ (level + 1))) (home : A → Child (base ^ (level + 1)))
    (draw : Child (base ^ (level + 1)) → PMF A) {q : ℝ} (hq : 0 ≤ q) :
    let P := GoodRoutePath Good x y (level + 1)
    let sites := fun p : P ↦ p.val.val.support.toFinset
    let w := acceptedRouteMass hb hAccept hChild (level + 1)
    let ρ := Measure.pi fun j ↦ (draw j).toMeasure.prod (draw j).toMeasure
    (∀ p, rootSite ∈ sites p) →
    (∀ p j, j ∈ sites p → ∀ a ∈ (draw j).support, home a = j) →
    (∀ p j, j ∈ (sites p).erase rootSite → ∀ a, (draw j).toMeasure.real {a} ≤ q) →
    (∑ p, ∑ p', (w p * w p') * (ρ.real (warmRouteLabelCollision (sites p) (sites p') rootSite))) ≤
      q / κ * Real.exp ((54 * (10233 * (base : ℝ)) / (1 - Real.exp 1 * (12279600 / (base : ℝ))) + 1) *
        (κ * (379 * (base : ℝ) * 61 ^ 3))) := by
  intro P sites w ρ hRoot hHome hAtom
  let pair := GoodRoutePairState Good x y (level + 1)
  let mass := acceptedRoutePairMass hb hAccept hChild (level + 1)
  have hWeight (p : pair) : w p.1 * w p.2 = mass p :=
    (acceptedRoutePairMass_eq_mul hb hAccept hChild (level + 1) p.1 p.2).symm
  rw [← Fintype.sum_prod_type (fun p : pair ↦ (w p.1 * w p.2) *
    (ρ.real (warmRouteLabelCollision (sites p.1) (sites p.2) rootSite)))]
  simp only [hWeight]
  calc
    _ ≤ ∑ p : pair, mass p * (q / κ * Real.exp (κ * routePairEncounters 30 p)) := by
      apply Finset.sum_le_sum
      intro p _
      apply mul_le_mul_of_nonneg_left _ (acceptedRoutePairMass_nonneg hb hAccept hChild (level + 1) p)
      have hMeasure := warmRouteLabelCollision_real_le (fun j ↦ (draw j).toMeasure) (fun j ↦ (draw j).toMeasure)
        (sites p.1) (sites p.2) rootSite (hRoot p.1) home
        (fun j hj ↦ ae_deletionSiteLabel_home (draw j) home j (hHome p.1 j hj))
        (fun j hj ↦ ae_deletionSiteLabel_home (draw j) home j (hHome p.2 j hj)) hq
        (fun j hj ↦ hAtom p.2 j (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1,
          (Finset.mem_inter.mp (Finset.mem_erase.mp hj).2).2⟩))
      refine hMeasure.trans ?_
      have hCard : ((((sites p.1 ∩ sites p.2).erase rootSite).card : ℕ) : ℝ) ≤ routePairEncounters 30 p :=
        Nat.cast_le.mpr (warmRouteSharedSites_card_le p rootSite)
      have hExp : (routePairEncounters 30 p : ℝ) ≤ Real.exp (κ * routePairEncounters 30 p) / κ := by
        apply (le_div_iff₀ hκ).mpr
        rw [mul_comm]
        exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
      exact (mul_le_mul_of_nonneg_left (hCard.trans hExp) hq).trans_eq (by ring)
    _ = q / κ * ∑ p : pair, mass p * Real.exp (κ * routePairEncounters 30 p) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun p _ ↦ by ring)
    _ ≤ _ := mul_le_mul_of_nonneg_left (acceptedRoutePairMass_exp30_le hb hAccept hChild hj hb30 hContract
      hκ.le hSmall) (div_nonneg hq hκ.le)

end
end BoseEinstein
