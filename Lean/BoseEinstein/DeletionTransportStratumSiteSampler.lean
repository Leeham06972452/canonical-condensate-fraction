import BoseEinstein.DeletionTransportTorusEndpointPMF

/-! # One site sampler for both changes in a measured stratum -/

namespace BoseEinstein

open MeasureTheory
open scoped Classical ENNReal

noncomputable section

variable {J A : Type*} [DecidableEq J] [MeasurableSpace A] [MeasurableSingletonClass A]

/-- The two terminal sites use their physical endpoint PMFs. An interior
site chooses an eligible label uniformly. -/
def deletionStratumSitePMF (first last : J) (endpoint : Bool → PMF A)
    (eligible : J → Finset A) (j : J) : PMF A :=
  if j = first then endpoint false
  else if j = last then endpoint true
  else if h : (eligible j).Nonempty then PMF.uniformOfFinset (eligible j) h else endpoint false

/-- Both original endpoint laws and the common independent interior
draws meet the site support and atom bounds in the accepted route
moment. The same sampler is used for every accepted path. -/
theorem deletionStratumSitePMF_properties
    (first last : J) (hDistinct : first ≠ last) (endpoint : Bool → PMF A)
    (eligible : J → Finset A) (home : A → J) (p : Finset J) {q : ℝ} (hq : 0 ≤ q)
    (hFirst : ∀ i ∈ (endpoint false).support, home i = first)
    (hLast : ∀ i ∈ (endpoint true).support, home i = last)
    (hEndpoint : ∀ two i, (endpoint two).toMeasure.real {i} ≤ q)
    (hInterior : ∀ j ∈ p, j ≠ first → j ≠ last → (eligible j).Nonempty ∧
      (∀ i ∈ eligible j, home i = j) ∧ ((eligible j).card : ℝ)⁻¹ ≤ q) :
    let draw := deletionStratumSitePMF first last endpoint eligible
    draw first = endpoint false ∧ draw last = endpoint true ∧
      (∀ j ∈ p, ∀ i ∈ (draw j).support, home i = j) ∧
      ∀ j ∈ p, ∀ i, (draw j).toMeasure.real {i} ≤ q := by
  intro draw
  have hp₁ : draw first = endpoint false := by simp [draw, deletionStratumSitePMF]
  have hp₂ : draw last = endpoint true := by simp [draw, deletionStratumSitePMF, hDistinct.symm]
  refine ⟨hp₁, hp₂, ?_⟩
  have hBoth (j : J) (hj : j ∈ p) :
      (∀ i ∈ (draw j).support, home i = j) ∧ ∀ i, (draw j).toMeasure.real {i} ≤ q := by
    by_cases h₁ : j = first
    · subst j
      rw [hp₁]
      exact ⟨hFirst, hEndpoint false⟩
    by_cases h₂ : j = last
    · subst j
      rw [hp₂]
      exact ⟨hLast, hEndpoint true⟩
    obtain ⟨hn, hHome, hAtom⟩ := hInterior j hj h₁ h₂
    have hEq : draw j = PMF.uniformOfFinset (eligible j) hn := by
      simp only [draw, deletionStratumSitePMF, ite_eq_right h₁, ite_eq_right h₂, dite_eq_left hn]
    rw [hEq]
    refine ⟨fun i hi ↦ hHome i ?_, fun i ↦ ?_⟩
    · simpa only [PMF.support_uniformOfFinset, Finset.mem_coe] using hi
    · rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i)]
      by_cases hi : i ∈ eligible j
      · simpa only [PMF.uniformOfFinset_apply_of_mem hn hi, ENNReal.toReal_inv, ENNReal.toReal_natCast] using hAtom
      · simpa only [PMF.uniformOfFinset_apply_of_notMem hn hi, ENNReal.toReal_zero] using hq
  exact ⟨fun j hj ↦ (hBoth j hj).1, fun j hj ↦ (hBoth j hj).2⟩

end
end BoseEinstein
