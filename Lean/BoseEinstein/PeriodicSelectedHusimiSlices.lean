import BoseEinstein.PeriodicSelectedModeWeyl

/-!
# Physical fixed-number Husimi slices in the complete oscillator factor
-/

namespace BoseEinstein

open MeasureTheory Filter Set
open scoped BigOperators ENNReal InnerProductSpace ComplexConjugate

noncomputable section

open private occupation_count_le_total selectedModeCounts_val_injective
  from BoseEinstein.CanonicalSelectedHusimi

/-- The actual selected oscillator wave of a fixed-number physical wave
at a given exterior occupation. -/
def periodicSelectedWaveSlice (b : Box) (S : Finset Mode) (ψ : BosonicL2 b)
    (e : ExteriorModeOccupation S) : OccupationAmplitudes (S → ℕ) :=
  occupationWaveSlice (periodicSelectedModeEquiv b.side S
    (lp.single 2 b.particles ψ : PeriodicBosonicFock b.side)) e

private theorem exterior_extend_eq_selectedOccupationIndex {b : Box} (S : Finset Mode)
    (a : Occupation b.particles) :
    (selectedGrandOccupationEquiv S ⟨b.particles, a⟩).2.extendDomain = (selectedOccupationIndex S a).1 := by
  classical
  ext k
  rw [Finsupp.extendDomain_apply]
  by_cases hk : k ∈ S
  · simp [selectedOccupationIndex, hk]
  · simp [selectedOccupationIndex, hk]

private theorem occupationIndex_eq_ifGrandSplit (b : Box) (S : Finset Mode)
    (a : Occupation b.particles) (d : SelectedModeCounts b.particles S) (e : ExteriorModeOccupation S)
    (h : selectedGrandOccupationEquiv S ⟨b.particles, a⟩ = (fun j ↦ (d j : ℕ), e)) :
    selectedOccupationIndex S a = (e.extendDomain, d) := by
  apply Prod.ext
  · rw [← exterior_extend_eq_selectedOccupationIndex S a, h]
  · funext j
    apply Fin.ext
    have he := congrFun (congrArg Prod.fst h) j
    change a.counts j = (d j : ℕ)
    simpa only [selectedGrandOccupationEquiv_fst] using he

private theorem grandSplit_eq_ifOccupationIndex (b : Box) (S : Finset Mode)
    (a : Occupation b.particles) (d : SelectedModeCounts b.particles S) (e : ExteriorModeOccupation S)
    (h : selectedOccupationIndex S a = (e.extendDomain, d)) :
    selectedGrandOccupationEquiv S ⟨b.particles, a⟩ = (fun j ↦ (d j : ℕ), e) := by
  apply Prod.ext
  · funext j
    rw [selectedGrandOccupationEquiv_fst]
    exact congrArg Fin.val (congrFun (congrArg Prod.snd h) j)
  · have he := congrArg Prod.fst h
    rw [← exterior_extend_eq_selectedOccupationIndex S a] at he
    have hSub := congrArg (Finsupp.subtypeDomain (· ∉ S)) he
    simpa only [Finsupp.subtypeDomain_extendDomain] using hSub

theorem periodicSelectedWaveSlice_apply_bounded (b : Box) (S : Finset Mode) (ψ : BosonicL2 b)
    (e : ExteriorModeOccupation S) (d : SelectedModeCounts b.particles S) :
    periodicSelectedWaveSlice b S ψ e (fun j ↦ (d j : ℕ)) =
      ⟪selectedOccupationVector b S (e.extendDomain, d), ψ⟫_ℂ := by
  let a := (selectedGrandOccupationEquiv S).symm (fun j ↦ (d j : ℕ), e)
  have hEq : selectedGrandOccupationEquiv S a = (fun j ↦ (d j : ℕ), e) :=
    (selectedGrandOccupationEquiv S).apply_symm_apply _
  rw [periodicSelectedWaveSlice, occupationWaveSlice_apply, periodicSelectedModeEquiv_apply,
    periodicOccupationBasis_apply, lp.inner_single_left]
  change ⟪occupationBasis ⟨a.1, b.side⟩ a.2, (lp.single 2 b.particles ψ : PeriodicBosonicFock b.side) a.1⟫_ℂ = _
  rcases ha : a with ⟨n, c⟩
  by_cases hn : n = b.particles
  · subst n
    change ⟪occupationBasis b c, (lp.single 2 b.particles ψ : PeriodicBosonicFock b.side) b.particles⟫_ℂ = _
    rw [lp.single_apply_self]
    rw [ha] at hEq
    rw [← occupationIndex_eq_ifGrandSplit b S c d e hEq, selectedOccupationVector_index]
  · change ⟪occupationBasis ⟨n, b.side⟩ c, (lp.single 2 b.particles ψ : PeriodicBosonicFock b.side) n⟫_ℂ = _
    rw [lp.single_apply_ne _ _ _ hn, inner_zero_right]
    rw [selectedOccupationVector_of_not_range, inner_zero_left]
    rintro ⟨c', hc'⟩
    have hC := grandSplit_eq_ifOccupationIndex b S c' d e hc'
    have hA : (⟨b.particles, c'⟩ : GrandOccupation) = a :=
      (selectedGrandOccupationEquiv S).injective (hC.trans hEq.symm)
    exact hn ((congrArg Sigma.fst (hA.trans ha)).symm)

theorem periodicSelectedWaveSlice_support (b : Box) (S : Finset Mode) (ψ : BosonicL2 b)
    (e : ExteriorModeOccupation S) :
    Function.support (periodicSelectedWaveSlice b S ψ e) ⊆
      range (fun d : SelectedModeCounts b.particles S ↦ fun j ↦ (d j : ℕ)) := by
  intro n hn
  let a := (selectedGrandOccupationEquiv S).symm (n, e)
  have hEq : selectedGrandOccupationEquiv S a = (n, e) :=
    (selectedGrandOccupationEquiv S).apply_symm_apply _
  have hParticles : a.1 = b.particles := by
    by_contra ha
    apply hn
    rw [periodicSelectedWaveSlice, occupationWaveSlice_apply, periodicSelectedModeEquiv_apply,
      periodicOccupationBasis_apply, lp.inner_single_left]
    change ⟪occupationBasis ⟨a.1, b.side⟩ a.2, (lp.single 2 b.particles ψ : PeriodicBosonicFock b.side) a.1⟫_ℂ = 0
    rw [lp.single_apply_ne _ _ _ ha, inner_zero_right]
  refine ⟨fun j ↦ ⟨n j, Nat.lt_succ_of_le ?_⟩, rfl⟩
  have hj := congrFun (congrArg Prod.fst hEq) j
  change (selectedGrandOccupationEquiv S a).1 j = n j at hj
  rw [selectedGrandOccupationEquiv_fst] at hj
  exact hj ▸ (hParticles ▸ occupation_count_le_total a.2 j)

private theorem extendDomainExterior_injective (S : Finset Mode) :
    Function.Injective (fun e : ExteriorModeOccupation S ↦ (e.extendDomain : Mode →₀ ℕ)) := by
  intro e f h
  simpa only [Finsupp.subtypeDomain_extendDomain] using
    congrArg (Finsupp.subtypeDomain (· ∉ S)) h

theorem selectedHusimiVectorDensity_tsum_exterior_split (b : Box) (S : Finset Mode) (ψ : BosonicL2 b)
    (z : S → ℂ) :
    selectedHusimiVectorDensity b S ψ z =
      ∑' e : ExteriorModeOccupation S, ENNReal.ofReal
        (‖finiteHusimiAmplitude (fun d : SelectedModeCounts b.particles S ↦ fun j ↦ (d j : ℕ))
          (fun d ↦ periodicSelectedWaveSlice b S ψ e (fun j ↦ (d j : ℕ))) z‖ ^ 2) := by
  let a (E : Mode →₀ ℕ) := ENNReal.ofReal (‖⟪selectedHusimiAnalyzer b S E z, ψ⟫_ℂ‖ ^ 2)
  have hSup : Function.support a ⊆ range (fun e : ExteriorModeOccupation S ↦ (e.extendDomain : Mode →₀ ℕ)) := by
    intro E hE
    classical
    by_contra hn
    have hZero (d : SelectedModeCounts b.particles S) :
        selectedOccupationVector b S (E, d) = 0 := by
      apply selectedOccupationVector_of_not_range
      rintro ⟨k, hk⟩
      apply hn
      refine ⟨(selectedGrandOccupationEquiv S ⟨b.particles, k⟩).2, ?_⟩
      exact (exterior_extend_eq_selectedOccupationIndex S k).trans (congrArg Prod.fst hk)
    exact hE (by simp [a, selectedHusimiAnalyzer, hZero])
  change (∑' E, a E) = _
  rw [← (extendDomainExterior_injective S).tsum_eq hSup]
  refine tsum_congr (fun e ↦ ?_)
  change ENNReal.ofReal (‖⟪selectedHusimiAnalyzer b S e.extendDomain z, ψ⟫_ℂ‖ ^ 2) = _
  rw [selectedHusimiAnalyzer_overlap]
  simp only [periodicSelectedWaveSlice_apply_bounded]

end
end BoseEinstein
