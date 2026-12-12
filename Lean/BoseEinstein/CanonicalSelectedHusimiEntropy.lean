import BoseEinstein.CanonicalSelectedHusimi
import BoseEinstein.FiniteHusimiMixedSpectrum

/-!
# Entropy of actual canonical Husimi outcomes against a finite reference
-/

namespace BoseEinstein

open MeasureTheory InformationTheory
open scoped BigOperators ENNReal InnerProductSpace

noncomputable section

open private selectedModeCounts_val_injective from BoseEinstein.CanonicalSelectedHusimi

/-- The retained physical occupation wave at a fixed exterior occupation. -/
def selectedHusimiSlice (b : Box) (S : Finset Mode) (ψ : BosonicL2 b) (a : Mode →₀ ℕ) :
    EuclideanSpace ℂ (SelectedModeCounts b.particles S) :=
  WithLp.toLp 2 (fun d ↦ ⟪selectedOccupationVector b S (a, d), ψ⟫_ℂ)

private theorem selectedHusimiSlice_overlap (b : Box) (S : Finset Mode) (ψ : BosonicL2 b)
    (a : Mode →₀ ℕ) (z : S → ℂ) :
    finiteHusimiAmplitude (fun d : SelectedModeCounts b.particles S ↦ fun j ↦ (d j : ℕ))
      (selectedHusimiSlice b S ψ a) z = ⟪selectedHusimiAnalyzer b S a z, ψ⟫_ℂ :=
  (selectedHusimiAnalyzer_overlap b S a z ψ).symm

private theorem hasSum_selectedHusimiSlice_norm_sq (b : Box) (S : Finset Mode) (ψ : BosonicL2 b) :
    HasSum (fun a ↦ ‖selectedHusimiSlice b S ψ a‖ ^ 2) (‖ψ‖ ^ 2) := by
  have hMass := lintegral_selectedHusimiVectorDensity b S ψ
  let v (a : Mode →₀ ℕ) := selectedHusimiSlice b S ψ a
  let n (d : SelectedModeCounts b.particles S) (j : S) := (d j : ℕ)
  have hRow (a : Mode →₀ ℕ) : (∫⁻ z, ENNReal.ofReal (‖finiteHusimiAmplitude n (v a) z‖ ^ 2)) =
      ENNReal.ofReal (‖v a‖ ^ 2) := by
    rw [lintegral_finiteHusimiAmplitude_norm_sq n selectedModeCounts_val_injective,
      PiLp.norm_sq_eq_of_L2]
  have hm (a : Mode →₀ ℕ) : Measurable (fun z ↦ ENNReal.ofReal (‖finiteHusimiAmplitude n (v a) z‖ ^ 2)) :=
    ((continuous_finiteHusimiAmplitude n (v a)).norm.pow 2).measurable.ennreal_ofReal
  have heq : (∑' a, ENNReal.ofReal (‖v a‖ ^ 2)) = ENNReal.ofReal (‖ψ‖ ^ 2) := by
    unfold selectedHusimiVectorDensity at hMass
    simp_rw [← selectedHusimiSlice_overlap b S ψ] at hMass
    change (∫⁻ z, ∑' a : Mode →₀ ℕ, ENNReal.ofReal (‖finiteHusimiAmplitude n (v a) z‖ ^ 2)) = _ at hMass
    rw [lintegral_tsum (fun a ↦ (hm a).aemeasurable)] at hMass
    simpa only [hRow] using hMass
  have hFin : (∑' a, ENNReal.ofReal (‖v a‖ ^ 2)) ≠ ⊤ := heq.trans_ne ENNReal.ofReal_ne_top
  have hs := ENNReal.hasSum_toReal hFin
  rw [← ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top), heq,
    ENNReal.toReal_ofReal (sq_nonneg _)] at hs
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using hs

variable {b : Box} {v : Interaction}

/-- Tracing out the exterior occupation of the actual canonical state
gives a normalized finite spectral state on the retained count space. -/
theorem SectorSpectralTrial.exists_selectedHusimiSpectrum (s : SectorSpectralTrial b v) (S : Finset Mode) :
    let A := SelectedModeCounts b.particles S
    let n (d : A) (j : S) := (d j : ℕ)
    ∃ (e : OrthonormalBasis (Fin (Fintype.card A)) ℂ (EuclideanSpace ℂ A)) (r : Fin (Fintype.card A) → ℝ),
      (∀ i, 0 ≤ r i) ∧ (∑ i, r i = 1) ∧ s.selectedHusimiMeasure S = finiteHusimiSpectralMeasure n e r := by
  let A := SelectedModeCounts b.particles S
  let n (d : A) (j : S) := (d j : ℕ)
  let ψ (i : s.Index) := formEmbedding b v (s.state i)
  let u (q : s.Index × (Mode →₀ ℕ)) := selectedHusimiSlice b S (ψ q.1) q.2
  let w (q : s.Index × (Mode →₀ ℕ)) := s.weight q.1
  let g (i : s.Index) (a : Mode →₀ ℕ) := w (i, a) * ‖u (i, a)‖ ^ 2
  have hw (q) : 0 ≤ w q := s.weight_nonneg q.1
  have hg (i : s.Index) (a : Mode →₀ ℕ) : 0 ≤ g i a := mul_nonneg (s.weight_nonneg i) (sq_nonneg _)
  have hRow (i : s.Index) : HasSum (g i) (s.weight i) := by
    have hp : ‖ψ i‖ = 1 := s.orthonormal_state.norm_eq_one i
    simpa only [g, w, u, hp, one_pow, mul_one] using
      (hasSum_selectedHusimiSlice_norm_sq b S (ψ i)).mul_left (s.weight i)
  have hSum : Summable (fun q : s.Index × (Mode →₀ ℕ) ↦ w q * ‖u q‖ ^ 2) :=
    (summable_prod_of_nonneg (fun q : s.Index × (Mode →₀ ℕ) ↦ hg q.1 q.2)).2
      ⟨fun i ↦ (hRow i).summable, s.weight_sum.summable.congr (fun i ↦ (hRow i).tsum_eq.symm)⟩
  have hMass : HasSum (fun q : s.Index × (Mode →₀ ℕ) ↦ w q * ‖u q‖ ^ 2) 1 := by
    have h := hSum.tsum_prod.trans ((tsum_congr (fun i ↦ (hRow i).tsum_eq)).trans s.weight_sum.tsum_eq)
    exact h ▸ hSum.hasSum
  obtain ⟨e, r, hr, hR, hSpec⟩ := exists_finiteHusimiMixedSpectrum n w u hw hMass
  refine ⟨e, r, hr, hR, ?_⟩
  change volume.withDensity (s.selectedHusimiDensity S) = volume.withDensity
    (fun z ↦ ENNReal.ofReal (finiteHusimiSpectralDensity n e r z))
  apply congrArg (volume.withDensity)
  funext z
  rw [← hSpec z, ENNReal.tsum_prod']
  simp only [SectorSpectralTrial.selectedHusimiDensity, selectedHusimiVectorDensity, ← ENNReal.tsum_mul_left]
  refine tsum_congr (fun i ↦ tsum_congr (fun a ↦ ?_))
  change _ = ENNReal.ofReal (s.weight i * ‖finiteHusimiAmplitude n (selectedHusimiSlice b S (ψ i) a) z‖ ^ 2)
  rw [ENNReal.ofReal_mul (s.weight_nonneg i), selectedHusimiSlice_overlap]

/-- The actual canonical selected-mode measurement has its continuous
relative entropy bounded by the quantum entropy of its retained density
against any strictly positive finite spectral reference. -/
theorem SectorSpectralTrial.exists_selectedHusimi_klDiv_le (s : SectorSpectralTrial b v) (S : Finset Mode) :
    let A := SelectedModeCounts b.particles S
    let n (d : A) (j : S) := (d j : ℕ)
    ∃ (e : OrthonormalBasis (Fin (Fintype.card A)) ℂ (EuclideanSpace ℂ A)) (r : Fin (Fintype.card A) → ℝ),
      (∀ i, 0 ≤ r i) ∧ (∑ i, r i = 1) ∧ s.selectedHusimiMeasure S = finiteHusimiSpectralMeasure n e r ∧
        ∀ (f : OrthonormalBasis A ℂ (EuclideanSpace ℂ A)) (q : A → ℝ),
          (∀ k, 0 < q k) → (∑ k, q k = 1) →
          klDiv (s.selectedHusimiMeasure S) (finiteHusimiSpectralMeasure n f q) ≤ ENNReal.ofReal
            (∑ ik : Fin (Fintype.card A) × A, r ik.1 * Complex.normSq ⟪f ik.2, e ik.1⟫_ℂ *
              (Real.log (r ik.1) - Real.log (q ik.2))) := by
  obtain ⟨e, r, hr, hR, hSpec⟩ := s.exists_selectedHusimiSpectrum S
  refine ⟨e, r, hr, hR, hSpec, fun f q hq hQ ↦ ?_⟩
  rw [hSpec]
  exact finiteHusimiSpectralMeasure_klDiv_le _ selectedModeCounts_val_injective e f r q hr hR hq hQ

end
end BoseEinstein
