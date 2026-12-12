import BoseEinstein.CanonicalSelectedHusimiTranslation

/-!
# Gauge invariance of the canonical Husimi outcome law
-/

namespace BoseEinstein

open MeasureTheory Set
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace

noncomputable section

private theorem selectedHusimiAnalyzer_gauge (b : Box) (S : Finset Mode) (e : Mode →₀ ℕ)
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) (z : S → ℂ) :
    selectedHusimiAnalyzer b S e (fun j ↦ ζ * z j) =
      ζ ^ (b.particles - e.sum (fun _ t ↦ t)) • selectedHusimiAnalyzer b S e z := by
  simp only [selectedHusimiAnalyzer, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun a _ ↦ ?_)
  by_cases he : (e, a) ∈ range (selectedOccupationIndex S)
  · obtain ⟨n, hn⟩ := he
    have hN := selectedOccupationIndex_total S n
    rw [hn] at hN
    dsimp only at hN
    have hcount : (∑ j : S, (a j : ℕ)) = b.particles - e.sum (fun _ t ↦ t) := by omega
    rw [finiteHusimiCoefficient_rotate _ (fun _ : S ↦ ζ) (fun _ ↦ hζ) z,
      Finset.prod_pow_eq_pow_sum, hcount, smul_smul]
  · rw [selectedOccupationVector_of_not_range b S (e, a) he]
    simp

/-- A fixed total particle number gives global gauge invariance of the actual
joint Husimi outcomes. -/
theorem SectorSpectralTrial.selectedHusimiMeasure_map_gauge {b : Box} {v : Interaction}
    (s : SectorSpectralTrial b v) (S : Finset Mode) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    (s.selectedHusimiMeasure S).map (fun z : S → ℂ ↦ fun j ↦ ζ * z j) = s.selectedHusimiMeasure S := by
  apply map_withDensity_of_invariant (measurePreserving_husimiCoordinateRotate (fun _ : S ↦ ζ) (fun _ ↦ hζ))
    (s.measurable_selectedHusimiDensity S)
  intro z
  simp only [SectorSpectralTrial.selectedHusimiDensity, selectedHusimiVectorDensity]
  refine tsum_congr (fun i ↦ congrArg (ENNReal.ofReal (s.weight i) * ·) ?_)
  refine tsum_congr (fun e ↦ ?_)
  rw [selectedHusimiAnalyzer_gauge b S e hζ z,
    inner_smul_left (𝕜 := ℂ) (selectedHusimiAnalyzer b S e z) (formEmbedding b v (s.state i)),
    norm_mul, Complex.norm_conj,
    norm_pow, hζ, one_pow, one_mul]

/-- Any complex linear sum of the selected outcomes has a circular law.
This includes the rescaled sum of the low momentum outcomes. -/
theorem SectorSpectralTrial.selectedHusimiMeasure_map_sum_circular {b : Box} {v : Interaction}
    (s : SectorSpectralTrial b v) (S : Finset Mode) (c : S → ℂ) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ((s.selectedHusimiMeasure S).map (fun z ↦ ∑ j, c j * z j)).map (ζ * ·) =
      (s.selectedHusimiMeasure S).map (fun z ↦ ∑ j, c j * z j) := by
  let F (z : S → ℂ) := ∑ j, c j * z j
  let T (z : S → ℂ) (j : S) := ζ * z j
  have hF : Measurable F := (continuous_finsetSum _ (fun j _ ↦
    continuous_const.mul (continuous_apply j))).measurable
  have hT : Measurable T := Measurable.of_eval (fun _ ↦ measurable_const.mul (measurable_pi_apply _))
  have hZ : Measurable (ζ * · : ℂ → ℂ) := by fun_prop
  have hComm : (ζ * ·) ∘ F = F ∘ T := by
    funext z
    simp only [F, T, Function.comp_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ ↦ mul_left_comm _ _ _)
  change ((s.selectedHusimiMeasure S).map F).map (ζ * ·) = (s.selectedHusimiMeasure S).map F
  rw [Measure.map_map hZ hF, hComm,
    ← Measure.map_map hF hT, show (s.selectedHusimiMeasure S).map T = s.selectedHusimiMeasure S from
      s.selectedHusimiMeasure_map_gauge S hζ]

end
end BoseEinstein
