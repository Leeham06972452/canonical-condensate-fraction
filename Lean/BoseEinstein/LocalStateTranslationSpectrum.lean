import BoseEinstein.CuttingTranslations
import BoseEinstein.LocalStateTranslation

/-!
# Spatial stationarity from a translation-equivariant spectral resolution
-/

namespace BoseEinstein

open Filter MeasureTheory

noncomputable section

variable {b : Box} {v : Interaction}

private theorem cuttingTranslationJet_snd (z : Torus b.side) (u : Jet b) (p : Direction b) :
    (cuttingTranslationJet b z u).2 p = cuttingTranslationL2 b z (u.2 p) := rfl

private theorem spectralSpatialStationary_of_reindex {I : Type*}
    (w : I → ℝ) (ψ : I → ConfigurationL2 b)
    (h : ∀ z : Torus b.side, ∃ e : I ≃ I, (∀ i, w (e i) = w i) ∧
      ∀ i, ∃ c : ℂ, ‖c‖ = 1 ∧ cuttingTranslationL2 b z (ψ i) = c • ψ (e i)) :
    spectralSpatialStationary w ψ (localStateConfigurationShift b) := by
  intro z f _ _ _
  obtain ⟨e, he, hψ⟩ := h (-z)
  let _ := configurationVolume_isAddHaarMeasure b
  calc
    _ = ∑' i, w (e i) * ∫ X, f X * ‖ψ (e i) X‖ ^ 2 := by
      refine tsum_congr (fun i ↦ ?_)
      obtain ⟨c, hc, hs⟩ := hψ i
      have hShift := cuttingTranslationL2_ae b (-z) (ψ i)
      rw [hs] at hShift
      have hNorm : ∀ᵐ X ∂(volume : Measure (Configuration b)),
          ‖ψ i (localStateConfigurationShift b (-z) X)‖ = ‖ψ (e i) X‖ := by
        filter_upwards [hShift, Lp.coeFn_smul c (ψ (e i))] with X hX hcX
        change (c • ψ (e i)) X = ψ i (localStateConfigurationShift b (-z) X) at hX
        rw [← hX, hcX]
        change ‖c • ψ (e i) X‖ = _
        rw [norm_smul, hc, one_mul]
      rw [he i]
      congr 1
      calc
        _ = ∫ X, f (localStateConfigurationShift b z (localStateConfigurationShift b (-z) X)) *
            ‖ψ i (localStateConfigurationShift b (-z) X)‖ ^ 2 := by
          exact (integral_add_right_eq_self
            (fun X : Configuration b ↦ f (localStateConfigurationShift b z X) * ‖ψ i X‖ ^ 2)
            (fun _ : Fin b.particles ↦ -z)).symm
        _ = _ := by
          have hCancel (X : Configuration b) :
              localStateConfigurationShift b z (localStateConfigurationShift b (-z) X) = X := by
            funext j
            change X j + -z + z = X j
            simp [add_assoc]
          apply integral_congr_ae
          filter_upwards [hNorm] with X hX
          rw [hCancel, hX]
    _ = _ := e.tsum_eq (fun i ↦ w i * ∫ X, f X * ‖ψ i X‖ ^ 2)

/-- A spectral resolution whose vectors are permuted up to phase under translations
has stationary position and gradient means. The weak gradients follow from form-domain
invariance and uniqueness of the gradient of a wave. -/
theorem SectorSpectralTrial.translationInvariantSpatialMeans_of_reindex (s : SectorSpectralTrial b v)
    (h : ∀ z : Torus b.side, ∃ e : s.Index ≃ s.Index, (∀ i, s.weight (e i) = s.weight i) ∧
      ∀ i, ∃ c : ℂ, ‖c‖ = 1 ∧
        cuttingTranslationL2 b z (formEmbedding b v (s.state i)).val =
          c • (formEmbedding b v (s.state (e i))).val) : s.translationInvariantSpatialMeans := by
  refine ⟨spectralSpatialStationary_of_reindex _ _ h, fun p ↦ ?_⟩
  apply spectralSpatialStationary_of_reindex
  intro z
  obtain ⟨e, he, hWave⟩ := h z
  refine ⟨e, he, fun i ↦ ?_⟩
  obtain ⟨c, hc, hFirst⟩ := hWave i
  let u := hilbertJetEquiv b (s.state i).val
  let u' := hilbertJetEquiv b (s.state (e i)).val
  have hu : u ∈ formDomain b v := (mem_hilbertFormDomain b v _).1 (s.state i).property
  have hu' : c • u' ∈ formDomain b v := by
    have ht := (mem_hilbertFormDomain b v _).1 (c • s.state (e i)).property
    simpa only [Submodule.coe_smul, map_smul] using ht
  have hJet : cuttingTranslationJet b z u = c • u' :=
    formDomain_eq_of_fst_eq b v (cuttingTranslationJet_mem_formDomain b v z hu) hu' hFirst
  exact ⟨c, hc, congrArg (fun t : Jet b ↦ t.2 p) hJet⟩

end
end BoseEinstein
