import BoseEinstein.TerminalGaussianCount
import BoseEinstein.CanonicalTerminalTotalCountLimit
import BoseEinstein.LocalEquilibriumDensityReadout

/-!
# Successive limits for the physical terminal count
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

noncomputable section

open private cartesianCutVolume coherentCountWeight from BoseEinstein.CanonicalTerminalCoherentProjection
open private measurable_coherentSectorIndex from BoseEinstein.LocalEquilibriumDensityReadout

/-- The integer count law obtained by projecting the coherent Fock mixture
has the first two factorial moments of the displaced thermal field. -/
theorem cartesianCoherentCountMixture_terminalGaussian_moments
    {Q : Set (Fin 3 → ℝ)} (hQ : IsCompact Q)
    {μ : Measure (ContinuousMap Position ℂ)} [IsProbabilityMeasure μ] {b : ℝ≥0}
    {g : (Fin 3 → ℝ) → ℂ} (hG : TerminalGaussianField μ b g) (r : ℝ)
    (hg : Measurable g) (hBound : ∀ z, ‖g z‖ ≤ (b : ℝ)) :
    let P := cartesianCoherentCountMixture Q ((condensatePhaseLaw r).prod μ) terminalDisplacedField
    let d := r ^ 2 + (b : ℝ)
    (Integrable (fun n : ℕ ↦ (n : ℝ)) P ∧ (∫ n : ℕ, (n : ℝ) ∂P) = d * volume.real Q) ∧
      (Integrable (fun n : ℕ ↦ (n : ℝ) * ((n : ℝ) - 1)) P ∧
        (∫ n : ℕ, (n : ℝ) * ((n : ℝ) - 1) ∂P) =
          (d * volume.real Q) ^ 2 + ∫ x in Q, ∫ y in Q,
            terminalCoherentIntensityCovariance (r ^ 2) (g (x - y))) := by
  let ρ := (condensatePhaseLaw r).prod μ
  let P := cartesianCoherentCountMixture Q ρ terminalDisplacedField
  let R := coherentPositionMixture ρ (cartesianCutVolume Q) terminalDisplacedField
  let c (z : Fin 3 → ℝ) := terminalCoherentIntensityCovariance (r ^ 2) (g z)
  have hc : Measurable c := (continuous_terminalCoherentIntensityCovariance _).measurable.comp hg
  have hC (z : Fin 3 → ℝ) : ‖c z‖ ≤ (b : ℝ) ^ 2 + 2 * r ^ 2 * (b : ℝ) :=
    norm_terminalCoherentIntensityCovariance_le (sq_nonneg _) (hBound z)
  have hMom := coherentPositionMixture_terminal_moments ρ volume hQ.measure_lt_top.ne
    measurable_terminalDisplacedField (integrable_terminalDisplacedField_on_compact hQ)
    hc hC (hG.displaced_intensity_mean r) (hG.displaced_intensity_pair r)
  have hMap : P = R.map Sigma.fst := cartesianCoherentCountMixture_eq_map_position ρ
    measurable_terminalDisplacedField (integrable_terminalDisplacedField_on_compact hQ)
  have hF : Measurable (Sigma.fst : CoherentPositionConfiguration (Fin 3 → ℝ) → ℕ) :=
    measurable_coherentSectorIndex
  let W₁ (n : ℕ) : ℝ := n
  let W₂ (n : ℕ) : ℝ := (n : ℝ) * ((n : ℝ) - 1)
  have hTest (W : ℕ → ℝ) (hW : Integrable (fun z ↦ W z.1) R) :
      Integrable W P ∧ (∫ n, W n ∂P) =
        MeasureTheory.integral R (fun z ↦ W z.1) := by
    rw [hMap]
    have hMW := (measurable_of_countable W).aestronglyMeasurable (μ := R.map Sigma.fst)
    exact ⟨(integrable_map_measure hMW hF.aemeasurable).2 hW, integral_map hF.aemeasurable hMW⟩
  have h₁ := hTest W₁ hMom.1.1
  have h₂ := hTest W₂ hMom.2.1
  exact ⟨⟨h₁.1, h₁.2.trans hMom.1.2⟩, ⟨h₂.1, h₂.2.trans hMom.2.2⟩⟩

/-- The normalized coherent count variance is the sum of the Poisson
contribution and the averaged explicit intensity covariance. -/
theorem integral_cartesianCoherentCountMixture_terminalGaussian_centered_sq
    {Q : Set (Fin 3 → ℝ)} (hQ : IsCompact Q) (hV : 0 < (volume : Measure (Fin 3 → ℝ)).real Q)
    {μ : Measure (ContinuousMap Position ℂ)} [IsProbabilityMeasure μ] {b : ℝ≥0}
    {g : (Fin 3 → ℝ) → ℂ} (hG : TerminalGaussianField μ b g) (r : ℝ)
    (hg : Measurable g) (hBound : ∀ z, ‖g z‖ ≤ (b : ℝ)) :
    let P := cartesianCoherentCountMixture Q ((condensatePhaseLaw r).prod μ) terminalDisplacedField
    let V := (volume : Measure (Fin 3 → ℝ)).real Q
    let d := r ^ 2 + (b : ℝ)
    (∫ n : ℕ, ((n : ℝ) / V - d) ^ 2 ∂P) = d / V +
      (∫ x in Q, ∫ y in Q, terminalCoherentIntensityCovariance (r ^ 2) (g (x - y))) / V ^ 2 := by
  let ρ := (condensatePhaseLaw r).prod μ
  let P := cartesianCoherentCountMixture Q ρ terminalDisplacedField
  let : IsFiniteMeasure (cartesianCutVolume Q) :=
    ⟨by simpa only [cartesianCutVolume, Measure.restrict_apply_univ] using hQ.measure_lt_top⟩
  let : IsProbabilityMeasure P := isProbabilityMeasure_cartesianCoherentCountMixture ρ
    measurable_terminalDisplacedField (integrable_terminalDisplacedField_on_compact hQ)
  have hMom := cartesianCoherentCountMixture_terminalGaussian_moments hQ hG r hg hBound
  exact (integral_terminalCount_centered_sq P (fun n : ℕ ↦ (n : ℝ)) hV
    hMom.1.1 hMom.2.1 hMom.1.2 hMom.2.2).2

set_option maxHeartbeats 550000 in
/-- The exact local coherent count law supplies the limiting moments for
the canonical normalized terminal-count limit. The remaining input is
fixed-width convergence of the physical local number laws. -/
theorem tendsto_canonicalTerminalTotalCount_cube_successive_of_gaussianField
    {ι σ : Type*} {l : Filter ι} {lScale : Filter σ}
    (B : ι → Box) (v : ι → Interaction) (T : ι → Temperature)
    (hZ : ∀ i, 0 < interactionPartitionFunction (B i) (v i) (T i))
    (m n : σ → ι → ℕ) (hm : ∀ s i, 0 < m s i) (hn : ∀ s i, 0 < n s i)
    (site : ∀ s i, Fin 3 → Fin (m s i)) (cell : ∀ s i, Fin 3 → Fin (n s i))
    (w : σ → ι → ℝ) (hw : ∀ s i, 0 ≤ w s i) (hw₁ : ∀ s i, w s i < 1 / 2)
    {a : σ → ℝ} (ha : ∀ s, 0 < a s)
    (hWidth : ∀ s, Tendsto (fun i ↦ torusTerminalCubeWidth (B i).side (m s i) (n s i) (w s i))
      l (𝓝 (a s)))
    (hLarge : Tendsto (fun s ↦ a s ^ 3) lScale atTop)
    {μ : Measure (ContinuousMap Position ℂ)} [IsProbabilityMeasure μ] {b : ℝ≥0}
    {g : (Fin 3 → ℝ) → ℂ} (hG : TerminalGaussianField μ b g) (r : ℝ)
    (hg : Measurable g) (hgBound : ∀ z, ‖g z‖ ≤ (b : ℝ))
    (hgDecay : Tendsto g (cocompact (Fin 3 → ℝ)) (𝓝 0))
    (hDensity : Tendsto (fun i ↦ ((B i).particles : ℝ) / (B i).side.val ^ 3) l
      (𝓝 (r ^ 2 + (b : ℝ))))
    (hLaw : ∀ s (j : ℕ), Tendsto (fun i ↦
      (canonicalTerminalNumberLaw (B i) (v i) (T i)
        (torusTerminalCube (B i).side (site s i) (w s i) (cell s i))).real {j}) l
      (𝓝 ((cartesianCoherentCountMixture (localHalfOpenCube 0 (a s))
        ((condensatePhaseLaw r).prod μ) terminalDisplacedField).real {j}))) :
    ∃ L : σ → ℝ, Tendsto L lScale (𝓝 0) ∧ ∀ s, Tendsto (fun i ↦ ∫ p,
      |canonicalTerminalCount (B i) (torusTerminalCube (B i).side (site s i) (w s i) (cell s i))
        (fun _ ↦ univ) p / torusTerminalCubeWidth (B i).side (m s i) (n s i) (w s i) ^ 3 -
        (r ^ 2 + (b : ℝ))| ∂canonicalLoopMeasure (B i) (v i) (T i)) l (𝓝 (L s)) := by
  let ρ := (condensatePhaseLaw r).prod μ
  let Q (s : σ) := localClosedCube 0 (a s)
  let P (s : σ) := cartesianCoherentCountMixture (Q s) ρ terminalDisplacedField
  let c (z : Fin 3 → ℝ) := terminalCoherentIntensityCovariance (r ^ 2) (g z)
  have hQ (s : σ) : IsCompact (Q s) := isCompact_localClosedCube 0 (a s)
  let (s : σ) : IsFiniteMeasure (cartesianCutVolume (Q s)) :=
    ⟨by simpa only [cartesianCutVolume, Measure.restrict_apply_univ] using (hQ s).measure_lt_top⟩
  let (s : σ) : IsProbabilityMeasure (P s) :=
    isProbabilityMeasure_cartesianCoherentCountMixture ρ measurable_terminalDisplacedField
      (integrable_terminalDisplacedField_on_compact (hQ s))
  have hVol (s : σ) : (volume : Measure (Fin 3 → ℝ)).real (Q s) = a s ^ 3 := by
    rw [measureReal_def, volume_localClosedCube 0 (ha s).le,
      ENNReal.toReal_ofReal (pow_nonneg (ha s).le _)]
  have hMom (s : σ) := cartesianCoherentCountMixture_terminalGaussian_moments
    (hQ s) hG r hg hgBound
  have hLaw' (s : σ) (j : ℕ) :
      Tendsto (fun i ↦ (canonicalTerminalNumberLaw (B i) (v i) (T i)
        (torusTerminalCube (B i).side (site s i) (w s i) (cell s i))).real {j})
        l (𝓝 ((P s).real {j})) := by
    have hEq : cartesianCoherentCountMixture (localHalfOpenCube 0 (a s)) ρ terminalDisplacedField =
        P s := by
      apply Measure.ext_of_singleton
      intro k
      simp only [P, cartesianCoherentCountMixture_apply]
      apply lintegral_congr
      intro q
      unfold coherentCountWeight
      rw [show cartesianCutVolume (localHalfOpenCube 0 (a s)) = cartesianCutVolume (Q s) from
        restrict_localHalfOpenCube_eq 0 (a s)]
    exact (hEq ▸ hLaw s j)
  have hc : Measurable c := (continuous_terminalCoherentIntensityCovariance _).measurable.comp hg
  have hBound (z : Fin 3 → ℝ) : ‖c z‖ ≤ (b : ℝ) ^ 2 + 2 * r ^ 2 * (b : ℝ) :=
    norm_terminalCoherentIntensityCovariance_le (sq_nonneg _) (hgBound z)
  exact tendsto_canonicalTerminalTotalCount_cube_successive B v T hZ m n hm hn site cell w hw hw₁
    ha hWidth hLarge hDensity P (fun s ↦ (hMom s).1.1) (fun s ↦ (hMom s).2.1)
    (fun s ↦ (hMom s).1.2.trans (by rw [hVol s])) hc (by positivity) hBound
    (tendsto_terminalCoherentIntensityCovariance _ hgDecay)
    (fun s ↦ (hMom s).2.2.trans (by rw [hVol s])) hLaw'

end
end BoseEinstein
