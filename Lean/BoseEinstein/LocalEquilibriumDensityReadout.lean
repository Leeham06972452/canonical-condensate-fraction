import BoseEinstein.CanonicalTerminalNeumannOccupationLimit
import BoseEinstein.CoherentPoissonPositionMixture

/-! # Identifying the one-point intensity from the physical local count -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal Topology
open private cartesianCutVolume coherentCountWeight from BoseEinstein.CanonicalTerminalCoherentProjection
open private integral_numberTail_antitone from BoseEinstein.LocalNumberTail
open private torusVolume_localHalfOpenCube from BoseEinstein.CanonicalHardSphereNeumannKineticMean
open private finite_cutNeumannCell from BoseEinstein.CanonicalTerminalNeumannColumns

noncomputable section

private theorem integral_natCast_eq_prefix_add_tail (P : Measure ℕ)
    (hP : Integrable (fun n : ℕ ↦ (n : ℝ)) P) (M : ℕ) :
    (∫ n : ℕ, (n : ℝ) ∂P) =
      (∑ n ∈ Finset.range (M + 1), (n : ℝ) * P.real {n}) + ∫ n, numberTail M n ∂P := by
  let f (n : ℕ) : ℝ := if n ≤ M then n else 0
  have hF : Integrable f P := hP.mono' (measurable_of_countable _).aestronglyMeasurable
    (.of_forall fun n ↦ by by_cases h : n ≤ M <;> simp [f, h, Nat.cast_nonneg])
  have hT : Integrable (numberTail M) P := hP.mono' (measurable_of_countable _).aestronglyMeasurable
    (.of_forall fun n ↦ by
      rw [Real.norm_of_nonneg (numberTail_nonneg M n)]
      exact numberTail_le_coe M n)
  have hEq (n : ℕ) : (n : ℝ) = f n + numberTail M n := by
    by_cases h : n ≤ M
    · simp [f, numberTail, h, not_lt_of_ge h]
    · simp [f, numberTail, h, lt_of_not_ge h]
  calc
    _ = ∫ n, f n + numberTail M n ∂P := integral_congr_ae (.of_forall hEq)
    _ = _ := by
      rw [integral_add hF hT, integral_countable hF, tsum_eq_sum (s := Finset.range (M + 1))]
      · congr 1
        apply Finset.sum_congr rfl
        intro n hn
        simp [f, Nat.lt_succ_iff.mp (Finset.mem_range.mp hn), smul_eq_mul, mul_comm]
      · intro n hn
        have h : ¬ n ≤ M := fun hn' ↦ hn (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hn'))
        simp [f, h]

/-- The exact local first moment passes to the limit from converging atoms
and uniformly small upper number tails. -/
theorem tendsto_integral_natCast_of_atoms_of_numberTail
    {ι : Type*} {l : Filter ι} (P : ι → Measure ℕ) (P₀ : Measure ℕ)
    (hP : ∀ i, Integrable (fun n : ℕ ↦ (n : ℝ)) (P i))
    (hP₀ : Integrable (fun n : ℕ ↦ (n : ℝ)) P₀)
    (hAtom : ∀ n : ℕ, Tendsto (fun i ↦ (P i).real {n}) l (𝓝 (P₀.real {n})))
    (hTail : ∀ ε > (0 : ℝ), ∃ M : ℕ, ∀ᶠ i in l, (∫ n, numberTail M n ∂P i) < ε) :
    Tendsto (fun i ↦ ∫ n : ℕ, (n : ℝ) ∂P i) l (𝓝 (∫ n : ℕ, (n : ℝ) ∂P₀)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hδ : 0 < ε / 3 := by positivity
  obtain ⟨M, hM⟩ := hTail (ε / 3) hδ
  obtain ⟨K, hK⟩ := ((tendsto_integral_numberTail measurable_id hP₀).eventually_lt_const hδ).exists
  let A := max M K
  let a (i : ι) : ℝ := ∑ n ∈ Finset.range (A + 1), (n : ℝ) * (P i).real {n}
  let a₀ : ℝ := ∑ n ∈ Finset.range (A + 1), (n : ℝ) * P₀.real {n}
  have ha : Tendsto a l (𝓝 a₀) :=
    tendsto_finsetSum _ fun n _ ↦ (hAtom n).const_mul (n : ℝ)
  have hA₀ : (∫ n, numberTail A n ∂P₀) < ε / 3 :=
    (integral_numberTail_antitone measurable_id hP₀ (le_max_right M K)).trans_lt hK
  filter_upwards [hM, Metric.tendsto_nhds.mp ha (ε / 3) hδ] with i hi hai
  have hAi : (∫ n, numberTail A n ∂P i) < ε / 3 :=
    (integral_numberTail_antitone measurable_id (hP i) (le_max_left M K)).trans_lt hi
  have hNon (P' : Measure ℕ) : 0 ≤ (∫ n, numberTail A n ∂P') :=
    integral_nonneg fun _ ↦ numberTail_nonneg _ _
  rw [Real.dist_eq] at hai ⊢
  rw [integral_natCast_eq_prefix_add_tail _ (hP i) A, integral_natCast_eq_prefix_add_tail _ hP₀ A]
  change |a i + (∫ n, numberTail A n ∂P i) - (a₀ + ∫ n, numberTail A n ∂P₀)| < ε
  have hA := abs_lt.mp hai
  exact abs_lt.mpr ⟨by linarith [hNon (P i)], by linarith [hNon P₀]⟩

section CoherentCount

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Set (Fin 3 → ℝ)}

private theorem measurable_coherentSectorIndex :
    Measurable (fun z : CoherentPositionConfiguration (Fin 3 → ℝ) ↦ z.1) :=
  measurable_coherentPosition_of_sectors fun _ ↦ measurable_const

/-- The mixed Poisson atoms of the local coherent-state projection give
exactly the pushforward of the coherent position law by its sector index. -/
theorem cartesianCoherentCountMixture_eq_map_position (ρ : Measure Ω)
    {φ : Ω → (Fin 3 → ℝ) → ℂ} (hφ : Measurable (fun p : Ω × (Fin 3 → ℝ) ↦ φ p.1 p.2))
    (h₂ : ∀ a, Integrable (fun x ↦ ‖φ a x‖ ^ 2) (cartesianCutVolume Q)) :
    cartesianCoherentCountMixture Q ρ φ =
      (coherentPositionMixture ρ (cartesianCutVolume Q) φ).map Sigma.fst := by
  apply Measure.ext_of_singleton
  intro k
  let F := ({k} : Set ℕ).indicator (fun _ ↦ (1 : ℝ≥0∞))
  have hF : Measurable F := measurable_of_countable _
  rw [cartesianCoherentCountMixture_apply, Measure.map_apply measurable_coherentSectorIndex
    (measurableSet_singleton k), ← lintegral_indicator_one
      (measurable_coherentSectorIndex (measurableSet_singleton k))]
  change (∫⁻ a, coherentCountWeight Q φ k a ∂ρ) =
    ∫⁻ z, F z.1 ∂coherentPositionMixture ρ (cartesianCutVolume Q) φ
  have h := lintegral_coherentPositionMixture ρ _ hφ h₂ (hF.comp measurable_coherentSectorIndex)
  simp only [Function.comp_apply] at h
  rw [h]
  refine lintegral_congr fun a ↦ ?_
  let ν := coherentIntensity (cartesianCutVolume Q) (φ a)
  let : IsFiniteMeasure ν := isFiniteMeasure_coherentIntensity
    (cartesianCutVolume Q) (φ a) (h₂ a)
  rw [lintegral_coherentPoissonPosition_count ν F, tsum_eq_single k]
  · simp [F, coherentCountWeight, ν]
  · intro n hn
    simp [F, hn]

/-- The first moment of the coherent count on a finite cube is its volume
times the stationary one-point intensity. This uses only the second moment
of the amplitude. -/
theorem integral_cartesianCoherentCountMixture_of_pointIntensity (ρ : Measure Ω)
    [IsProbabilityMeasure ρ] [IsFiniteMeasure (cartesianCutVolume Q)]
    {φ : Ω → (Fin 3 → ℝ) → ℂ} (hφ : Measurable (fun p : Ω × (Fin 3 → ℝ) ↦ φ p.1 p.2))
    (h₂ : ∀ a, Integrable (fun x ↦ ‖φ a x‖ ^ 2) (cartesianCutVolume Q))
    {d : ℝ} (hPoint : ∀ x, Integrable (fun a ↦ ‖φ a x‖ ^ 2) ρ ∧
      (∫ a, ‖φ a x‖ ^ 2 ∂ρ) = d) :
    let P := cartesianCoherentCountMixture Q ρ φ
    Integrable (fun n : ℕ ↦ (n : ℝ)) P ∧
      (∫ n : ℕ, (n : ℝ) ∂P) = d * (volume : Measure (Fin 3 → ℝ)).real Q := by
  intro P
  let ν := cartesianCutVolume Q
  let pos := coherentPositionMixture ρ ν φ
  have hMap : P = pos.map Sigma.fst := cartesianCoherentCountMixture_eq_map_position ρ hφ h₂
  have hd : 0 ≤ d := by
    rw [← (hPoint 0).2]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  have hFact :
      (∫⁻ z : CoherentPositionConfiguration (Fin 3 → ℝ), ENNReal.ofReal (z.1 : ℝ) ∂pos) =
        ∫⁻ a, coherentIntensity ν (φ a) univ ∂ρ := by
    have h := coherentPositionMixture_factorial ρ ν hφ h₂ 1
      (F := fun _ ↦ (1 : ℝ≥0∞)) measurable_const
    have hν (a : Ω) : (Measure.pi fun _ : Fin 1 ↦ coherentIntensity ν (φ a)) univ =
        coherentIntensity ν (φ a) univ := by
      let : IsFiniteMeasure (coherentIntensity ν (φ a)) := isFiniteMeasure_coherentIntensity ν (φ a) (h₂ a)
      rw [Measure.pi_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one]
    simpa only [coherentPositionFactorialObservable, Finset.sum_const, Finset.card_univ,
      Fintype.card_embedding_eq, Fintype.card_fin, nsmul_eq_mul, mul_one,
      lintegral_const, one_mul, hν, ENNReal.ofReal_natCast, Nat.descFactorial_one] using h
  have hI : (∫⁻ z : CoherentPositionConfiguration (Fin 3 → ℝ), ENNReal.ofReal (z.1 : ℝ) ∂pos) =
      ENNReal.ofReal (d * (volume : Measure (Fin 3 → ℝ)).real Q) := by
    rw [hFact]
    simp only [coherentIntensity, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hM : Measurable (fun p : Ω × (Fin 3 → ℝ) ↦ ENNReal.ofReal (‖φ p.1 p.2‖ ^ 2)) :=
      (hφ.norm.pow_const 2).ennreal_ofReal
    rw [lintegral_lintegral_swap hM.aemeasurable]
    calc
      _ = ∫⁻ _ : Fin 3 → ℝ, ENNReal.ofReal d ∂ν := lintegral_congr fun x ↦
        (ofReal_integral_eq_lintegral_ofReal (hPoint x).1 (.of_forall fun _ ↦ sq_nonneg _)).symm.trans
          (congrArg ENNReal.ofReal (hPoint x).2)
      _ = _ := by
        rw [lintegral_const, ← ENNReal.ofReal_toReal (measure_ne_top ν univ), ← ENNReal.ofReal_mul hd]
        simp [ν, measureReal_def]
  have hN : Measurable (fun z : CoherentPositionConfiguration (Fin 3 → ℝ) ↦ (z.1 : ℝ)) :=
    (measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).comp measurable_coherentSectorIndex
  have hR : Integrable (fun z ↦ (z.1 : ℝ)) pos :=
    (lintegral_ofReal_ne_top_iff_integrable hN.aestronglyMeasurable
      (.of_forall fun z ↦ Nat.cast_nonneg z.1)).mp (hI.trans_ne ENNReal.ofReal_ne_top)
  have hReal :=
    (ofReal_integral_eq_lintegral_ofReal hR (.of_forall fun z ↦ Nat.cast_nonneg z.1)).trans hI
  rw [hMap, integral_map measurable_coherentSectorIndex.aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]
  exact ⟨(integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
    measurable_coherentSectorIndex.aemeasurable).mpr hR,
    (ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg fun z : CoherentPositionConfiguration (Fin 3 → ℝ) ↦ Nat.cast_nonneg z.1)
      (mul_nonneg hd measureReal_nonneg)).mp hReal⟩

end CoherentCount

/-- If the physical half-open canonical occupations converge to the
coherent count and their number tails are uniformly integrable, the
stationary one-point intensity is the limiting physical particle density. -/
theorem canonicalLocalEquilibrium_pointIntensity_eq_density
    {ι Ω : Type*} [MeasurableSpace Ω] {l : Filter ι} [NeBot l] {w : ℝ} (hw : 0 < w)
    (b : ι → Box) (v : ι → Interaction) (T : ι → Temperature)
    (hSub : ∀ i, localHalfOpenCube 0 w ⊆ localHalfOpenCube 0 (b i).side.val)
    (hZ : ∀ i, 0 < interactionPartitionFunction (b i) (v i) (T i))
    {d₀ : ℝ} (hDensity : Tendsto (fun i ↦ (b i).density) l (𝓝 d₀))
    (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    {φ : Ω → (Fin 3 → ℝ) → ℂ} (hφ : Measurable (fun p : Ω × (Fin 3 → ℝ) ↦ φ p.1 p.2))
    (h₂ : ∀ a, Integrable (fun x ↦ ‖φ a x‖ ^ 2) (cartesianCutVolume (localHalfOpenCube 0 w)))
    {d : ℝ} (hPoint : ∀ x, Integrable (fun a ↦ ‖φ a x‖ ^ 2) ρ ∧
      (∫ a, ‖φ a x‖ ^ 2 ∂ρ) = d) :
    let P (i : ι) := canonicalTerminalNumberLaw (b i) (v i) (T i)
      (localTorusPositionLift (b i).side ⁻¹' localHalfOpenCube 0 w)
    let P₀ := cartesianCoherentCountMixture (localHalfOpenCube 0 w) ρ φ
    (∀ n : ℕ, Tendsto (fun i ↦ (P i).real {n}) l (𝓝 (P₀.real {n}))) →
    (∀ ε > (0 : ℝ), ∃ M : ℕ, ∀ᶠ i in l, (∫ n, numberTail M n ∂P i) < ε) →
    d = d₀ := by
  intro P P₀ hAtom hTail
  let Q := localHalfOpenCube 0 w
  have hVol : (volume : Measure (Fin 3 → ℝ)).real Q = w ^ 3 := by
    rw [measureReal_def, ← Measure.restrict_apply_univ, restrict_localHalfOpenCube_eq,
      Measure.restrict_apply_univ, volume_localClosedCube 0 hw.le,
      ENNReal.toReal_ofReal (pow_nonneg hw.le _)]
  have hExact (i : ι) :
      Integrable (fun n : ℕ ↦ (n : ℝ)) (P i) ∧
        (∫ n : ℕ, (n : ℝ) ∂P i) = (b i).density * w ^ 3 := by
    let X := localTorusPositionLift (b i).side ⁻¹' Q
    have hX : MeasurableSet X := (measurePreserving_localTorusPositionLift (b i).side).measurable
      (measurableSet_localHalfOpenCube 0 w)
    have h := integral_canonicalTerminalNumberLaw (b i) (v i) (T i) (hZ i) hX
    rw [torusVolume_localHalfOpenCube (b i) 0 hw.le (hSub i)] at h
    exact h
  have hLimit := integral_cartesianCoherentCountMixture_of_pointIntensity ρ hφ h₂ hPoint
  change Integrable (fun n : ℕ ↦ (n : ℝ)) P₀ ∧ (∫ n : ℕ, (n : ℝ) ∂P₀) = _ at hLimit
  rw [hVol] at hLimit
  have hConv := tendsto_integral_natCast_of_atoms_of_numberTail P P₀
    (fun i ↦ (hExact i).1) hLimit.1 hAtom hTail
  rw [hLimit.2] at hConv
  have hConv' := (hDensity.mul (tendsto_const_nhds (x := w ^ 3))).congr'
    (.of_forall fun i ↦ (hExact i).2.symm)
  exact mul_right_cancel₀ (pow_ne_zero 3 hw.ne') (tendsto_nhds_unique hConv hConv')

end
end BoseEinstein
