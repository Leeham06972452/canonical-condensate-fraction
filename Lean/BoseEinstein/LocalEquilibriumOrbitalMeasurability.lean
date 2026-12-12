import BoseEinstein.CartesianFockExponential
import BoseEinstein.RootPartialInnerProduct
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! # Jointly measurable amplitudes as local Hilbert-space orbitals -/

namespace BoseEinstein

open Filter MeasureTheory MeasurableSpace Set Topology TopologicalSpace
open scoped ENNReal InnerProductSpace
open private cartesianCutVolume memLp_cartesianCoherentAmplitude
  from BoseEinstein.CanonicalTerminalCoherentProjection
open private measurable_cartesianCutOrbital integrable_cartesianCutOrbital_sq
  from BoseEinstein.CartesianFockExponential

noncomputable section

set_option maxHeartbeats 1000000

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {ν : Measure X}

/-- Interpret each square-integrable section of a random field in the local
one-particle Hilbert space. -/
def squareIntegrableAmplitude (φ : Ω → X → ℂ)
    (h₂ : ∀ a, MemLp (φ a) 2 ν) (a : Ω) : Lp ℂ 2 ν :=
  (h₂ a).toLp (φ a)

private theorem measurable_of_dist_const {E : Type*} [MetricSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {f : Ω → E}
    (h : ∀ v : E, Measurable (fun a ↦ dist (f a) v)) : Measurable f := by
  classical
  refine measurable_of_isOpen fun U hU ↦ ?_
  have hballs : ∀ v ∈ U, ∃ r : ℝ, 0 < r ∧ Metric.ball v r ⊆ U := Metric.isOpen_iff.mp hU
  choose! r hr hsub using hballs
  obtain ⟨s, hs, hsc, hCover⟩ := countable_cover_nhdsWithin
    (s := U) (f := fun v ↦ Metric.ball v (r v))
    (fun v hv ↦ mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ (hr v hv)))
  have hEq : U = ⋃ v ∈ s, Metric.ball v (r v) :=
    Subset.antisymm hCover (iUnion₂_subset fun v hv ↦ hsub v (hs hv))
  rw [hEq]
  simp only [preimage_iUnion]
  exact MeasurableSet.biUnion hsc (fun v _ ↦ (h v) measurableSet_Iio)

/-- Joint measurability and square-integrable sections yield a strongly
measurable local orbital, without a uniform sample norm bound. -/
theorem stronglyMeasurable_squareIntegrableAmplitude [CountablyGenerated X] [SFinite ν]
    {φ : Ω → X → ℂ} (hφ : Measurable (fun p : Ω × X ↦ φ p.1 p.2))
    (h₂ : ∀ a, MemLp (φ a) 2 ν) :
    StronglyMeasurable (squareIntegrableAmplitude φ h₂) := by
  let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let _ : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let _ : MeasurableSpace (Lp ℂ 2 ν) := borel _
  let _ : BorelSpace (Lp ℂ 2 ν) := ⟨rfl⟩
  apply Measurable.stronglyMeasurable
  apply measurable_of_dist_const
  intro v
  let G (p : Ω × X) : ℝ≥0∞ := ‖φ p.1 p.2 - v p.2‖ₑ ^ (2 : ℕ)
  have hV : Measurable (fun p : Ω × X ↦ v p.2) :=
    (Lp.stronglyMeasurable v).measurable.comp measurable_snd
  have hG : Measurable G := (hφ.sub hV).enorm.pow_const _
  have hgi : Measurable (fun a ↦ ∫⁻ x, G (a, x) ∂ν) := hG.lintegral_prod_right'
  have hEq (a : Ω) : dist (squareIntegrableAmplitude φ h₂ a) v =
      Real.sqrt ((∫⁻ x, G (a, x) ∂ν).toReal) := by
    have hI : (∫⁻ x, G (a, x) ∂ν) =
        ENNReal.ofReal (‖squareIntegrableAmplitude φ h₂ a - v‖ ^ 2) := by
      rw [← lintegral_sq_enorm_Lp_eq]
      apply lintegral_congr_ae
      filter_upwards [Lp.coeFn_sub (squareIntegrableAmplitude φ h₂ a) v, (h₂ a).coeFn_toLp]
        with x hx hxa
      change ‖φ a x - v x‖ₑ ^ (2 : ℕ) = ‖(squareIntegrableAmplitude φ h₂ a - v) x‖ₑ ^ (2 : ℕ)
      change squareIntegrableAmplitude φ h₂ a x = φ a x at hxa
      rw [hx, Pi.sub_apply, hxa]
    rw [dist_eq_norm, hI, ENNReal.toReal_ofReal (sq_nonneg _),
      Real.sqrt_sq (norm_nonneg _)]
  simpa only [hEq] using hgi.ennreal_toReal.sqrt

section Coherent

variable (Q : Set (Fin 3 → ℝ))

private theorem cartesianCoherentFockVector_congr_ae
    {f g : (Fin 3 → ℝ) → ℂ} (hf : Measurable f) (hg : Measurable g)
    (hf₂ : Integrable (fun x ↦ ‖f x‖ ^ 2) (cartesianCutVolume Q))
    (hg₂ : Integrable (fun x ↦ ‖g x‖ ^ 2) (cartesianCutVolume Q))
    (hfg : f =ᵐ[cartesianCutVolume Q] g) :
    cartesianCoherentFockVector hf hf₂ = cartesianCoherentFockVector hg hg₂ := by
  have hν : coherentIntensity (cartesianCutVolume Q) f =
      coherentIntensity (cartesianCutVolume Q) g :=
    withDensity_congr_ae (hfg.mono fun x hx ↦ congrArg (fun c : ℂ ↦ ENNReal.ofReal (‖c‖ ^ 2)) hx)
  apply lp.ext
  funext n
  change cartesianCoherentSector hf hf₂ n = cartesianCoherentSector hg hg₂ n
  apply Lp.ext
  have hCoords : ∀ᵐ X ∂Measure.pi (fun _ : Fin n ↦ cartesianCutVolume Q),
      ∀ i, f (X i) = g (X i) :=
    ae_all_iff.mpr fun i ↦
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin n ↦ cartesianCutVolume Q) i).ae hfg
  filter_upwards [(memLp_cartesianCoherentAmplitude hf hf₂ n).coeFn_toLp,
    (memLp_cartesianCoherentAmplitude hg hg₂ n).coeFn_toLp, hCoords] with x hF hG hX
  rw [show cartesianCoherentSector hf hf₂ n x = _ from hF,
    show cartesianCoherentSector hg hg₂ n x = _ from hG, coherentSectorAmplitude,
    coherentSectorAmplitude, hν]
  simp_rw [hX]

/-- The normalized exponential vector of an orbital equals the coherent
position vector for any square-integrable representative of that orbital. -/
theorem weylCoherentVector_cartesianFockExponential_eq
    {u : CartesianCutOrbital Q} {f : (Fin 3 → ℝ) → ℂ} (hf : Measurable f)
    (hf₂ : Integrable (fun x ↦ ‖f x‖ ^ 2) (cartesianCutVolume Q))
    (hu : (u : (Fin 3 → ℝ) → ℂ) =ᵐ[cartesianCutVolume Q] f) :
    weylCoherentVector (cartesianFockExponential Q) u = cartesianSymmetricCoherentVector Q hf hf₂ := by
  have hExp : Complex.exp (-⟪u, u⟫_ℂ / 2) = (Real.exp (-(‖u‖ ^ 2 / 2)) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_exp, Complex.ofReal_neg,
      Complex.ofReal_div, Complex.ofReal_pow]
    norm_num [neg_div]
  rw [weylCoherentVector, cartesianFockExponential, hExp, smul_smul, ← Complex.ofReal_mul,
    ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one, one_smul]
  apply Subtype.ext
  exact cartesianCoherentFockVector_congr_ae Q (measurable_cartesianCutOrbital Q u) hf
    (integrable_cartesianCutOrbital_sq Q u) hf₂ hu

/-- Vector expectations depend continuously on their vector in the
expectation norm. -/
theorem continuous_vectorExpectation {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    Continuous (vectorExpectation (H := H)) := by
  unfold vectorExpectation
  exact (ContinuousLinearMap.compL ℂ (H →L[ℂ] H) H ℂ).continuous₂.comp
    ((innerSL ℂ).continuous.prodMk (ContinuousLinearMap.apply ℂ H).continuous)

/-- A jointly measurable square-integrable random field gives a Bochner
integrable family of normalized position coherent states on the sharp cut. -/
theorem integrable_cartesianCoherentFock_expectation
    (ρ : Measure Ω) [IsFiniteMeasure ρ] {φ : Ω → (Fin 3 → ℝ) → ℂ}
    (hφ : Measurable (fun p : Ω × (Fin 3 → ℝ) ↦ φ p.1 p.2))
    (h₂ : ∀ a, Integrable (fun x ↦ ‖φ a x‖ ^ 2) (cartesianCutVolume Q)) :
    Integrable (fun a ↦ vectorExpectation (cartesianCoherentFockVector
      (hφ.comp measurable_prodMk_left) (h₂ a))) ρ := by
  let hLp (a : Ω) : MemLp (φ a) 2 (cartesianCutVolume Q) :=
    (memLp_two_iff_integrable_sq_norm (hφ.comp measurable_prodMk_left).aestronglyMeasurable).mpr (h₂ a)
  let U := squareIntegrableAmplitude φ hLp
  let C (u : CartesianCutOrbital Q) := weylCoherentVector (cartesianFockExponential Q) u
  have hU : StronglyMeasurable U := stronglyMeasurable_squareIntegrableAmplitude hφ hLp
  have hC : Continuous C := by
    unfold C weylCoherentVector
    have h : Continuous (fun u : CartesianCutOrbital Q ↦ Complex.exp (-⟪u, u⟫_ℂ / 2)) := by fun_prop
    exact h.smul (continuous_weylExponential _ (inner_cartesianFockExponential Q))
  have hEq (a : Ω) : (C (U a) : CartesianCutFock Q) =
      cartesianCoherentFockVector (hφ.comp measurable_prodMk_left) (h₂ a) :=
    congrArg Subtype.val (weylCoherentVector_cartesianFockExponential_eq Q
      (hφ.comp measurable_prodMk_left) (h₂ a) (hLp a).coeFn_toLp)
  have hV : StronglyMeasurable (fun a ↦ cartesianCoherentFockVector
      (hφ.comp measurable_prodMk_left) (h₂ a)) := by
    rw [← funext hEq]
    exact (continuous_subtype_val.comp hC).comp_stronglyMeasurable hU
  refine (integrable_const (1 : ℝ)).mono' ?_ (.of_forall fun a ↦ ?_)
  · exact continuous_vectorExpectation.comp_aestronglyMeasurable hV.aestronglyMeasurable
  · exact (norm_vectorExpectation_le _).trans (by simp [norm_cartesianCoherentFockVector])

end Coherent

end
end BoseEinstein
