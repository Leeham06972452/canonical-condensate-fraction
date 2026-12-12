import BoseEinstein.ExchangeFillingAuxiliaryIntensity
import BoseEinstein.FockHusimiSpectralInput
import BoseEinstein.ExchangeFillingManyChartSpectralBasis

/-! The Fock spectral position law resolved into its actual normalized columns. -/

namespace BoseEinstein

open MeasureTheory Set
open scoped Classical ENNReal
noncomputable section

variable {L : SideLength} {v : Interaction}

/-- The actual full spectral index is countable, by the canonical configuration bases. -/
theorem FockSpectralTrial.countable_fullSpectralIndex (s : FockSpectralTrial L v) : Countable s.FullSpectralIndex := by
  let (n : {n : ℕ // 0 < s.numberWeight n}) : Countable (s.sector n.val n.property).Index := by
    obtain ⟨W, _, hW, hEmbed⟩ := s.exists_configurationSpectralBasis n.val
    let : Countable W := hW
    obtain ⟨e, _⟩ := hEmbed n.property
    exact e.injective.countable
  infer_instance

/-- The original Fock particle mean is unchanged by resolving the sector eigenvectors. -/
theorem FockSpectralTrial.fullSpectralWeight_count_hasSum (s : FockSpectralTrial L v) :
    HasSum (fun i : s.FullSpectralIndex ↦ s.fullSpectralWeight i * (i.1.val : ℝ)) s.meanParticles := by
  let g (n : ℕ) := s.numberWeight n * (n : ℝ)
  have hKeep : Function.support g ⊆ Set.range (fun n : {n : ℕ // 0 < s.numberWeight n} ↦ n.val) := by
    intro n hn
    have hPos : 0 < s.numberWeight n := lt_of_le_of_ne (s.numberWeight_nonneg n) (fun h ↦
      hn (show g n = 0 by simp [g, ← h]))
    exact ⟨⟨n, hPos⟩, rfl⟩
  have hSub := s.number_summable.subtype (fun n ↦ 0 < s.numberWeight n)
  have hSum : HasSum (fun n : {n : ℕ // 0 < s.numberWeight n} ↦ g n.val) s.meanParticles := by
    change HasSum _ (∑' n, g n)
    rw [← Subtype.val_injective.tsum_eq hKeep]
    exact hSub.hasSum
  refine hasSum_sigma_of_nonneg_rows
    (fun i ↦ mul_nonneg (s.fullSpectralWeight_nonneg i) (Nat.cast_nonneg _)) (fun n ↦ ?_) hSum
  have h := ((s.sector n.val n.property).weight_sum.mul_left (s.numberWeight n.val)).mul_right (n.val : ℝ)
  simpa only [g, FockSpectralTrial.fullSpectralWeight, mul_one] using h

/-- The normalized incident position density of one genuine Fock spectral label. -/
def FockSpectralTrial.fullSpectralPositionLaw (s : FockSpectralTrial L v) (i : s.FullSpectralIndex) :
    Measure (CoherentPositionConfiguration (Torus L)) :=
  let b : Box := ⟨i.1.val, L⟩
  let f := (formEmbedding b v ((s.sector i.1.val i.1.property).state i.2)).val
  Measure.map (Sigma.mk b.particles) ((volume : Measure (Configuration b)).withDensity
    (fun x ↦ ENNReal.ofReal (‖f x‖ ^ 2)))

set_option backward.isDefEq.respectTransparency false in
instance (s : FockSpectralTrial L v) (i : s.FullSpectralIndex) : IsProbabilityMeasure (s.fullSpectralPositionLaw i) := by
  refine ⟨?_⟩
  let f := (formEmbedding ⟨i.1.val, L⟩ v ((s.sector i.1.val i.1.property).state i.2)).val
  rw [FockSpectralTrial.fullSpectralPositionLaw, Measure.map_apply (measurable_coherentPosition_mk _)
    MeasurableSet.univ, Set.preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  change (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2)) = 1
  rw [← ofReal_integral_eq_lintegral_ofReal ((Lp.memLp f).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))
    (Filter.Eventually.of_forall (fun _ ↦ sq_nonneg _)), integral_lp_norm_sq]
  have h : ‖f‖ = 1 := (s.sector i.1.val i.1.property).orthonormal_state.norm_eq_one i.2
  norm_num [h]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 950000 in
/-- The canonical stationary Fock position measure is the weighted sum
of the exact position laws from its full spectral input. -/
theorem FockSpectralTrial.exchangePositionMeasure_eq_fullSpectralPositionLaw (s : FockSpectralTrial L v) :
    s.exchangePositionMeasure = Measure.sum (fun i : s.FullSpectralIndex ↦
      ENNReal.ofReal (s.fullSpectralWeight i) • s.fullSpectralPositionLaw i) := by
  ext S hS
  let T (n : ℕ) : ℝ≥0∞ := (if hn : 0 < s.numberWeight n then ENNReal.ofReal (s.numberWeight n) •
    Measure.map (Sigma.mk n) (s.sector n hn).exchangePositionMeasure else 0 :
    Measure (CoherentPositionConfiguration (Torus L))) S
  have hSub : Function.support T ⊆ Set.range (fun n : {n : ℕ // 0 < s.numberWeight n} ↦ n.val) := by
    intro n hn
    by_cases hp : 0 < s.numberWeight n
    · exact ⟨⟨n, hp⟩, rfl⟩
    · simp [Function.mem_support, T, hp] at hn
  rw [FockSpectralTrial.exchangePositionMeasure, Measure.sum_apply _ hS, Measure.sum_apply _ hS, ENNReal.tsum_sigma']
  change (∑' n : ℕ, T n) = _
  rw [← Subtype.val_injective.tsum_eq hSub]
  apply tsum_congr
  intro n
  let e := s.sector n.val n.property
  let f (i : e.Index) := (formEmbedding ⟨n.val, L⟩ v (e.state i)).val
  let d (i : e.Index) (x : Configuration ⟨n.val, L⟩) := ENNReal.ofReal (‖f i x‖ ^ 2)
  have hd (i : e.Index) : Measurable (d i) := ((Lp.stronglyMeasurable (f i)).measurable.norm.pow_const 2).ennreal_ofReal
  have hLaw : e.exchangePositionMeasure = Measure.sum (fun i : e.Index ↦ ENNReal.ofReal (e.weight i) •
      ((volume : Measure (Configuration ⟨n.val, L⟩)).withDensity (d i))) := by
    unfold SectorSpectralTrial.exchangePositionMeasure spectralSpatialMeasure
    congr 1
    funext i
    simp_rw [ENNReal.ofReal_mul (e.weight_nonneg i)]
    exact withDensity_smul _ (hd i)
  dsimp only [T]
  rw [dite_eq_left n.property]
  change (ENNReal.ofReal (s.numberWeight n.val) • Measure.map (Sigma.mk n.val) e.exchangePositionMeasure) S = _
  rw [hLaw, Measure.map_sum (measurable_coherentPosition_mk _).aemeasurable, Measure.smul_apply, smul_eq_mul,
    Measure.sum_apply _ hS, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro i
  rw [Measure.map_smul _ (measurable_coherentPosition_mk _).aemeasurable, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
    FockSpectralTrial.fullSpectralWeight, ENNReal.ofReal_mul (s.numberWeight_nonneg _), mul_assoc]
  rfl

end
end BoseEinstein
