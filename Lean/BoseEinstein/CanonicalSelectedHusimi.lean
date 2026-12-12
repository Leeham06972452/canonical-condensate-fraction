import BoseEinstein.FiniteModeHusimiFrame
import BoseEinstein.SectorModeMeasurement
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Joint Husimi outcomes of selected physical Fourier modes

The canonical occupation basis splits into a finite tuple of retained
counts and a finitely supported exterior occupation. Exterior amplitudes
are traced out before mixing the physical spectral states.
-/

namespace BoseEinstein

open MeasureTheory Filter Set
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace

noncomputable section

/-- The measured counts in a fixed particle sector have a finite range. -/
abbrev SelectedModeCounts (N : ℕ) (S : Finset Mode) := (j : S) → Fin (N + 1)

private theorem occupation_count_le_total {N : ℕ} (n : Occupation N) (k : Mode) : n.counts k ≤ N := by
  have h := (Finsupp.add_sum_erase' n.counts k (fun _ t ↦ t) (fun _ ↦ rfl)).trans n.total
  exact (Nat.le_add_right _ _).trans_eq h

/-- Split a physical occupation into its exterior counts and its finite
array of measured counts. -/
def selectedOccupationIndex {N : ℕ} (S : Finset Mode) (n : Occupation N) :
    (Mode →₀ ℕ) × SelectedModeCounts N S :=
  (n.counts.filter (· ∉ S), fun j ↦ ⟨n.counts j, Nat.lt_succ_of_le (occupation_count_le_total n j)⟩)

theorem selectedOccupationIndex_injective {N : ℕ} (S : Finset Mode) :
    Function.Injective (selectedOccupationIndex (N := N) S) := by
  intro n m h
  have hCounts : n.counts = m.counts := by
    ext k
    by_cases hk : k ∈ S
    · exact congrArg Fin.val (congrFun (congrArg Prod.snd h) ⟨k, hk⟩)
    · have hx := DFunLike.congr_fun (congrArg Prod.fst h) k
      simpa only [selectedOccupationIndex, Finsupp.filter_apply, ite_eq_left hk] using hx
  cases n
  cases m
  simp_all

/-- The exterior and retained occupation numbers exhaust the physical
particle number. -/
theorem selectedOccupationIndex_total {N : ℕ} (S : Finset Mode) (n : Occupation N) :
    (selectedOccupationIndex S n).1.sum (fun _ t ↦ t) +
      ∑ j : S, ((selectedOccupationIndex S n).2 j : ℕ) = N := by
  classical
  let f := n.counts.filter (· ∈ S)
  let g := n.counts.filter (· ∉ S)
  have hSupport : f.support ⊆ S := by
    intro k hk
    change k ∈ (n.counts.filter (fun j ↦ j ∈ S)).support at hk
    rw [Finsupp.support_filter] at hk
    exact (Finset.mem_filter.mp hk).2
  have hsum : f.sum (fun _ t ↦ t) = ∑ j : S, n.counts j := by
    rw [Finsupp.sum_of_support_subset f hSupport _ (fun _ _ ↦ rfl), Finset.sum_coe_sort S n.counts]
    refine Finset.sum_congr rfl (fun k hk ↦ ?_)
    simp [f, hk]
  change g.sum (fun _ t ↦ t) + ∑ j : S, n.counts j = N
  rw [← hsum, ← Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
    add_comm g f, Finsupp.filter_add_filter_not]
  exact n.total

/-- The vector corresponding to a retained and exterior occupation in the
canonical Hilbert space. Incompatible total counts give the zero vector. -/
def selectedOccupationVector (b : Box) (S : Finset Mode)
    (q : (Mode →₀ ℕ) × SelectedModeCounts b.particles S) : BosonicL2 b :=
  Function.extend (selectedOccupationIndex S) (occupationBasis b) (fun _ ↦ 0) q

@[simp] theorem selectedOccupationVector_index (b : Box) (S : Finset Mode) (n : Occupation b.particles) :
    selectedOccupationVector b S (selectedOccupationIndex S n) = occupationBasis b n :=
  (selectedOccupationIndex_injective S).extend_apply _ _ n

theorem selectedOccupationVector_of_not_range (b : Box) (S : Finset Mode)
    (q : (Mode →₀ ℕ) × SelectedModeCounts b.particles S) (hq : q ∉ range (selectedOccupationIndex S)) :
    selectedOccupationVector b S q = 0 :=
  Function.extend_apply' _ _ q hq

private theorem selectedModeCounts_val_injective {N : ℕ} {S : Finset Mode} :
    Function.Injective (fun a : SelectedModeCounts N S ↦ fun j ↦ (a j : ℕ)) := by
  intro a d h
  funext j
  exact Fin.ext (congrFun h j)

/-- Coherent analyzing vector with a fixed exterior number configuration. -/
def selectedHusimiAnalyzer (b : Box) (S : Finset Mode) (e : Mode →₀ ℕ) (z : S → ℂ) : BosonicL2 b :=
  ∑ a : SelectedModeCounts b.particles S,
    finiteHusimiCoefficient (fun j ↦ (a j : ℕ)) z • selectedOccupationVector b S (e, a)

theorem selectedHusimiAnalyzer_overlap (b : Box) (S : Finset Mode) (e : Mode →₀ ℕ)
    (z : S → ℂ) (ψ : BosonicL2 b) :
    ⟪selectedHusimiAnalyzer b S e z, ψ⟫_ℂ =
      finiteHusimiAmplitude (fun a : SelectedModeCounts b.particles S ↦ fun j ↦ (a j : ℕ))
        (fun a ↦ ⟪selectedOccupationVector b S (e, a), ψ⟫_ℂ) z := by
  simp only [selectedHusimiAnalyzer, finiteHusimiAmplitude, sum_inner]
  refine Finset.sum_congr rfl (fun a _ ↦ ?_)
  exact inner_smul_left (𝕜 := ℂ) (selectedOccupationVector b S (e, a)) ψ _

/-- The outcome density of a physical canonical vector after tracing over
all exterior occupations. -/
def selectedHusimiVectorDensity (b : Box) (S : Finset Mode) (ψ : BosonicL2 b) (z : S → ℂ) : ℝ≥0∞ :=
  ∑' e : Mode →₀ ℕ, ENNReal.ofReal (‖⟪selectedHusimiAnalyzer b S e z, ψ⟫_ℂ‖ ^ 2)

theorem measurable_selectedHusimiVectorDensity (b : Box) (S : Finset Mode) (ψ : BosonicL2 b) :
    Measurable (selectedHusimiVectorDensity b S ψ) := by
  apply Measurable.tsum
  intro e
  simp_rw [selectedHusimiAnalyzer_overlap]
  exact ((continuous_finiteHusimiAmplitude _ _).norm.pow 2).measurable.ennreal_ofReal

/-- Joint Husimi resolution of the identity for the actual canonical wave,
including all exterior occupation slots. -/
theorem lintegral_selectedHusimiVectorDensity (b : Box) (S : Finset Mode) (ψ : BosonicL2 b) :
    (∫⁻ z, selectedHusimiVectorDensity b S ψ z) = ENNReal.ofReal (‖ψ‖ ^ 2) := by
  let C (q : (Mode →₀ ℕ) × SelectedModeCounts b.particles S) :=
    ENNReal.ofReal (‖⟪selectedOccupationVector b S q, ψ⟫_ℂ‖ ^ 2)
  have hSubset : Function.support C ⊆ range (selectedOccupationIndex S) := by
    intro q hq
    by_contra hn
    change C q ≠ 0 at hq
    exact hq (by simp [C, selectedOccupationVector_of_not_range b S q hn])
  have hMeas (e : Mode →₀ ℕ) : Measurable (fun z ↦ ENNReal.ofReal (‖⟪selectedHusimiAnalyzer b S e z, ψ⟫_ℂ‖ ^ 2)) := by
    simp_rw [selectedHusimiAnalyzer_overlap]
    exact ((continuous_finiteHusimiAmplitude _ _).norm.pow 2).measurable.ennreal_ofReal
  unfold selectedHusimiVectorDensity
  rw [lintegral_tsum (fun e ↦ (hMeas e).aemeasurable)]
  have hFrame (e : Mode →₀ ℕ) :
      (∫⁻ z, ENNReal.ofReal (‖⟪selectedHusimiAnalyzer b S e z, ψ⟫_ℂ‖ ^ 2)) = ∑' a, C (e, a) := by
    simp_rw [selectedHusimiAnalyzer_overlap]
    rw [lintegral_finiteHusimiAmplitude_norm_sq _ selectedModeCounts_val_injective, tsum_fintype]
    exact ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)
  simp_rw [hFrame]
  rw [← ENNReal.tsum_prod', ← (selectedOccupationIndex_injective S).tsum_eq hSubset]
  simp only [C, selectedOccupationVector_index, ← HilbertBasis.repr_apply_apply]
  have hS : HasSum (fun n ↦ ‖(occupationBasis b).repr ψ n‖ ^ 2) (‖ψ‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] using
      lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) ((occupationBasis b).repr ψ)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hS.summable, hS.tsum_eq]

variable {b : Box} {v : Interaction}

/-- The joint Husimi density of a physical canonical spectral state. -/
def SectorSpectralTrial.selectedHusimiDensity (s : SectorSpectralTrial b v) (S : Finset Mode)
    (z : S → ℂ) : ℝ≥0∞ :=
  ∑' i, ENNReal.ofReal (s.weight i) * selectedHusimiVectorDensity b S (formEmbedding b v (s.state i)) z

theorem SectorSpectralTrial.selectedHusimiDensity_eq_support (s : SectorSpectralTrial b v) (S : Finset Mode)
    (z : S → ℂ) : s.selectedHusimiDensity S z =
      ∑' i : Function.support s.weight,
        ENNReal.ofReal (s.weight i) * selectedHusimiVectorDensity b S (formEmbedding b v (s.state i)) z := by
  unfold SectorSpectralTrial.selectedHusimiDensity
  symm
  apply (Subtype.val_injective (p := fun i ↦ i ∈ Function.support s.weight)).tsum_eq
    (f := fun i ↦ ENNReal.ofReal (s.weight i) *
      selectedHusimiVectorDensity b S (formEmbedding b v (s.state i)) z)
  intro i hi
  by_contra hn
  have hw : s.weight i = 0 := by
    by_contra h
    exact hn ⟨⟨i, h⟩, rfl⟩
  exact hi (by simp [hw])

theorem SectorSpectralTrial.measurable_selectedHusimiDensity (s : SectorSpectralTrial b v) (S : Finset Mode) :
    Measurable (s.selectedHusimiDensity S) := by
  let : Countable (Function.support s.weight) := s.weight_sum.summable.countable_support.to_subtype
  rw [funext (s.selectedHusimiDensity_eq_support S)]
  exact Measurable.tsum (fun i ↦ measurable_const.mul (measurable_selectedHusimiVectorDensity b S _))

/-- Physical joint Husimi outcome measure on the selected plane-wave modes. -/
def SectorSpectralTrial.selectedHusimiMeasure (s : SectorSpectralTrial b v) (S : Finset Mode) :
    Measure (S → ℂ) := volume.withDensity (s.selectedHusimiDensity S)

instance (s : SectorSpectralTrial b v) (S : Finset Mode) : IsProbabilityMeasure (s.selectedHusimiMeasure S) where
  measure_univ := by
    let : Countable (Function.support s.weight) := s.weight_sum.summable.countable_support.to_subtype
    rw [SectorSpectralTrial.selectedHusimiMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    simp_rw [s.selectedHusimiDensity_eq_support]
    rw [lintegral_tsum (β := Function.support s.weight)
      (f := fun i z ↦ ENNReal.ofReal (s.weight i) *
        selectedHusimiVectorDensity b S (formEmbedding b v (s.state i)) z)
      (fun i ↦ (measurable_const.mul
      (measurable_selectedHusimiVectorDensity b S (formEmbedding b v (s.state i)))).aemeasurable)]
    have h (i : Function.support s.weight) :
        (∫⁻ z, ENNReal.ofReal (s.weight i) *
          selectedHusimiVectorDensity b S (formEmbedding b v (s.state i)) z) = ENNReal.ofReal (s.weight i) := by
      have hNorm : ‖formEmbedding b v (s.state i)‖ = 1 := s.orthonormal_state.norm_eq_one i
      rw [lintegral_const_mul'' _ (measurable_selectedHusimiVectorDensity b S _).aemeasurable,
        lintegral_selectedHusimiVectorDensity, hNorm, one_pow,
        ENNReal.ofReal_one, mul_one]
    simp_rw [h]
    rw [(Subtype.val_injective (p := fun i ↦ i ∈ Function.support s.weight)).tsum_eq
      (f := fun i ↦ ENNReal.ofReal (s.weight i)) (by
        intro i hi
        by_contra hn
        have hz : s.weight i = 0 := by
          by_contra hh
          exact hn ⟨⟨i, hh⟩, rfl⟩
        exact hi (by simp [hz])),
      ← ENNReal.ofReal_tsum_of_nonneg s.weight_nonneg s.weight_sum.summable,
      s.weight_sum.tsum_eq, ENNReal.ofReal_one]

end
end BoseEinstein
