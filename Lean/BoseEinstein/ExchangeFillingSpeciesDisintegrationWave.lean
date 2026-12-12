import BoseEinstein.ExchangeFillingFockReblockingWave
import BoseEinstein.IdealAnnulusPhysicalCellTrace

/-!
# Disintegrating labelled position waves by their species

The product measure on the disjoint species spaces is the sum of its
assignment measures. The corresponding pullbacks on L² preserve the
norm and read each assignment with its own species coordinates.
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
  {X : S → Type*} [∀ s, MeasurableSpace (X s)] (μ : ∀ s, Measure (X s))
  [∀ s, IsFiniteMeasure (μ s)]

/-- The single-position measure on the disjoint union of species. -/
def exchangeSpeciesSumMeasure : Measure (Σ s, X s) := ∑ s, (μ s).map (Sigma.mk s)

omit [Fintype S] in
private theorem measurable_speciesMk (s : S) : Measurable (Sigma.mk s : X s → Σ s, X s) :=
  Measurable.of_le_map (iInf_le _ s)

instance exchangeSpeciesSumMeasure_finite : IsFiniteMeasure (exchangeSpeciesSumMeasure μ) := by
  constructor
  rw [exchangeSpeciesSumMeasure, Measure.finsetSum_apply]
  exact ENNReal.sum_lt_top.mpr fun s _ ↦ by
    rw [Measure.map_apply (measurable_speciesMk s) MeasurableSet.univ, preimage_univ]
    exact measure_lt_top _ _

/-- Embed an assignment's separate position variables into the tagged
configuration space. -/
def exchangeAssignmentInjection (a : I → S) (x : ExchangeAssignmentPositions X a) : I → Σ s, X s :=
  fun i ↦ ⟨a i, x i⟩

omit [Fintype I] [DecidableEq I] [Fintype S] in
private theorem measurable_exchangeAssignmentInjection (a : I → S) :
    Measurable (exchangeAssignmentInjection (X := X) a) :=
  Measurable.of_eval fun i ↦ (measurable_speciesMk (a i)).comp (measurable_pi_apply i)

/-- The tagged product measure splits exactly into the assignment volume
measures, including when different species use different tori. -/
theorem exchangeSpeciesSumMeasure_pi :
    (Measure.pi fun _ : I ↦ exchangeSpeciesSumMeasure μ) =
      ∑ a : I → S, (Measure.pi fun i ↦ μ (a i)).map (exchangeAssignmentInjection a) := by
  apply Measure.pi_eq
  intro r hr
  rw [Measure.finsetSum_apply]
  calc
    _ = ∑ a : I → S, ∏ i, μ (a i) (Sigma.mk (a i) ⁻¹' r i) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Measure.map_apply (measurable_exchangeAssignmentInjection a) (MeasurableSet.univ_pi hr)]
      have hPre : exchangeAssignmentInjection (X := X) a ⁻¹' (univ.pi r) =
          univ.pi (fun i ↦ Sigma.mk (a i) ⁻¹' r i) := by
        ext x
        simp only [mem_preimage, mem_univ_pi, exchangeAssignmentInjection]
      rw [hPre, Measure.pi_pi]
    _ = ∏ i, ∑ s, μ s (Sigma.mk s ⁻¹' r i) :=
      (Fintype.prod_sum (fun i s ↦ μ s (Sigma.mk s ⁻¹' r i))).symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i _
      rw [exchangeSpeciesSumMeasure, Measure.finsetSum_apply]
      exact Finset.sum_congr rfl fun s _ ↦
        (Measure.map_apply (measurable_speciesMk s) (hr i)).symm

private theorem exchangeAssignment_map_le (a : I → S) :
    (Measure.pi fun i ↦ μ (a i)).map (exchangeAssignmentInjection a) ≤
      (Measure.pi fun _ : I ↦ exchangeSpeciesSumMeasure μ) := by
  rw [exchangeSpeciesSumMeasure_pi μ]
  exact Finset.single_le_sum
    (fun b _ ↦ show (0 : Measure (I → Σ s, X s)) ≤
      (Measure.pi fun i ↦ μ (b i)).map (exchangeAssignmentInjection b) from Measure.zero_le _)
    (Finset.mem_univ a)

private theorem exchangeAssignment_quasiMeasurePreserving (a : I → S) :
    Measure.QuasiMeasurePreserving (exchangeAssignmentInjection a) (Measure.pi fun i ↦ μ (a i))
      (Measure.pi fun _ : I ↦ exchangeSpeciesSumMeasure μ) :=
  ⟨measurable_exchangeAssignmentInjection a, (exchangeAssignment_map_le μ a).absolutelyContinuous⟩

local notation "TaggedWave" => Lp ℂ 2 (Measure.pi fun _ : I ↦ exchangeSpeciesSumMeasure μ)

private theorem exchangeAssignment_memLp (u : TaggedWave) (a : I → S) :
    MemLp (fun x ↦ u (exchangeAssignmentInjection a x)) 2 (Measure.pi fun i ↦ μ (a i)) :=
  ((Lp.memLp u).mono_measure (exchangeAssignment_map_le μ a)).comp_of_map
    (measurable_exchangeAssignmentInjection a).aemeasurable

private def exchangeAssignmentWave (u : TaggedWave) (a : I → S) : ExchangeAssignmentL2 μ a :=
  (exchangeAssignment_memLp μ u a).toLp (fun x ↦ u (exchangeAssignmentInjection a x))

private theorem exchangeAssignmentWave_ae (u : TaggedWave) (a : I → S) :
    exchangeAssignmentWave μ u a =ᵐ[Measure.pi fun i ↦ μ (a i)] fun x ↦ u (exchangeAssignmentInjection a x) :=
  (exchangeAssignment_memLp μ u a).coeFn_toLp

/-- Disintegrate one labelled wave into the orthogonal family of its
species assignments. -/
def exchangeFillingAssignmentIsometry : TaggedWave →ₗᵢ[ℂ] ExchangeLabelledWaves (I := I) μ where
  toLinearMap :=
    { toFun := fun u ↦ ⟨exchangeAssignmentWave μ u, Memℓp.all _⟩
      map_add' := by
        intro u w
        apply lp.ext
        funext a
        apply Lp.ext
        filter_upwards [exchangeAssignmentWave_ae μ (u + w) a, exchangeAssignmentWave_ae μ u a,
          exchangeAssignmentWave_ae μ w a, Lp.coeFn_add (exchangeAssignmentWave μ u a) (exchangeAssignmentWave μ w a),
          (exchangeAssignment_quasiMeasurePreserving μ a).ae (Lp.coeFn_add u w)] with x h hx hy hz hsum
        change exchangeAssignmentWave μ (u + w) a x =
          (exchangeAssignmentWave μ u a + exchangeAssignmentWave μ w a) x
        rw [h, hz]
        change (u + w) (exchangeAssignmentInjection a x) =
          exchangeAssignmentWave μ u a x + exchangeAssignmentWave μ w a x
        exact hsum.trans (congrArg₂ (· + ·) hx.symm hy.symm)
      map_smul' := by
        intro c u
        apply lp.ext
        funext a
        apply Lp.ext
        filter_upwards [exchangeAssignmentWave_ae μ (c • u) a, exchangeAssignmentWave_ae μ u a,
          Lp.coeFn_smul c (exchangeAssignmentWave μ u a),
          (exchangeAssignment_quasiMeasurePreserving μ a).ae (Lp.coeFn_smul c u)] with x h hx hz hs
        change exchangeAssignmentWave μ (c • u) a x = (c • exchangeAssignmentWave μ u a) x
        rw [h, hz]
        change (c • u) (exchangeAssignmentInjection a x) = c • exchangeAssignmentWave μ u a x
        exact hs.trans (congrArg (c • ·) hx.symm) }
  norm_map' := by
    classical
    intro u
    let U : ExchangeLabelledWaves (I := I) μ := ⟨exchangeAssignmentWave μ u, Memℓp.all _⟩
    change ‖U‖ = ‖u‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have hNorm := lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by norm_num) U
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, tsum_fintype] at hNorm
    have hU := norm_toLp_complex_sq (Lp.memLp u)
    rw [Lp.toLp_coeFn] at hU
    have hIntegrable (a : I → S) :
        Integrable (fun x ↦ ‖u x‖ ^ 2) ((Measure.pi fun i ↦ μ (a i)).map (exchangeAssignmentInjection a)) :=
      ((Lp.memLp u).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).mono_measure (exchangeAssignment_map_le μ a)
    have hMeasure := congrArg (fun ν : Measure (I → Σ s, X s) ↦
      ∫ x, ‖u x‖ ^ 2 ∂ν) (exchangeSpeciesSumMeasure_pi (I := I) μ)
    rw [hNorm, hU, hMeasure, integral_finsetSum_measure (fun a _ ↦ hIntegrable a)]
    apply Finset.sum_congr rfl
    intro a _
    rw [integral_map (measurable_exchangeAssignmentInjection a).aemeasurable (hIntegrable a).aestronglyMeasurable]
    exact norm_toLp_complex_sq (exchangeAssignment_memLp μ u a)

/-- Each component of the disintegration is the actual position
restriction to the corresponding assignment. -/
theorem exchangeFillingAssignmentIsometry_ae (u : TaggedWave) (a : I → S) :
    exchangeFillingAssignmentIsometry μ u a =ᵐ[Measure.pi fun i ↦ μ (a i)]
      fun x ↦ u (exchangeAssignmentInjection a x) :=
  exchangeAssignmentWave_ae μ u a

/-- Permutation symmetry of the tagged positions becomes the exact
species-compatible symmetry used by the bosonic occupation reblocking. -/
theorem exchangeFillingAssignmentIsometry_mem_bosonic [DecidableEq S]
    (u : TaggedWave)
    (hSym : ∀ p : Equiv.Perm I, ∀ᵐ x ∂(Measure.pi fun _ : I ↦ exchangeSpeciesSumMeasure μ),
      u (x ∘ p) = u x) :
    exchangeFillingAssignmentIsometry μ u ∈ exchangeBosonicLabelled (I := I) μ := by
  change ∀ (a b : I → S) (p : Equiv.Perm I) (hp : b ∘ p = a),
    exchangeRelabelL2 μ a b p hp (exchangeAssignmentWave μ u a) = exchangeAssignmentWave μ u b
  intro a b p hp
  let e := exchangeRelabelPositions (X := X) a b p hp
  have hE := measurePreserving_exchangeRelabelPositions μ a b p hp
  have hInj (x : ExchangeAssignmentPositions X b) :
      exchangeAssignmentInjection a (e x) = exchangeAssignmentInjection b x ∘ p := by
    funext i
    have hi : b (p i) = a i := congrFun hp i
    change Sigma.mk (a i) (hi ▸ x (p i)) = Sigma.mk (b (p i)) (x (p i))
    apply Sigma.ext hi.symm
    rw [eqRec_eq_cast]
    exact cast_heq _ _
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (exchangeAssignmentWave μ u a) hE,
    hE.quasiMeasurePreserving.ae (exchangeAssignmentWave_ae μ u a),
    exchangeAssignmentWave_ae μ u b, (exchangeAssignment_quasiMeasurePreserving μ b).ae (hSym p)]
    with x hL hA hB hP
  change exchangeRelabelL2 μ a b p hp (exchangeAssignmentWave μ u a) x = exchangeAssignmentWave μ u b x
  change exchangeRelabelL2 μ a b p hp (exchangeAssignmentWave μ u a) x = exchangeAssignmentWave μ u a (e x) at hL
  change exchangeAssignmentWave μ u a (e x) = u (exchangeAssignmentInjection a (e x)) at hA
  change u (exchangeAssignmentInjection b x ∘ p) = u (exchangeAssignmentInjection b x) at hP
  rw [hL, hA, hB, hInj]
  exact hP

end
end BoseEinstein
