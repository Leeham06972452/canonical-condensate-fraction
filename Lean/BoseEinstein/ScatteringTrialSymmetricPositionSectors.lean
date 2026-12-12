import BoseEinstein.ScatteringTrialPositionGeneratorSectors
import BoseEinstein.ScatteringTrialSymmetricPolarization
import BoseEinstein.DeletionTransportSigmaEnvironment

/-!
# The generator determines each symmetrized position sector
-/

namespace BoseEinstein

open MeasureTheory Filter Set
open scoped ENNReal BigOperators

noncomputable section

variable {E : Type*} [MeasurableSpace E]

/-- The position measure restricted to the chosen particle count and
written in its labelled coordinates. -/
def scatteringPositionSector (μ : Measure (CoherentPositionConfiguration E)) (n : ℕ) :
    Measure (Fin n → E) := μ.comap (@Sigma.mk ℕ (fun i ↦ Fin i → E) n)

theorem scatteringPositionSector_map (μ : Measure (CoherentPositionConfiguration E)) (n : ℕ) :
    (scatteringPositionSector μ n).map (Sigma.mk n) = μ.restrict (positionSectorSet n) := by
  rw [scatteringPositionSector, (measurableEmbedding_deletionSigmaMk n).map_comap]
  have h : range (@Sigma.mk ℕ (fun i ↦ Fin i → E) n) = positionSectorSet n := by
    ext X
    rcases X with ⟨j, x⟩
    constructor
    · rintro ⟨y, hy⟩
      exact (congrArg Sigma.fst hy).symm
    · intro h
      change j = n at h
      subst j
      exact ⟨x, rfl⟩
  rw [h]

private theorem lintegral_scatteringPositionSector_diagonal_eq
    {μ ν : Measure (CoherentPositionConfiguration E)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ g : E → ℝ≥0∞, Measurable g → (∀ x, g x ≤ 1) →
      (∫⁻ X, ∏ i, g (X.2 i) ∂μ) = ∫⁻ X, ∏ i, g (X.2 i) ∂ν)
    (n : ℕ) {g : E → ℝ≥0∞} (hg : Measurable g) (hg₁ : ∀ x, g x ≤ 1) :
    (∫⁻ X : Fin n → E, ∏ i, g (X i) ∂scatteringPositionSector μ n) =
      ∫⁻ X : Fin n → E, ∏ i, g (X i) ∂scatteringPositionSector ν n := by
  let G (X : CoherentPositionConfiguration E) := ∏ i, g (X.2 i)
  have hG : Measurable G := by
    apply measurable_coherentPosition_of_sectors
    intro k
    change Measurable (fun X : Fin k → E ↦ ∏ i, g (X i))
    exact Finset.measurable_fun_prod _ (fun i _ ↦ hg.comp (measurable_pi_apply i))
  have ha (ξ : Measure (CoherentPositionConfiguration E)) :
      (∫⁻ X : Fin n → E, ∏ i, g (X i) ∂scatteringPositionSector ξ n) =
        ∫⁻ X in positionSectorSet n, G X ∂ξ := by
    rw [← scatteringPositionSector_map ξ n, lintegral_map hG (measurable_coherentPosition_mk n)]
  rw [ha μ, ha ν]
  exact lintegral_positionSector_diagonal_eq_of_generating h hg hg₁ n

private theorem integral_diagonal_real_eq {I : Type*} [Fintype I]
    {μ ν : Measure (I → E)}
    (h : ∀ g : E → ℝ≥0∞, Measurable g → (∀ x, g x ≤ 1) →
      (∫⁻ X, ∏ i, g (X i) ∂μ) = ∫⁻ X, ∏ i, g (X i) ∂ν)
    {f : E → ℝ} {c : ℝ} (hc : 0 < c) (hf : Measurable f) (hf₀ : ∀ x, 0 ≤ f x)
    (hf₁ : ∀ x, f x ≤ c) :
    (∫ X, ∏ i, f (X i) ∂μ) = ∫ X, ∏ i, f (X i) ∂ν := by
  let G (x : E) := ENNReal.ofReal (f x / c)
  have hG : Measurable G := (hf.div_const c).ennreal_ofReal
  have hG₁ (x : E) : G x ≤ 1 := ENNReal.ofReal_le_one.mpr ((div_le_one₀ hc).mpr (hf₁ x))
  have he := congrArg ENNReal.toReal (h G hG hG₁)
  have hm : Measurable (fun X : I → E ↦ ∏ i, G (X i)) :=
    Finset.measurable_fun_prod _ (fun i _ ↦ hG.comp (measurable_pi_apply i))
  have hFin (X : I → E) : (∏ i, G (X i)) < ∞ :=
    ENNReal.prod_lt_top (fun _ _ ↦ ENNReal.ofReal_lt_top)
  rw [← integral_toReal hm.aemeasurable (Eventually.of_forall hFin),
    ← integral_toReal hm.aemeasurable (Eventually.of_forall hFin)] at he
  have hTerm (X : I → E) : (∏ i, G (X i)).toReal = (∏ i, f (X i)) / c ^ Fintype.card I := by
    simp only [G, ENNReal.toReal_prod, ENNReal.toReal_ofReal (div_nonneg (hf₀ _) hc.le),
      Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]
  simp_rw [hTerm, integral_div] at he
  exact (div_left_inj' (pow_ne_zero _ hc.ne')).mp he

/-- Sum of all relabelings of the position measure in a fixed sector. -/
def scatteringPositionPermutationSum {I : Type*} [Fintype I] [DecidableEq I]
    (μ : Measure (I → E)) : Measure (I → E) :=
  ∑ σ : Equiv.Perm I, μ.map (fun X ↦ X ∘ σ.symm)

private theorem scatteringPositionPermutationSum_apply {I : Type*} [Fintype I] [DecidableEq I]
    (μ : Measure (I → E)) (S : I → Set E) (hS : ∀ i, MeasurableSet (S i)) :
    scatteringPositionPermutationSum μ (univ.pi S) =
      ∑ σ : Equiv.Perm I, μ (univ.pi fun i ↦ S (σ i)) := by
  rw [scatteringPositionPermutationSum, Measure.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro σ _
  have hMeas : Measurable (fun X : I → E ↦ X ∘ σ.symm) :=
    measurable_pi_iff.mpr (fun i ↦ measurable_pi_apply (σ.symm i))
  rw [Measure.map_apply hMeas (MeasurableSet.univ_pi hS)]
  congr 1
  ext X
  simp only [mem_preimage, mem_univ_pi, Function.comp_apply]
  constructor
  · intro h i
    simpa only [σ.symm_apply_apply] using (h (σ i))
  · intro h i
    simpa only [σ.apply_symm_apply] using h (σ.symm i)

private theorem isFiniteMeasure_scatteringPositionPermutationSum {I : Type*} [Fintype I] [DecidableEq I]
    (μ : Measure (I → E)) [IsFiniteMeasure μ] :
    IsFiniteMeasure (scatteringPositionPermutationSum μ) := by
  constructor
  rw [show (univ : Set (I → E)) = univ.pi (fun _ ↦ (univ : Set E)) by simp,
    scatteringPositionPermutationSum_apply μ (fun _ ↦ univ) (fun _ ↦ MeasurableSet.univ)]
  simp only [Set.pi_univ]
  exact ENNReal.sum_lt_top.mpr (fun _ _ ↦ measure_lt_top _ _)

private theorem scatteringPositionPermutationSum_rect_eq {I : Type*} [Fintype I] [DecidableEq I]
    {μ ν : Measure (I → E)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ g : E → ℝ≥0∞, Measurable g → (∀ x, g x ≤ 1) →
      (∫⁻ X, ∏ i, g (X i) ∂μ) = ∫⁻ X, ∏ i, g (X i) ∂ν)
    (S : I → Set E) (hS : ∀ i, MeasurableSet (S i)) :
    scatteringPositionPermutationSum μ (univ.pi S) = scatteringPositionPermutationSum ν (univ.pi S) := by
  classical
  let χ (j : I) (x : E) : ℝ := (S j).indicator (fun _ ↦ 1) x
  let D (t : Finset I) (x : E) : ℝ := ∑ j ∈ tᶜ, χ j x
  let P (X : I → E) : ℝ := ∑ σ : Equiv.Perm I, ∏ i, χ (σ i) (X i)
  have hχ (j : I) : Measurable (χ j) := measurable_const.indicator (hS j)
  have hχ₀ (j : I) (x : E) : 0 ≤ χ j x := by by_cases hx : x ∈ S j <;> simp [χ, hx]
  have hχ₁ (j : I) (x : E) : χ j x ≤ 1 := by by_cases hx : x ∈ S j <;> simp [χ, hx]
  have hD (t : Finset I) : Measurable (D t) := Finset.measurable_sum _ (fun j _ ↦ hχ j)
  have hD₀ (t : Finset I) (x : E) : 0 ≤ D t x := Finset.sum_nonneg (fun j _ ↦ hχ₀ j x)
  have hD₁ (t : Finset I) (x : E) : D t x ≤ (Fintype.card I : ℝ) + 1 := by
    calc
      _ ≤ ∑ _j ∈ tᶜ, (1 : ℝ) := Finset.sum_le_sum (fun j _ ↦ hχ₁ j x)
      _ ≤ _ := by
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
        exact le_add_of_le_of_nonneg (by exact_mod_cast Finset.card_le_univ tᶜ) zero_le_one
  have hSymmPoint (X : I → E) :
      P X = ∑ t ∈ (Finset.univ : Finset I).powerset, (-1 : ℝ) ^ t.card * ∏ i, D t (X i) :=
    sum_perm_prod_eq_alternating_diagonal (fun i j ↦ χ j (X i))
  have hComp (ξ : Measure (I → E)) [IsFiniteMeasure ξ] :
      (∫ X, P X ∂ξ) = (scatteringPositionPermutationSum ξ (univ.pi S)).toReal := by
    unfold P
    rw [scatteringPositionPermutationSum_apply ξ S hS, ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top ξ _)]
    have hProd (σ : Equiv.Perm I) :
        (fun X : I → E ↦ ∏ i, χ (σ i) (X i)) =
          (univ.pi (fun i ↦ S (σ i))).indicator (fun _ ↦ (1 : ℝ)) := by
      funext X
      by_cases hX : X ∈ univ.pi (fun i ↦ S (σ i))
      · simp [hX, χ, Set.mem_univ_pi.mp hX]
      · rw [Set.indicator_of_notMem hX]
        have hbad : ∃ i, X i ∉ S (σ i) := not_forall.mp (fun he ↦ hX (Set.mem_univ_pi.mpr he))
        obtain ⟨i, hi⟩ := hbad
        exact Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)
    simp_rw [show ∀ σ X, (∏ i, χ (σ i) (X i)) = _ from fun σ X ↦ congrFun (hProd σ) X]
    rw [integral_finsetSum _ (fun σ _ ↦ (integrable_const _).indicator (MeasurableSet.univ_pi (fun i ↦ hS (σ i))))]
    apply Finset.sum_congr rfl
    intro σ _
    exact integral_indicator_one (MeasurableSet.univ_pi (fun i ↦ hS (σ i)))
  have hDiag (t : Finset I) : (∫ X, ∏ i, D t (X i) ∂μ) = ∫ X, ∏ i, D t (X i) ∂ν :=
    integral_diagonal_real_eq h (by positivity) (hD t) (hD₀ t) (hD₁ t)
  have hInt (ξ : Measure (I → E)) [IsFiniteMeasure ξ] (t : Finset I) :
      Integrable (fun X ↦ (-1 : ℝ) ^ t.card * ∏ i, D t (X i)) ξ := by
    apply Integrable.const_mul
    apply Integrable.of_bound (C := ((Fintype.card I : ℝ) + 1) ^ Fintype.card I)
    · exact (Finset.measurable_fun_prod _ (fun i _ ↦ (hD t).comp (measurable_pi_apply i))).aestronglyMeasurable
    · filter_upwards with X
      rw [norm_prod, ← Finset.card_univ, ← Finset.prod_const]
      apply Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
      intro i _
      rw [Real.norm_of_nonneg (hD₀ t (X i))]
      exact hD₁ t (X i)
  have he : (∫ X, P X ∂μ) = ∫ X, P X ∂ν := by
    simp_rw [hSymmPoint]
    rw [integral_finsetSum _ (fun t _ ↦ hInt μ t), integral_finsetSum _ (fun t _ ↦ hInt ν t)]
    exact Finset.sum_congr rfl (fun t _ ↦ by rw [integral_const_mul, integral_const_mul, hDiag t])
  rw [hComp μ, hComp ν] at he
  let : IsFiniteMeasure (scatteringPositionPermutationSum μ) := isFiniteMeasure_scatteringPositionPermutationSum μ
  let : IsFiniteMeasure (scatteringPositionPermutationSum ν) := isFiniteMeasure_scatteringPositionPermutationSum ν
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp he

/-- Equality of diagonal product integrals implies equality of the
symmetrized finite position measures on all measurable sets. -/
theorem scatteringPositionPermutationSum_eq_of_diagonal {I : Type*} [Fintype I] [DecidableEq I]
    {μ ν : Measure (I → E)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ g : E → ℝ≥0∞, Measurable g → (∀ x, g x ≤ 1) →
      (∫⁻ X, ∏ i, g (X i) ∂μ) = ∫⁻ X, ∏ i, g (X i) ∂ν) :
    scatteringPositionPermutationSum μ = scatteringPositionPermutationSum ν := by
  let : IsFiniteMeasure (scatteringPositionPermutationSum μ) := isFiniteMeasure_scatteringPositionPermutationSum μ
  let : IsFiniteMeasure (scatteringPositionPermutationSum ν) := isFiniteMeasure_scatteringPositionPermutationSum ν
  let R := pi univ '' pi univ (fun _ : I ↦ {s : Set E | MeasurableSet s})
  apply ext_of_generate_finite R generateFrom_pi.symm (IsPiSystem.pi (fun _ ↦ MeasurableSpace.isPiSystem_measurableSet))
  · rintro _ ⟨S, hS, rfl⟩
    exact scatteringPositionPermutationSum_rect_eq h S (Set.mem_univ_pi.mp hS)
  · simpa only [Set.pi_univ] using scatteringPositionPermutationSum_rect_eq h (fun _ ↦ univ)
      (fun _ ↦ MeasurableSet.univ)

end
end BoseEinstein

