import BoseEinstein.DeletionTransportGibbsCoordinateMarginal

/-! Multiplicative comparison of the exact Gibbs hit with its ordinary unary mass. -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Classical ENNReal

open private deletionPositionGibbsWeight_update measurable_deletionSiteForbidden
  deletionSiteForbidden_volume_le from BoseEinstein.DeletionTransportGibbsSiteSlice

noncomputable section

variable {I X : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace X]

/-- The excluded unary mass multiplies the exact hit. The estimate also
holds when the excluded-mass bound is at least one. -/
theorem deletionGibbsCoordinateMarginal_mul_le_unary
    (μ : Measure X) [IsFiniteMeasure μ] (E : Finset (I × I)) (f : I → X → ℝ)
    (bad : X → X → Prop) [DecidableRel bad] (i : I) {Q : Set X} (hQ : MeasurableSet Q)
    (hBad : MeasurableSet {z : X × X | bad z.1 z.2}) (hSym : ∀ x y, bad x y ↔ bad y x)
    (hNoLoop : ∀ e ∈ E, e.1 ≠ e.2) (hf : ∀ j x, 0 ≤ f j x)
    (hfI : Integrable (f i) μ) (hNorm : 0 < ∫ x, f i x ∂μ)
    {M v : ℝ} {d : ℕ} (hM₀ : 0 ≤ M) (hM : ∀ᵐ x ∂μ, deletionNormalizedDensity μ (f i) x ≤ M)
    (hv : 0 ≤ v) (hVol : ∀ y, μ.real {x | bad x y} ≤ v)
    (hD : (deletionIncidentEdges E i).card ≤ d) :
    let ρ := Measure.pi (fun _ : I ↦ μ)
    let W := deletionPositionGibbsWeight E f (fun x y ↦ if bad x y then 0 else 1)
    Integrable W ρ → (0 < ∫ u, W u ∂ρ) →
    (1 - M * ((d : ℝ) * v)) *
      (ρ.withDensity (fun u ↦ ENNReal.ofReal (deletionNormalizedDensity ρ W u))).real {u | u i ∈ Q} ≤
        ∫ x in Q, deletionNormalizedDensity μ (f i) x ∂μ := by
  intro ρ W hWI hZ
  let ε := M * ((d : ℝ) * v)
  let A : Set (I → X) := {u | u i ∈ Q}
  let Z := ∫ u, W u ∂ρ
  let N := ∫ x, f i x ∂μ
  let g := deletionNormalizedDensity μ (f i)
  let q := ∫ x in Q, g x ∂μ
  let θ := Measure.pi (fun _ : {j : I // j ≠ i} ↦ μ)
  let ins := deletionSiteInsert (X := X) i
  let B rest := ∫ x, W (ins rest x) ∂μ
  let C rest := ∫ x in Q, W (ins rest x) ∂μ
  have hA : MeasurableSet A := (measurable_pi_apply i) hQ
  have hIB := (measurePreserving_deletionSiteSplit μ i).symm (deletionSiteSplit (X := X) i)
  have hW₀ (u : I → X) : 0 ≤ W u :=
    mul_nonneg (Finset.prod_nonneg fun j _ ↦ hf j _) (Finset.prod_nonneg fun e _ ↦ by
      change 0 ≤ if bad (u e.1) (u e.2) then (0 : ℝ) else 1
      split <;> norm_num)
  have hCRead (rest : {j : I // j ≠ i} → X) (x : X) :
      A.indicator W (ins rest x) = Q.indicator (fun y ↦ W (ins rest y)) x := by
    simp only [Set.indicator_apply, A, mem_ofPred_eq, ins, deletionSiteInsert_self]
  have hBInt : Integrable B θ := (hIB.integrable_comp_of_integrable hWI).integral_prod_left
  have hCInt : Integrable C θ := by
    refine (hIB.integrable_comp_of_integrable (hWI.indicator hA)).integral_prod_left.congr
      (Eventually.of_forall fun rest ↦ ?_)
    change (∫ x, A.indicator W (ins rest x) ∂μ) = ∫ x in Q, W (ins rest x) ∂μ
    simp_rw [hCRead, integral_indicator hQ]
  have hZB : Z = ∫ rest, B rest ∂θ := integral_deletionSiteInsert μ i hWI
  have hAC : (∫ u in A, W u ∂ρ) = ∫ rest, C rest ∂θ := by
    rw [← integral_indicator hA, integral_deletionSiteInsert μ i (hWI.indicator hA)]
    change (∫ rest, ∫ x, A.indicator W (ins rest x) ∂μ ∂θ) = ∫ rest, ∫ x in Q, W (ins rest x) ∂μ ∂θ
    simp_rw [hCRead, integral_indicator hQ]
  have hSection rest : (1 - ε) * C rest ≤ q * B rest := by
    obtain ⟨x, _⟩ : ∃ x, f i x ≠ 0 := by
      by_contra! h
      exact hNorm.ne' (by simp [h])
    let u := ins rest x
    let s := deletionIncidentEdges E i
    let ball := deletionSiteForbidden bad u i
    let allowed := (⋃ e ∈ s, ball e)ᶜ
    let K := (∏ b ∈ Finset.univ.erase i, f b (u b)) *
      ∏ e ∈ E.filter (fun e ↦ ¬ (e.1 = i ∨ e.2 = i)), if bad (u e.1) (u e.2) then 0 else 1
    have hK : 0 ≤ K := mul_nonneg (Finset.prod_nonneg fun j _ ↦ hf j _) (Finset.prod_nonneg fun e _ ↦ by split <;> norm_num)
    have hScale (y : X) : allowed.indicator (f i) y = N * allowed.indicator g y := by
      by_cases hy : y ∈ allowed
      · rw [indicator_of_mem hy, indicator_of_mem hy]
        change f i y = N * (f i y / N)
        rw [mul_comm, div_mul_cancel₀ _ hNorm.ne']
      · rw [indicator_of_notMem hy, indicator_of_notMem hy, mul_zero]
    have hFactor (y : X) : W (ins rest y) = (K * N) * allowed.indicator g y := by
      have h := deletionPositionGibbsWeight_update E f bad u i y
      change W (Function.update (ins rest x) i y) = K * allowed.indicator (f i) y at h
      rw [deletionSiteInsert_update, hScale, ← mul_assoc] at h
      exact h
    have hg₀ (y : X) : 0 ≤ g y := div_nonneg (hf i y) hNorm.le
    have hgI : Integrable g μ := hfI.div_const N
    have hBall (e : I × I) (_ : e ∈ s) : MeasurableSet (ball e) :=
      measurable_deletionSiteForbidden bad hBad u i e
    have hVolB (e : I × I) (he : e ∈ s) : μ.real (ball e) ≤ v :=
      deletionSiteForbidden_volume_le μ bad hSym hVol u i e
        (hNoLoop e (Finset.mem_filter.mp he).1) (Finset.mem_filter.mp he).2
    have hAllowed : MeasurableSet allowed := (MeasurableSet.biUnion s.countable_toSet hBall).compl
    have hCost : M * ((s.card : ℝ) * v) ≤ ε :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hD) hv) hM₀
    have hLower : 1 - ε ≤ ∫ y, allowed.indicator g y ∂μ :=
      (sub_le_sub_left hCost 1).trans (deletionSingleSite_partition_ge s ball hgI
        (deletionNormalizedDensity_integral hNorm.ne') hBall hVolB hM₀ hM)
    have hUpper : (∫ y in Q, allowed.indicator g y ∂μ) ≤ q :=
      setIntegral_mono (hgI.indicator hAllowed).integrableOn hgI.integrableOn
        (indicator_le_self' fun y _ ↦ hg₀ y)
    have hCut₀ : 0 ≤ ∫ y in Q, allowed.indicator g y ∂μ :=
      integral_nonneg (indicator_nonneg fun y _ ↦ hg₀ y)
    have hAll₀ : 0 ≤ ∫ y, allowed.indicator g y ∂μ :=
      integral_nonneg (indicator_nonneg fun y _ ↦ hg₀ y)
    have hCmp : (1 - ε) * (∫ y in Q, allowed.indicator g y ∂μ) ≤ q * (∫ y, allowed.indicator g y ∂μ) := by
      calc
        _ ≤ (∫ y, allowed.indicator g y ∂μ) * ∫ y in Q, allowed.indicator g y ∂μ :=
          mul_le_mul_of_nonneg_right hLower hCut₀
        _ = (∫ y in Q, allowed.indicator g y ∂μ) * ∫ y, allowed.indicator g y ∂μ := mul_comm _ _
        _ ≤ _ := mul_le_mul_of_nonneg_right hUpper hAll₀
    simp only [C, B, hFactor, integral_const_mul]
    simpa only [mul_left_comm (1 - ε), mul_left_comm q] using mul_le_mul_of_nonneg_left hCmp (mul_nonneg hK hNorm.le)
  have hCost := integral_mono_ae (hCInt.const_mul (1 - ε)) (hBInt.const_mul q) (Eventually.of_forall hSection)
  rw [integral_const_mul, integral_const_mul, ← hZB, ← hAC] at hCost
  have hReal : (ρ.withDensity (fun u ↦ ENNReal.ofReal (deletionNormalizedDensity ρ W u))).real A =
      (∫ u in A, W u ∂ρ) / Z := by
    rw [measureReal_def, withDensity_apply _ hA]
    change (∫⁻ u in A, ENNReal.ofReal (W u / Z) ∂ρ).toReal = _
    rw [← ofReal_integral_eq_lintegral_ofReal (hWI.div_const Z).integrableOn
      (Eventually.of_forall fun u ↦ div_nonneg (hW₀ u) hZ.le), ENNReal.toReal_ofReal]
    · exact integral_div _ _
    · exact integral_nonneg fun u ↦ div_nonneg (hW₀ u) hZ.le
  change (1 - ε) * (ρ.withDensity _).real A ≤ q
  rw [hReal, ← mul_div_assoc, div_le_iff₀ hZ]
  exact hCost

end
end BoseEinstein
