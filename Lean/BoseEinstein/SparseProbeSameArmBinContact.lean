import BoseEinstein.SparseProbeBridgeBinIndependentPaths

/-! The cubic same-arm contact bound for complete three-dimensional bins. -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set OAI.HardSphere.Wiener OAI.HardSphere.GaussianPacking
open scoped ENNReal NNReal

open private sparseProbe_gaussianCube_le from BoseEinstein.SparseProbeGaussianContactRegression
open private sparseProbeBridgeBinRegressionOne sparseProbeBridgeBinRegressionTwo from BoseEinstein.SparseProbeBridgeBinCovariance

noncomputable section

private abbrev ScalarBinRecord := C(Time, ℝ) × C(Time, ℝ)
private abbrev VectorBinRecord := Fin 3 → ScalarBinRecord

private theorem measurableSet_sparseProbe_recordCube {Y : Type*} [MeasurableSpace Y]
    {c : Y → Point} {r : Y → ℝ} (hc : Measurable c) (hr : Measurable r) :
    MeasurableSet {p : Point × Y | p.1 ∈ cube (c p.2) (r p.2)} := by
  let A (j : Fin 3) : Set (Point × Y) := {p | c p.2 j - r p.2 ≤ p.1 j ∧ p.1 j ≤ c p.2 j + r p.2}
  have hA (j : Fin 3) : MeasurableSet (A j) := by
    have hX : Measurable (fun p : Point × Y ↦ p.1 j) := (measurable_pi_apply j).comp measurable_fst
    have hC : Measurable (fun p : Point × Y ↦ c p.2 j) := (measurable_pi_apply j).comp (hc.comp measurable_snd)
    have hR : Measurable (fun p : Point × Y ↦ r p.2) := hr.comp measurable_snd
    exact (measurableSet_le (hC.sub hR) hX).inter (measurableSet_le hX (hC.add hR))
  have hSet : {p : Point × Y | p.1 ∈ cube (c p.2) (r p.2)} = ⋂ j, A j := by
    ext p
    change ((∀ j, c p.2 j - r p.2 ≤ p.1 j) ∧ ∀ j, p.1 j ≤ c p.2 j + r p.2) ↔ p ∈ ⋂ j, A j
    simp only [mem_iInter, A, mem_ofPred_eq, forall_and]
  rw [hSet]
  exact MeasurableSet.iInter hA

private theorem sparseProbe_contactCube_le_of_indep {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → Point} {record : Ω → Y}
    (hX : Measurable X) (hRecord : Measurable record) (hIndep : IndepFun X record μ)
    {variance : ℝ≥0} {floor : ℝ} (hFloor : 0 < floor) (hVar : floor ≤ (variance : ℝ))
    (hLaw : μ.map X = Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 variance)
    {center : Y → Point} {radius : Y → ℝ} (hc : Measurable center) (hr : Measurable radius)
    (hRadius : ∀ y, 0 ≤ radius y) :
    μ {p | X p ∈ cube (center (record p)) (radius (record p))} ≤
      ∫⁻ p, ENNReal.ofReal ((2 * radius (record p) * (Real.sqrt (2 * Real.pi * floor))⁻¹) ^ 3) ∂μ := by
  let G := Measure.pi (fun _ : Fin 3 ↦ gaussianReal 0 variance)
  let N := μ.map record
  let C := {p : Point × Y | p.1 ∈ cube (center p.2) (radius p.2)}
  let F (p : Ω) := (X p, record p)
  have hF : Measurable F := hX.prodMk hRecord
  have hC : MeasurableSet C := measurableSet_sparseProbe_recordCube hc hr
  have hN : IsProbabilityMeasure N := (Measure.isProbabilityMeasure_map_iff hRecord.aemeasurable).2 inferInstance
  have hMap : μ.map F = G.prod N := by
    unfold F G N
    rw [hIndep.map_prod_eq_prod_map_map hX.aemeasurable hRecord.aemeasurable, hLaw]
  let g (y : Y) := ENNReal.ofReal ((2 * radius y * (Real.sqrt (2 * Real.pi * floor))⁻¹) ^ 3)
  have hg : Measurable g := (((hr.const_mul 2).mul_const _).pow_const 3).ennreal_ofReal
  calc
    _ = μ (F ⁻¹' C) := rfl
    _ = (G.prod N) C := by rw [← Measure.map_apply hF hC, hMap]
    _ = ∫⁻ y, G (cube (center y) (radius y)) ∂N := by
      rw [Measure.prod_apply_symm hC]
      apply lintegral_congr
      intro y
      rfl
    _ ≤ ∫⁻ y, g y ∂N := lintegral_mono fun y ↦ sparseProbe_gaussianCube_le 0 hFloor hVar (hRadius y) _
    _ = _ := lintegral_map hg hRecord

private theorem sparseProbe_vectorBin_indep
    {r : Noise → ℝ} {p : Noise → ScalarBinRecord} (hr : Measurable r) (hp : Measurable p)
    (hI : IndepFun r p law) :
    IndepFun (fun ω : Fin 3 → Noise ↦ fun j ↦ r (ω j)) (fun ω j ↦ p (ω j))
      (Measure.pi fun _ : Fin 3 ↦ law) := by
  let R (ω : Fin 3 → Noise) (j : Fin 3) := r (ω j)
  let P (ω : Fin 3 → Noise) (j : Fin 3) := p (ω j)
  let μ := Measure.pi (fun _ : Fin 3 ↦ law)
  let F (ω : Fin 3 → Noise) (j : Fin 3) := (r (ω j), p (ω j))
  let E := MeasurableEquiv.arrowProdEquivProdArrow ℝ ScalarBinRecord (Fin 3)
  have hR : Measurable R := measurable_pi_iff.mpr fun j ↦ hr.comp (measurable_pi_apply j)
  have hP : Measurable P := measurable_pi_iff.mpr fun j ↦ hp.comp (measurable_pi_apply j)
  have hF : Measurable F := measurable_pi_iff.mpr fun j ↦ (hr.prodMk hp).comp (measurable_pi_apply j)
  have hMap : μ.map F = Measure.pi fun _ : Fin 3 ↦ (law.map r).prod (law.map p) := by
    unfold μ F
    rw [Measure.pi_map_pi (fun _ ↦ (hr.prodMk hp).aemeasurable)]
    simp only [hI.map_prod_eq_prod_map_map hr.aemeasurable hp.aemeasurable]
  have hRMap : μ.map R = Measure.pi fun _ : Fin 3 ↦ law.map r := by
    unfold μ R
    exact Measure.pi_map_pi (fun _ ↦ hr.aemeasurable)
  have hPMap : μ.map P = Measure.pi fun _ : Fin 3 ↦ law.map p := by
    unfold μ P
    exact Measure.pi_map_pi (fun _ ↦ hp.aemeasurable)
  have hArrange := measurePreserving_arrowProdEquivProdArrow ℝ ScalarBinRecord (Fin 3)
    (fun _ ↦ law.map r) (fun _ ↦ law.map p)
  refine (indepFun_iff_map_prod_eq_prod_map_map hR.aemeasurable hP.aemeasurable).mpr ?_
  change μ.map (E ∘ F) = _
  rw [← Measure.map_map E.measurable hF, hMap, hRMap, hPMap]
  exact hArrange.map_eq

/-- Three-dimensional Brownian bridge residuals are jointly independent of
the full two-bin record, so uniform small-ball density bounds apply to a
center and contact radius chosen by that record. -/
theorem sparseProbe_sameArmBinRandomCube_le (s₀ s₁ t₀ t₁ : Time)
    (hs : s₀ ≤ s₁) (hst : s₁ ≤ t₀) (ht : t₀ ≤ t₁)
    (hSize : (s₁ : ℝ) - (s₀ : ℝ) = (t₁ : ℝ) - (t₀ : ℝ))
    (hSmall : (s₁ : ℝ) - (s₀ : ℝ) < 1 / 2) {floor : ℝ} (hFloor : 0 < floor)
    (hScale : floor ≤ ((t₀ : ℝ) - (s₀ : ℝ)) * (1 - ((t₀ : ℝ) - (s₀ : ℝ))) - ((s₁ : ℝ) - (s₀ : ℝ)))
    {center : VectorBinRecord → Point} {radius : VectorBinRecord → ℝ} (hc : Measurable center)
    (hr : Measurable radius) (hRadius : ∀ y, 0 ≤ radius y) :
    let μ := Measure.pi (fun _ : Fin 3 ↦ law)
    let R (ω : Fin 3 → Noise) (j : Fin 3) := sparseProbeBridgeBinResidual s₀ s₁ t₀ t₁ (ω j)
    let Y (ω : Fin 3 → Noise) (j : Fin 3) :=
      (sparseProbeBridgeBinPath s₀ s₁ hs (ω j), sparseProbeBridgeBinPath t₀ t₁ ht (ω j))
    μ {p | R p ∈ cube (center (Y p)) (radius (Y p))} ≤
      ∫⁻ p, ENNReal.ofReal ((2 * radius (Y p) * (Real.sqrt (2 * Real.pi * floor))⁻¹) ^ 3) ∂μ := by
  intro μ R Y
  let r := sparseProbeBridgeBinResidual s₀ s₁ t₀ t₁
  let p (ω : Noise) := (sparseProbeBridgeBinPath s₀ s₁ hs ω, sparseProbeBridgeBinPath t₀ t₁ ht ω)
  let variance := Real.toNNReal (cov[r, r; law])
  have hR (i : Time) : Measurable (fun ω ↦ bridge ω i) :=
    (continuous_eval_const i).measurable.comp measurable_bridge
  have hr' : Measurable r := by
    unfold r sparseProbeBridgeBinResidual sparseProbeScalarBridgeIncrement
    exact (((hR t₀).sub (hR s₀)).sub (((hR s₁).sub (hR s₀)).const_mul _)).sub
      (((hR t₁).sub (hR t₀)).const_mul _)
  have hp : Measurable p := (measurable_sparseProbeBridgeBinPath s₀ s₁ hs).prodMk
    (measurable_sparseProbeBridgeBinPath t₀ t₁ ht)
  have hI : IndepFun R Y μ := sparseProbe_vectorBin_indep hr' hp
    (sparseProbe_bridgeBinResidual_indepFun_binPaths s₀ s₁ t₀ t₁ hs hst ht hSize hSmall)
  have hLaw : μ.map R = Measure.pi (fun _ : Fin 3 ↦ gaussianReal 0 variance) := by
    change (Measure.pi (fun _ : Fin 3 ↦ law)).map (fun ω j ↦ r (ω j)) = _
    rw [Measure.pi_map_pi (fun _ ↦ hr'.aemeasurable)]
    simp only [(sparseProbe_bridgeBinResidual_hasLaw s₀ s₁ t₀ t₁).map_eq, variance, r]
  have hCov := (sparseProbe_bridgeBinResidual_covariance s₀ s₁ t₀ t₁ hs hst ht hSize hSmall).2.2
  have hOld : floor ≤ cov[r, r; law] := hScale.trans hCov
  have hVar : floor ≤ (variance : ℝ) := by
    simpa only [variance, Real.coe_toNNReal _ (hFloor.trans_le hOld).le] using hOld
  exact sparseProbe_contactCube_le_of_indep μ (measurable_pi_iff.mpr fun j ↦ hr'.comp (measurable_pi_apply j))
    (measurable_pi_iff.mpr fun j ↦ hp.comp (measurable_pi_apply j)) hI hFloor hVar hLaw hc hr hRadius

/-- A normalized same-arm contact anywhere in the two physical bins.
The fixed chord increment and winding translation are included in `shift`. -/
def sparseProbeSameArmBinHit (s₀ s₁ t₀ t₁ : Time) (hs : s₀ ≤ s₁) (ht : t₀ ≤ t₁)
    (shift : Point) (r : ℝ) : Set (Fin 3 → Noise) :=
  {ω | ∃ q : Time, ‖shift + (fun j ↦
    bridge (ω j) (sparseProbeBridgeBinTime t₀ t₁ ht q) - bridge (ω j) (sparseProbeBridgeBinTime s₀ s₁ hs q))‖ ≤ r}

set_option maxHeartbeats 1300000 in
/-- The continuous same-arm hit probability is bounded by a third moment
at the bin scale. The deterministic displacement drops out of the bound. -/
theorem sparseProbe_sameArmBinHit_le (s₀ s₁ t₀ t₁ : Time) (hs : s₀ ≤ s₁) (hst : s₁ ≤ t₀) (ht : t₀ ≤ t₁)
    (hSize : (s₁ : ℝ) - (s₀ : ℝ) = (t₁ : ℝ) - (t₀ : ℝ))
    (hSmall : (s₁ : ℝ) - (s₀ : ℝ) < 1 / 2) {floor : ℝ} (hFloor : 0 < floor)
    (hScale : floor ≤ ((t₀ : ℝ) - (s₀ : ℝ)) * (1 - ((t₀ : ℝ) - (s₀ : ℝ))) - ((s₁ : ℝ) - (s₀ : ℝ)))
    (shift : Point) {r : ℝ} (hr : 0 ≤ r) :
    let μ := Measure.pi (fun _ : Fin 3 ↦ law)
    let p (ω : Fin 3 → Noise) (j : Fin 3) :=
      (sparseProbeBridgeBinPath s₀ s₁ hs (ω j), sparseProbeBridgeBinPath t₀ t₁ ht (ω j))
    μ (sparseProbeSameArmBinHit s₀ s₁ t₀ t₁ hs ht shift r) ≤
      ∫⁻ ω, ENNReal.ofReal ((2 * (r + ∑ j, (‖(p ω j).1‖ + ‖(p ω j).2‖)) *
        (Real.sqrt (2 * Real.pi * floor))⁻¹) ^ 3) ∂μ := by
  intro μ p
  let d := (s₁ : ℝ) - (s₀ : ℝ)
  let δ := (t₀ : ℝ) - (s₀ : ℝ)
  let a := sparseProbeBridgeBinRegressionOne d δ
  let b := sparseProbeBridgeBinRegressionTwo d δ
  let X (ω : Fin 3 → Noise) (j : Fin 3) := sparseProbeBridgeBinResidual s₀ s₁ t₀ t₁ (ω j)
  let center (y : VectorBinRecord) (j : Fin 3) := -shift j - a * (y j).1 1 - b * (y j).2 1
  let radius (y : VectorBinRecord) := r + ∑ j, (‖(y j).1‖ + ‖(y j).2‖)
  have hCenter : Measurable center := measurable_pi_iff.mpr fun j ↦
    (measurable_const.sub (((continuous_eval_const 1).measurable.comp ((measurable_pi_apply j).fst)).const_mul a)).sub
      (((continuous_eval_const 1).measurable.comp ((measurable_pi_apply j).snd)).const_mul b)
  have hRadius : Measurable radius := (Finset.measurable_sum _ fun j _ ↦
    (measurable_pi_apply j).fst.norm.add (measurable_pi_apply j).snd.norm).const_add r
  have hRadius₀ (y : VectorBinRecord) : 0 ≤ radius y :=
    add_nonneg hr (Finset.sum_nonneg fun _ _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _))
  have hSub : sparseProbeSameArmBinHit s₀ s₁ t₀ t₁ hs ht shift r ⊆
      {ω | X ω ∈ cube (center (p ω)) (radius (p ω))} := by
    rintro ω ⟨q, hq⟩
    let Z : Point := shift + (fun j ↦ bridge (ω j) (sparseProbeBridgeBinTime t₀ t₁ ht q) -
      bridge (ω j) (sparseProbeBridgeBinTime s₀ s₁ hs q))
    have hChord (j : Fin 3) : X ω j - center (p ω) j = Z j + (p ω j).1 q - (p ω j).2 q := by
      change (bridge (ω j) t₀ - bridge (ω j) s₀ - a * (bridge (ω j) s₁ - bridge (ω j) s₀) -
          b * (bridge (ω j) t₁ - bridge (ω j) t₀)) -
          (-shift j - a * (bridge (ω j) (sparseProbeBridgeBinTime s₀ s₁ hs 1) - bridge (ω j) s₀) -
            b * (bridge (ω j) (sparseProbeBridgeBinTime t₀ t₁ ht 1) - bridge (ω j) t₀)) =
        shift j + (bridge (ω j) (sparseProbeBridgeBinTime t₀ t₁ ht q) -
          bridge (ω j) (sparseProbeBridgeBinTime s₀ s₁ hs q)) +
        (bridge (ω j) (sparseProbeBridgeBinTime s₀ s₁ hs q) - bridge (ω j) s₀) -
          (bridge (ω j) (sparseProbeBridgeBinTime t₀ t₁ ht q) - bridge (ω j) t₀)
      have hOne (u v : Time) (huv : u ≤ v) : sparseProbeBridgeBinTime u v huv 1 = v := by
        apply Subtype.ext
        change (1 - (1 : ℝ)) * (u : ℝ) + (1 : ℝ) * (v : ℝ) = (v : ℝ)
        ring
      rw [hOne, hOne]
      ring
    have hAbs (j : Fin 3) : |X ω j - center (p ω) j| ≤ radius (p ω) := by
      rw [hChord, ← Real.norm_eq_abs]
      calc
        _ ≤ ‖Z j‖ + ‖(p ω j).1 q‖ + ‖(p ω j).2 q‖ :=
          (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
        _ ≤ r + ‖(p ω j).1‖ + ‖(p ω j).2‖ := add_le_add
          (add_le_add ((norm_le_pi_norm Z j).trans hq) ((p ω j).1.norm_coe_le_norm q))
          ((p ω j).2.norm_coe_le_norm q)
        _ ≤ _ := by
          rw [add_assoc]
          exact add_le_add_right (Finset.single_le_sum (fun i _ ↦ add_nonneg
            (norm_nonneg (p ω i).1) (norm_nonneg (p ω i).2)) (Finset.mem_univ j)) r
    change (∀ j, center (p ω) j - radius (p ω) ≤ X ω j) ∧ ∀ j, X ω j ≤ center (p ω) j + radius (p ω)
    exact ⟨fun j ↦ by linarith only [(abs_le.mp (hAbs j)).1], fun j ↦ by linarith only [(abs_le.mp (hAbs j)).2]⟩
  exact (measure_mono hSub).trans (sparseProbe_sameArmBinRandomCube_le s₀ s₁ t₀ t₁ hs hst ht hSize hSmall
    hFloor hScale hCenter hRadius hRadius₀)

end
end BoseEinstein
