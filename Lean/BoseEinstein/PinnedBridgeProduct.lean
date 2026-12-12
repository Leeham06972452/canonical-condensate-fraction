import BoseEinstein.PinnedBridgeMultistep
import BoseEinstein.ProductDensities
import BoseEinstein.HalfPeriodBranchMarginal

/-!
# Three-coordinate bridge disintegration

The scaled split-bridge law factors into the Euclidean heat-chain density
and independent sub-bridges at each step.
-/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal NNReal BigOperators

noncomputable section

private theorem uncurryPi_preserving {I J X : Type*} [Fintype I] [Fintype J]
    [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] :
    MeasurePreserving (MeasurableEquiv.curry I J X).symm
      (Measure.pi (fun _ : I ↦ Measure.pi (fun _ : J ↦ μ)))
      (Measure.pi (fun _ : I × J ↦ μ)) := by
  let e := MeasurableEquiv.curry I J X
  refine ⟨e.symm.measurable, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi hs)]
  have hpre : e.symm ⁻¹' univ.pi s = univ.pi fun i ↦ univ.pi fun j ↦ s (i, j) := by
    ext x
    change (∀ p : I × J, p ∈ univ → x p.1 p.2 ∈ s p) ↔
      ∀ (i : I), i ∈ univ → ∀ (j : J), j ∈ univ → x i j ∈ s (i, j)
    simp only [mem_univ, forall_true_left, Prod.forall]
  rw [hpre, Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  exact (Fintype.prod_prod_type fun p : I × J ↦ μ (s p)).symm

private def transposePi (I J X : Type*) [MeasurableSpace X] :
    (I → J → X) ≃ᵐ (J → I → X) :=
  (MeasurableEquiv.curry I J X).symm.trans
    ((MeasurableEquiv.piCongrLeft (fun _ : J × I ↦ X) (Equiv.prodComm I J)).trans
      (MeasurableEquiv.curry J I X))

private theorem transposePi_preserving {I J X : Type*} [Fintype I] [Fintype J]
    [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] :
    MeasurePreserving (transposePi I J X)
      (Measure.pi (fun _ : I ↦ Measure.pi (fun _ : J ↦ μ)))
      (Measure.pi (fun _ : J ↦ Measure.pi (fun _ : I ↦ μ))) := by
  have h1 := uncurryPi_preserving (I := I) (J := J) μ
  have h2 := measurePreserving_piCongrLeft (fun _ : J × I ↦ μ) (Equiv.prodComm I J)
  have h3 := (uncurryPi_preserving (I := J) (J := I) μ).symm (MeasurableEquiv.curry J I X).symm
  exact (h3.comp h2).comp h1

/-- The displacement vectors and sub-bridges of the three-dimensional split bridge. -/
def bridgeSplitThree (t : ℝ) (M : ℕ) (β : OAI.HardSphere.Bridge.Noise) :
    (Fin M → Fin 3 → ℝ) × (Fin (M + 1) → Fin 3 → C(Time, ℝ)) :=
  (fun r a ↦ (bridgeSplit t M (β a)).1 r, fun m a ↦ (bridgeSplit t M (β a)).2 m)

theorem measurable_bridgeSplitThree (t : ℝ) (M : ℕ) :
    Measurable (bridgeSplitThree t M) := by
  have h (a : Fin 3) : Measurable (fun β : OAI.HardSphere.Bridge.Noise ↦ bridgeSplit t M (β a)) :=
    (measurable_bridgeSplit t M).comp (measurable_pi_apply a)
  exact (measurable_pi_iff.mpr fun r ↦ measurable_pi_iff.mpr fun a ↦
      (measurable_pi_apply r).comp (h a).fst).prodMk
    (measurable_pi_iff.mpr fun m ↦ measurable_pi_iff.mpr fun a ↦
      (measurable_pi_apply m).comp (h a).snd)

/-- Product of the step densities, including the closing step. -/
def threeHeatChainWeight (t : ℝ) (M : ℕ) (z : Fin M → Fin 3 → ℝ) : ℝ≥0∞ :=
  (∏ r : Fin M, ∏ a : Fin 3, gaussianPDF 0 (2 * t).toNNReal (z r a)) *
    (∏ a : Fin 3, gaussianPDF 0 (2 * t).toNNReal (-∑ r : Fin M, z r a))

theorem measurable_threeHeatChainWeight (t : ℝ) (M : ℕ) :
    Measurable (threeHeatChainWeight t M) := by
  unfold threeHeatChainWeight
  exact (Finset.measurable_fun_prod _ fun r _ ↦ Finset.measurable_fun_prod _ fun a _ ↦
    (measurable_gaussianPDF 0 _).comp ((measurable_pi_apply a).comp (measurable_pi_apply r))).mul
    (Finset.measurable_fun_prod _ fun a _ ↦ (measurable_gaussianPDF 0 _).comp
      ((Finset.measurable_fun_sum _ fun r _ ↦
        (measurable_pi_apply a).comp (measurable_pi_apply r)).neg))

theorem gaussianPDF_return_cube {s : ℝ} (hs : 0 < s) :
    (gaussianPDF 0 (2 * s).toNNReal 0) ^ 3 =
      ENNReal.ofReal ((Real.sqrt (4 * Real.pi * s))⁻¹ ^ 3) := by
  have hv : ((2 * s).toNNReal : ℝ) = 2 * s := Real.coe_toNNReal _ (by positivity)
  have ha : 2 * Real.pi * (2 * s) = 4 * Real.pi * s := by ring
  rw [gaussianPDF, gaussianPDFReal, ← ENNReal.ofReal_pow (by positivity), hv, ha]
  simp

/-- The bridge splitting law multiplied by its Euclidean return density. -/
theorem bridgeSplitThree_scaled_law {t : ℝ} (ht : 0 < t) (M : ℕ) :
    (gaussianPDF 0 (2 * (((M + 1 : ℕ) : ℝ) * t)).toNNReal 0) ^ 3 •
        OAI.HardSphere.Bridge.law.map (bridgeSplitThree t M) =
      ((volume : Measure (Fin M → Fin 3 → ℝ)).withDensity (threeHeatChainWeight t M)).prod
        (Measure.pi fun _ : Fin (M + 1) ↦ Measure.pi fun _ : Fin 3 ↦ bridgeLaw) := by
  let νZ : Measure (Fin M → ℝ) := volume.withDensity (stepChainDensity t M)
  let νB := Measure.pi (fun _ : Fin (M + 1) ↦ bridgeLaw)
  let w := gaussianPDF 0 (2 * (((M + 1 : ℕ) : ℝ) * t)).toNNReal 0
  have hw : w ≠ 0 := by
    change gaussianPDF 0 (2 * (((M + 1 : ℕ) : ℝ) * t)).toNNReal 0 ≠ 0
    rw [gaussianPDF, ENNReal.ofReal_ne_zero_iff, gaussianPDFReal]
    have hv : (0 : ℝ) < ((2 * (((M + 1 : ℕ) : ℝ) * t)).toNNReal : ℝ) := by
      rw [Real.coe_toNNReal _ (by positivity)]
      positivity
    positivity
  have hwt : w ≠ ∞ := ENNReal.ofReal_ne_top
  let _ : IsProbabilityMeasure νZ := by
    have h : MeasurePreserving (Prod.fst ∘ bridgeSplit t M) bridgeLaw νZ :=
      measurePreserving_fst.comp (bridgeSplit_preserving ht M)
    rw [← h.map_eq]
    exact (Measure.isProbabilityMeasure_map_iff h.measurable.aemeasurable).mpr inferInstance
  let split (β : OAI.HardSphere.Bridge.Noise) := fun a : Fin 3 ↦ bridgeSplit t M (β a)
  have hSplit : MeasurePreserving split OAI.HardSphere.Bridge.law
      (Measure.pi fun _ : Fin 3 ↦ νZ.prod νB) := by
    refine ⟨measurable_pi_iff.mpr fun a ↦ (measurable_bridgeSplit t M).comp (measurable_pi_apply a), ?_⟩
    unfold OAI.HardSphere.Bridge.law split
    rw [Measure.pi_map_pi (fun _ ↦ (measurable_bridgeSplit t M).aemeasurable)]
    simp only [(bridgeSplit_preserving ht M).map_eq, νZ, νB]
  let arrange := MeasurableEquiv.arrowProdEquivProdArrow (Fin M → ℝ) (Fin (M + 1) → C(Time, ℝ)) (Fin 3)
  have hArrange : MeasurePreserving arrange (Measure.pi fun _ : Fin 3 ↦ νZ.prod νB)
      ((Measure.pi fun _ : Fin 3 ↦ νZ).prod (Measure.pi fun _ : Fin 3 ↦ νB)) :=
    measurePreserving_arrowProdEquivProdArrow _ _ _ (fun _ ↦ νZ) (fun _ ↦ νB)
  let flipZ := transposePi (Fin 3) (Fin M) ℝ
  let flipB := transposePi (Fin 3) (Fin (M + 1)) C(Time, ℝ)
  have hFlipZ : MeasurePreserving flipZ (volume : Measure (Fin 3 → Fin M → ℝ))
      (volume : Measure (Fin M → Fin 3 → ℝ)) := by
    simpa only [volume_pi] using transposePi_preserving (I := Fin 3) (J := Fin M) (volume : Measure ℝ)
  have hFlipB := transposePi_preserving (I := Fin 3) (J := Fin (M + 1)) bridgeLaw
  let f (z : Fin M → Fin 3 → ℝ) := ∏ a : Fin 3, stepChainDensity t M (fun r ↦ z r a)
  have hf : Measurable f :=
    Finset.measurable_fun_prod _ fun a _ ↦ (measurable_stepChainDensity t M).comp
      (measurable_pi_iff.mpr fun r ↦ (measurable_pi_apply a).comp (measurable_pi_apply r))
  have hD : (Measure.pi fun _ : Fin 3 ↦ νZ) =
      (volume : Measure (Fin 3 → Fin M → ℝ)).withDensity (f ∘ flipZ) := by
    rw [volume_pi]
    exact prodMeasure_withDensity_eq (fun _ : Fin 3 ↦ (volume : Measure (Fin M → ℝ)))
      (fun _ ↦ stepChainDensity t M) (fun _ ↦ measurable_stepChainDensity t M)
  have hW (z : Fin M → Fin 3 → ℝ) : w ^ 3 * f z = threeHeatChainWeight t M z := by
    have hw3 : w ^ 3 = ∏ _a : Fin 3, w := by simp
    have hcancel (a : Fin 3) : w * stepChainDensity t M (fun r ↦ z r a) =
        (∏ r : Fin M, gaussianPDF 0 (2 * t).toNNReal (z r a)) *
          gaussianPDF 0 (2 * t).toNNReal (-∑ r : Fin M, z r a) := by
      change w * (_ / w) = _
      rw [div_eq_mul_inv, mul_left_comm, ENNReal.mul_inv_cancel hw hwt, mul_one]
    rw [hw3]
    dsimp only [f]
    rw [← Finset.prod_mul_distrib]
    simp_rw [hcancel, Finset.prod_mul_distrib]
    unfold threeHeatChainWeight
    congr 1
    exact Finset.prod_comm
  have hLaw : OAI.HardSphere.Bridge.law.map (bridgeSplitThree t M) =
      ((Measure.pi fun _ : Fin 3 ↦ νZ).map flipZ).prod ((Measure.pi fun _ : Fin 3 ↦ νB).map flipB) := by
    rw [Measure.map_prod_map _ _ flipZ.measurable flipB.measurable, ← hArrange.map_eq, ← hSplit.map_eq,
      Measure.map_map hArrange.measurable hSplit.measurable,
      Measure.map_map (flipZ.measurable.prodMap flipB.measurable)
        (hArrange.measurable.comp hSplit.measurable)]
    rfl
  rw [hLaw, hFlipB.map_eq, ← Measure.prod_smul_left, hD,
    map_withDensity_comp_of_preserving hFlipZ hf, ← withDensity_smul _ hf]
  exact congrArg (fun g ↦
    ((volume : Measure (Fin M → Fin 3 → ℝ)).withDensity g).prod
      (Measure.pi fun _ : Fin (M + 1) ↦ Measure.pi fun _ : Fin 3 ↦ bridgeLaw)) (funext hW)

end
end BoseEinstein
