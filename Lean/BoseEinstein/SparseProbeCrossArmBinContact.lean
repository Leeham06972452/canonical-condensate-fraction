import BoseEinstein.SparseProbeBridgeSingleBinRegression
import BoseEinstein.SparseProbeSameArmBinMoment

/-! Contact between two independent continuous warm direct bridge bins. -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set OAI.HardSphere.Wiener OAI.HardSphere.GaussianPacking
open scoped ENNReal NNReal

open private sparseProbe_vectorBin_indep sparseProbe_contactCube_le_of_indep
  from BoseEinstein.SparseProbeSameArmBinContact
open private measurable_sparseProbeBridgeSingleBinResidual sparseProbeBridgeSingleBinSlope
  from BoseEinstein.SparseProbeBridgeSingleBinRegression

noncomputable section

private abbrev Noise3 := Fin 3 → Noise
private abbrev BinRecord := Fin 3 → C(Time, ℝ)

private abbrev μ₃ : Measure Noise3 := Measure.pi fun _ : Fin 3 ↦ law

private theorem sparseProbe_indep_singleBin_append {R : Noise3 → Point} {P : Noise3 → BinRecord}
    (hR : Measurable R) (hP : Measurable P) (hI : IndepFun R P μ₃) :
    IndepFun (fun w : Noise3 × Noise3 ↦ R w.1) (fun w ↦ (P w.1, w.2)) (μ₃.prod μ₃) := by
  let Q (w : Noise3) := (R w, P w)
  let A : (Point × BinRecord) × Noise3 ≃ᵐ Point × BinRecord × Noise3 := MeasurableEquiv.prodAssoc
  have hQ : Measurable Q := hR.prodMk hP
  refine (indepFun_iff_map_prod_eq_prod_map_map (hR.comp measurable_fst).aemeasurable
    ((hP.comp measurable_fst).prodMk measurable_snd).aemeasurable).mpr ?_
  change (μ₃.prod μ₃).map (A ∘ Prod.map Q id) =
    ((μ₃.prod μ₃).map (R ∘ Prod.fst)).prod ((μ₃.prod μ₃).map (Prod.map P id))
  rw [← Measure.map_map A.measurable (hQ.prodMap measurable_id),
    ← Measure.map_prod_map μ₃ μ₃ hQ measurable_id, Measure.map_id,
    hI.map_prod_eq_prod_map_map hR.aemeasurable hP.aemeasurable,
    (measurePreserving_prodAssoc (μ₃.map R) (μ₃.map P) μ₃).map_eq,
    ← Measure.map_map hR measurable_fst, measurePreserving_fst.map_eq,
    ← Measure.map_prod_map μ₃ μ₃ hP measurable_id, Measure.map_id]

/-- A continuous lifted contact with an independent second arm, allowing
either parameter direction on its bin. A deterministic chord drift is
bounded by the stated envelope. -/
def sparseProbeCrossArmBinHit (s v t w : Time) (hsv : s ≤ v) (htw : t ≤ w)
    (phase : Time → Time) (shift : Point) (drift : Time → Point) (r : ℝ) : Set (Noise3 × Noise3) :=
  {β | ∃ q : Time, ‖shift + drift q + (fun j ↦
    bridge (β.1 j) (sparseProbeBridgeBinTime s v hsv q) -
      bridge (β.2 j) (sparseProbeBridgeBinTime t w htw (phase q)))‖ ≤ r}

set_option maxHeartbeats 1000000 in
/-- Condition on the tested bin's whole increment record and on the
independent second arm. The remaining density is controlled by the
first bin's actual residual variance. -/
theorem sparseProbe_crossArmBinHit_le (s v t w : Time) (hsv : s ≤ v) (htw : t ≤ w)
    (hd : (v : ℝ) - (s : ℝ) < 1) (phase : Time → Time)
    {floor : ℝ} (hFloor : 0 < floor)
    (hVar : floor ≤ (s : ℝ) * (1 - (v : ℝ)) / (1 - ((v : ℝ) - (s : ℝ))))
    (shift : Point) (drift : Time → Point) {D r : ℝ} (hD : 0 ≤ D) (hr : 0 ≤ r)
    (hDrift : ∀ q, ‖drift q‖ ≤ D) :
    (μ₃.prod μ₃) (sparseProbeCrossArmBinHit s v t w hsv htw phase shift drift r) ≤
      ∫⁻ β, ENNReal.ofReal ((2 * (r + D + ∑ j : Fin 3,
        (‖sparseProbeBridgeBinPath s v hsv (β.1 j)‖ + ‖sparseProbeBridgeBinPath t w htw (β.2 j)‖)) *
        (Real.sqrt (2 * Real.pi * floor))⁻¹) ^ 3) ∂μ₃.prod μ₃ := by
  let R (ω : Noise3) (j : Fin 3) := sparseProbeBridgeSingleBinResidual s v (ω j)
  let P (ω : Noise3) (j : Fin 3) := sparseProbeBridgeBinPath s v hsv (ω j)
  let c := sparseProbeBridgeSingleBinSlope s v
  let record (β : Noise3 × Noise3) := (P β.1, β.2)
  let center (y : BinRecord × Noise3) (j : Fin 3) := -shift j + c * y.1 j 1 + bridge (y.2 j) t
  let radius (y : BinRecord × Noise3) :=
    r + D + ∑ j : Fin 3, (‖y.1 j‖ + ‖sparseProbeBridgeBinPath t w htw (y.2 j)‖)
  let ν := Real.toNNReal ((s : ℝ) * (1 - (v : ℝ)) / (1 - ((v : ℝ) - (s : ℝ))))
  have hr' : Measurable (sparseProbeBridgeSingleBinResidual s v) :=
    measurable_sparseProbeBridgeSingleBinResidual s v
  have hp : Measurable (sparseProbeBridgeBinPath s v hsv) := measurable_sparseProbeBridgeBinPath s v hsv
  have hR : Measurable R := Measurable.of_eval fun j ↦ hr'.comp (measurable_pi_apply j)
  have hP : Measurable P := Measurable.of_eval fun j ↦ hp.comp (measurable_pi_apply j)
  have hScalar := sparseProbe_singleBinResidual_indepFun_binPath s v hsv hd
  have hPair := sparseProbe_vectorBin_indep hr' (hp.prodMk hp) (hScalar.comp measurable_id
      (measurable_id.prodMk measurable_id))
  have hPairRead : Measurable (fun x : Fin 3 → C(Time, ℝ) × C(Time, ℝ) ↦ fun j ↦ (x j).1) :=
    Measurable.of_eval fun j ↦ (measurable_pi_apply j).fst
  have hI : IndepFun R P μ₃ := hPair.comp measurable_id hPairRead
  have hLaw0 : μ₃.map R = Measure.pi (fun _ : Fin 3 ↦ gaussianReal 0 ν) := by
    unfold R
    rw [Measure.pi_map_pi (fun _ ↦ hr'.aemeasurable)]
    simp only [(sparseProbe_singleBinResidual_hasLaw s v hsv hd).map_eq, ν]
  have hLaw : (μ₃.prod μ₃).map (fun β : Noise3 × Noise3 ↦ R β.1) =
      Measure.pi (fun _ : Fin 3 ↦ gaussianReal 0 ν) := by
    change (μ₃.prod μ₃).map (R ∘ Prod.fst) = _
    rw [← Measure.map_map hR measurable_fst, measurePreserving_fst.map_eq, hLaw0]
  have hC : Measurable center := Measurable.of_eval fun j ↦ by
    have hRead : Measurable (fun y : BinRecord × Noise3 ↦ y.1 j) :=
      (measurable_pi_apply j).comp measurable_fst
    have hRead₂ : Measurable (fun y : BinRecord × Noise3 ↦ y.2 j) :=
      (measurable_pi_apply j).comp measurable_snd
    have h₁ := (continuous_eval_const (1 : Time)).measurable.comp hRead
    have h₂ := (continuous_eval_const t).measurable.comp (measurable_bridge.comp hRead₂)
    exact (measurable_const.add (h₁.const_mul c)).add h₂
  have hRadius : Measurable radius := ((Finset.measurable_sum _ fun j _ ↦
    ((measurable_pi_apply j).comp measurable_fst).norm.add
      (((measurable_sparseProbeBridgeBinPath t w htw).comp
        ((measurable_pi_apply j).comp measurable_snd)).norm))).const_add (r + D)
  have hRad₀ (y : BinRecord × Noise3) : 0 ≤ radius y := by unfold radius; positivity
  have hSub : sparseProbeCrossArmBinHit s v t w hsv htw phase shift drift r ⊆
      {β | R β.1 ∈ cube (center (record β)) (radius (record β))} := by
    rintro β ⟨q, hq⟩
    let Z := shift + drift q + (fun j ↦
      bridge (β.1 j) (sparseProbeBridgeBinTime s v hsv q) -
        bridge (β.2 j) (sparseProbeBridgeBinTime t w htw (phase q)))
    have hOne : sparseProbeBridgeBinTime s v hsv 1 = v := by
      apply Subtype.ext
      change (1 - (1 : ℝ)) * (s : ℝ) + (1 : ℝ) * (v : ℝ) = (v : ℝ)
      ring
    have hAbs (j : Fin 3) : |R β.1 j - center (record β) j| ≤ radius (record β) := by
      let T := sparseProbeBridgeBinPath t w htw (β.2 j)
      have hDiff : R β.1 j - center (record β) j =
          ((Z j - drift q j) - (P β.1 j) q) + T (phase q) := by
        change (bridge (β.1 j) s + c * (bridge (β.1 j) v - bridge (β.1 j) s)) -
            (-shift j + c * (bridge (β.1 j) (sparseProbeBridgeBinTime s v hsv 1) -
              bridge (β.1 j) s) + bridge (β.2 j) t) = _
        rw [hOne]
        dsimp only [T, Z, P, sparseProbeBridgeBinPath, ContinuousMap.sub_apply, ContinuousMap.comp_apply,
          ContinuousMap.const_apply, Pi.add_apply]
        ring
      rw [hDiff, ← Real.norm_eq_abs]
      calc
        _ ≤ ‖Z j‖ + ‖drift q j‖ + ‖(P β.1 j) q‖ + ‖T (phase q)‖ :=
          (norm_add_le _ _).trans (add_le_add_left ((norm_sub_le _ _).trans
            (add_le_add_left (norm_sub_le _ _) _)) _)
        _ ≤ r + D + ‖P β.1 j‖ + ‖T‖ := add_le_add (add_le_add
          (add_le_add ((norm_le_pi_norm Z j).trans hq) ((norm_le_pi_norm (drift q) j).trans (hDrift q)))
          ((P β.1 j).norm_coe_le_norm q)) (T.norm_coe_le_norm (phase q))
        _ ≤ radius (record β) := by
          rw [add_assoc (r + D)]
          exact add_le_add_right (Finset.single_le_sum
            (f := fun i : Fin 3 ↦ ‖P β.1 i‖ + ‖sparseProbeBridgeBinPath t w htw (β.2 i)‖)
            (fun _ _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.mem_univ j)) (r + D)
    change (∀ j, center (record β) j - radius (record β) ≤ R β.1 j) ∧
      ∀ j, R β.1 j ≤ center (record β) j + radius (record β)
    exact ⟨fun j ↦ by linarith only [(abs_le.mp (hAbs j)).1],
      fun j ↦ by linarith only [(abs_le.mp (hAbs j)).2]⟩
  have hν : floor ≤ (ν : ℝ) := by rwa [Real.coe_toNNReal _ (hFloor.le.trans hVar)]
  exact (measure_mono hSub).trans (sparseProbe_contactCube_le_of_indep _ (hR.comp measurable_fst)
    ((hP.comp measurable_fst).prodMk measurable_snd) (sparseProbe_indep_singleBin_append hR hP hI)
      hFloor hν hLaw hC hRadius hRad₀)

end
end BoseEinstein
