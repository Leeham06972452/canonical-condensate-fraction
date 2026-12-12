import BoseEinstein.OpenArmRandomExteriorExpansion

/-! # Retained Gibbs positions on a random exterior and selection branch -/

namespace BoseEinstein

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory

noncomputable section

private theorem unnormalizedGibbs_eq_compProd {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    (ν : Measure Y) [SigmaFinite ν] (μ : Measure X) [SigmaFinite μ]
    (c : Y → ℝ≥0∞) (hc : Measurable c) {g : Y × X → ℝ} (hg : Measurable g)
    (hg₀ : ∀ p, 0 ≤ g p) (hInt : ∀ y, Integrable (fun x ↦ g (y, x)) μ) :
    (ν.prod μ).withDensity (fun p ↦ c p.1 * ENNReal.ofReal (g p)) =
      (ν.withDensity (fun y ↦ c y * ENNReal.ofReal (∫ x, g (y, x) ∂μ))) ⊗ₘ
        deletionExteriorConditional μ g := by
  let Z (y : Y) := ∫ x, g (y, x) ∂μ
  let d (y : Y) := c y * ENNReal.ofReal (Z y)
  let f (y : Y) (x : X) := ENNReal.ofReal (deletionNormalizedDensity μ (fun z ↦ g (y, z)) x)
  have hZ : Measurable Z := hg.stronglyMeasurable.integral_prod_right'.measurable
  have hd : Measurable d := hc.mul hZ.ennreal_ofReal
  have hf : Measurable (Function.uncurry f) := (hg.div (hZ.comp measurable_fst)).ennreal_ofReal
  have : IsSFiniteKernel ((Kernel.const Y μ).withDensity f) :=
    Kernel.IsSFiniteKernel.withDensity _ (fun _ _ ↦ ENNReal.ofReal_ne_top)
  change (ν.prod μ).withDensity _ = (ν.withDensity d) ⊗ₘ (Kernel.const Y μ).withDensity f
  rw [Measure.withDensity_compProd_withDensity hd hf, Measure.compProd_const]
  apply withDensity_congr_ae
  have hMeas : MeasurableSet
      {p : Y × X | c p.1 * ENNReal.ofReal (g p) = d p.1 * f p.1 p.2} :=
    measurableSet_eq_fun ((hc.comp measurable_fst).mul hg.ennreal_ofReal)
      ((hd.comp measurable_fst).mul hf)
  apply (Measure.ae_prod_iff_ae_ae hMeas).2
  refine Eventually.of_forall fun y ↦ ?_
  have hZ₀ : 0 ≤ Z y := integral_nonneg (fun x ↦ hg₀ (y, x))
  rcases hZ₀.eq_or_lt with hz | hz
  · have hZero : ∀ᵐ x ∂μ, g (y, x) = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun x ↦ hg₀ (y, x)) (hInt y)).mp hz.symm
    filter_upwards [hZero] with x hx
    change c y * ENNReal.ofReal (g (y, x)) = c y * ENNReal.ofReal (Z y) * f y x
    rw [hx, ← hz, ENNReal.ofReal_zero, mul_zero, zero_mul]
  · refine Eventually.of_forall fun x ↦ ?_
    have hCancel : ENNReal.ofReal (Z y) * f y x = ENNReal.ofReal (g (y, x)) := by
      rw [← ENNReal.ofReal_mul hZ₀]
      congr 1
      change Z y * (g (y, x) / Z y) = g (y, x)
      rw [mul_div_cancel₀ _ hz.ne']
    change c y * ENNReal.ofReal (g (y, x)) = c y * ENNReal.ofReal (Z y) * f y x
    rw [mul_assoc, hCancel]

variable {Z I X V E : Type*} [MeasurableSpace Z] [MeasurableSpace X] [Nonempty X]
  [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  {A : V → Type*} [∀ v, MeasurableSpace (A v)]

/-- Separate the variables retained in the recorded exterior from the
remaining Gibbs coordinates. -/
def splitOpenArmRecordedPositions (S : Finset I) :
    (Z × (I → X)) ≃ᵐ ((Z × ({i // i ∉ S} → X)) × (S → X)) :=
  ((MeasurableEquiv.refl Z).prodCongr (splitConfinedGroups (fun _ ↦ X) S)).trans
    MeasurableEquiv.prodAssoc.symm

/-- A jointly measurable selection coefficient is a pullback from the
random record and all positions outside the retained set. -/
theorem OpenArmEndpointModel.selectionWeight_randomExterior_pullback
    (m : Z → OpenArmEndpointModel I X V E A) (q : ℝ) (s : V → Bool)
    (S : Finset I) (hS : ∀ z, S ⊆ (m z).freePairs s)
    (hSel : Measurable (fun p : Z × (I → X) ↦ (m p.1).selectionWeight q s p.2)) :
    ∃ h : Z × ({i // i ∉ S} → X) → ℝ, Measurable h ∧
      ∀ p : Z × (I → X), (m p.1).selectionWeight q s p.2 = h (splitOpenArmRecordedPositions S p).1 := by
  let c : S → X := fun _ ↦ Classical.choice (inferInstance : Nonempty X)
  let T := splitOpenArmRecordedPositions (Z := Z) (X := X) S
  let G (p : Z × (I → X)) := (m p.1).selectionWeight q s p.2
  let h (z : Z × ({i // i ∉ S} → X)) := G (T.symm (z, c))
  have hh : Measurable h := (hSel.comp T.symm.measurable).comp (measurable_id.prodMk measurable_const)
  refine ⟨h, hh, fun p ↦ ?_⟩
  change G p = G (T.symm ((T p).1, c))
  have hEq : G (T.symm (T p)) = G (T.symm ((T p).1, c)) := by
    change (m p.1).selectionWeight q s ((splitConfinedGroups (fun _ ↦ X) S).symm
      ((T p).1.2, (T p).2)) =
        (m p.1).selectionWeight q s ((splitConfinedGroups (fun _ ↦ X) S).symm ((T p).1.2, c))
    exact (m p.1).selectionWeight_split_recorded q s S (hS p.1) _ _ _
  rw [T.symm_apply_apply] at hEq
  exact hEq

set_option maxHeartbeats 1100000 in
/-- At a fixed expansion selection the actual exterior variable remains
in the joint measure. Subject to the paired Gibbs factorization of the
endpoint base, the retained coordinates use the fixed-position exclusions
and the normalized Gibbs kernel, with the selection entirely in the
record's marginal density. The law need not be normalized globally. -/
theorem OpenArmEndpointModel.recordedExteriorSummand_map_split_retained
    (m : Z → OpenArmEndpointModel I X V E A)
    (ν : Measure Z) [SigmaFinite ν] (μ : Measure X) [IsFiniteMeasure μ]
    (q : ℝ) (s : V → Bool) (S : Finset I) (hS : ∀ z, S ⊆ (m z).freePairs s)
    (hSel : Measurable (fun p : Z × (I → X) ↦ (m p.1).selectionWeight q s p.2))
    (c : Z → ℝ≥0∞) (hc : Measurable c) (f : Z → I → X → ℝ)
    (hf : ∀ i, Measurable (fun p : Z × X ↦ f p.1 i p.2)) (hf₀ : ∀ z i x, 0 ≤ f z i x)
    (hInt : ∀ z i, Integrable (f z i) μ)
    (bad : X → X → Prop) [DecidableRel bad]
    (hBad : MeasurableSet {p : X × X | bad p.1 p.2}) :
    let T := splitOpenArmRecordedPositions (Z := Z) (X := X) S
    let H (x y : X) : ℝ := if bad x y then 0 else 1
    let F := fun p : Z × (I → X) ↦ deletionPositionGibbsWeight
      (Finset.univ.filter fun e : I × I ↦ e.1 ≠ e.2) (f p.1) H p.2
    let G := fun p : (Z × ({i // i ∉ S} → X)) × (S → X) ↦
      deletionRetainedPositionWeight S bad (f p.1.1) (p.1.2, p.2)
    let P := (ν.prod (Measure.pi fun _ : I ↦ μ)).withDensity
      (fun p ↦ (c p.1 * ENNReal.ofReal (F p)) * ENNReal.ofReal ((m p.1).selectionWeight q s p.2))
    let μS := Measure.pi (fun _ : S ↦ μ)
    P.map T = (P.map (Prod.fst ∘ T)) ⊗ₘ deletionExteriorConditional μS G := by
  intro T H F G P μS
  let Y := Z × ({i // i ∉ S} → X)
  let μU := Measure.pi (fun _ : {i // i ∉ S} ↦ μ)
  let split := splitConfinedGroups (fun _ ↦ X) S
  have hT : MeasurePreserving T (ν.prod (Measure.pi (fun _ : I ↦ μ))) ((ν.prod μU).prod μS) :=
    ((measurePreserving_prodAssoc ν μU μS).symm MeasurableEquiv.prodAssoc).comp
      ((MeasurePreserving.id ν).prod (measurePreserving_splitConfinedGroups S (fun _ : I ↦ μ)))
  obtain ⟨h, hh, hEq⟩ := selectionWeight_randomExterior_pullback m q s S hS hSel
  let E (z : Y) := deletionPositionGibbsWeight
    (Finset.univ.filter fun e : {i // i ∉ S} × {i // i ∉ S} ↦ e.1 ≠ e.2)
    (fun i ↦ f z.1 i) H z.2
  let b (z : Y) := c z.1 * ENNReal.ofReal (E z * h z)
  have hH : Measurable (Function.uncurry H) := measurable_const.piecewise hBad measurable_const
  have hH₀ (x y : X) : 0 ≤ H x y ∧ H x y ≤ 1 := by unfold H; split <;> norm_num
  have hE₀ (z : Y) : 0 ≤ E z :=
    mul_nonneg (Finset.prod_nonneg fun i _ ↦ hf₀ z.1 i _) (Finset.prod_nonneg fun _ _ ↦ (hH₀ _ _).1)
  have hE : Measurable E := by
    have hCoord (i : {i // i ∉ S}) : Measurable (fun z : Y ↦ z.2 i) :=
      (measurable_pi_apply i).comp measurable_snd
    exact (Finset.measurable_prod (Finset.univ : Finset {i // i ∉ S}) (fun i _ ↦
      (hf i).comp (measurable_fst.prodMk (hCoord i)))).mul
      (Finset.measurable_prod (Finset.univ.filter fun e : {i // i ∉ S} × {i // i ∉ S} ↦ e.1 ≠ e.2)
        (fun e _ ↦ hH.comp ((hCoord e.1).prodMk (hCoord e.2))))
  have hb : Measurable b := (hc.comp measurable_fst).mul (hE.mul hh).ennreal_ofReal
  have hG : Measurable G := by
    have hv (i : S) : Measurable (fun p : Y × (S → X) ↦ p.2 i) :=
      (measurable_pi_apply i).comp measurable_snd
    have hy (j : {i // i ∉ S}) : Measurable (fun p : Y × (S → X) ↦ p.1.2 j) :=
      (measurable_pi_apply j).comp measurable_fst.snd
    have hSet (i : S) : MeasurableSet
        {p : Y × (S → X) | p.2 i ∈ deletionRetainedPositionMask S bad p.1.2} := by
      have he : {p : Y × (S → X) | p.2 i ∈ deletionRetainedPositionMask S bad p.1.2} =
          ⋂ j : {i // i ∉ S}, ((fun p ↦ (p.2 i, p.1.2 j)) ⁻¹' {t : X × X | bad t.1 t.2})ᶜ ∩
            ((fun p ↦ (p.1.2 j, p.2 i)) ⁻¹' {t : X × X | bad t.1 t.2})ᶜ := by
        ext p
        simp [deletionRetainedPositionMask]
      rw [he]
      exact MeasurableSet.iInter fun j ↦ ((hv i).prodMk (hy j) hBad).compl.inter
        ((hy j).prodMk (hv i) hBad).compl
    exact (Finset.measurable_prod (Finset.univ : Finset S) (fun i _ ↦
      ((hf i).comp (measurable_fst.fst.prodMk (hv i))).indicator (hSet i))).mul
      (Finset.measurable_prod (Finset.univ.filter fun e : S × S ↦ e.1 ≠ e.2)
        (fun e _ ↦ hH.comp ((hv e.1).prodMk (hv e.2))))
  have hG₀ (p : Y × (S → X)) : 0 ≤ G p :=
    mul_nonneg (Finset.prod_nonneg fun i _ ↦ indicator_nonneg (fun _ _ ↦ hf₀ p.1.1 i _) _)
      (Finset.prod_nonneg fun _ _ ↦ (hH₀ _ _).1)
  have hGInt (y : Y) : Integrable (fun v ↦ G (y, v)) μS := by
    have hDom := Integrable.fintype_prod_dep (fun i : S ↦ hInt y.1 i)
    refine hDom.mono_nonneg (hG.comp measurable_prodMk_left).aestronglyMeasurable
      (Eventually.of_forall fun v ↦ hG₀ (y, v)) (Eventually.of_forall fun v ↦ ?_)
    let g := deletionRetainedPositionUnary S bad (f y.1) y.2
    have hg₀ (i : S) : 0 ≤ g i (v i) := indicator_nonneg (fun _ _ ↦ hf₀ y.1 i _) _
    have hle (i : S) : g i (v i) ≤ f y.1 i (v i) := indicator_le_self' (fun _ _ ↦ hf₀ y.1 i _) _
    have hEdge : (∏ e ∈ Finset.univ.filter (fun e : S × S ↦ e.1 ≠ e.2), H (v e.1) (v e.2)) ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ ↦ (hH₀ _ _).1) (fun _ _ ↦ (hH₀ _ _).2)
    calc
      G (y, v) ≤ ∏ i : S, g i (v i) := mul_le_of_le_one_right
        (Finset.prod_nonneg (fun i _ ↦ hg₀ i)) hEdge
      _ ≤ _ := Finset.prod_le_prod₀ (fun i _ ↦ hg₀ i) (fun i _ ↦ hle i)
  let d (p : Y × (S → X)) := b p.1 * ENNReal.ofReal (G p)
  have hd : Measurable d := (hb.comp measurable_fst).mul hG.ennreal_ofReal
  have hPull (p : Z × (I → X)) :
      (c p.1 * ENNReal.ofReal (F p)) * ENNReal.ofReal ((m p.1).selectionWeight q s p.2) = d (T p) := by
    have hSplit : F p = E (T p).1 * G (T p) := by
      have he := deletionPositionGibbsWeight_split_retained S bad (f p.1) (split p.2).1 (split p.2).2
      rw [split.symm_apply_apply] at he
      exact he
    rw [hSplit, hEq, ENNReal.ofReal_mul (hE₀ (T p).1)]
    change c p.1 * (ENNReal.ofReal (E (T p).1) * ENNReal.ofReal (G (T p))) * ENNReal.ofReal (h (T p).1) =
      (c p.1 * ENNReal.ofReal (E (T p).1 * h (T p).1)) * ENNReal.ofReal (G (T p))
    rw [ENNReal.ofReal_mul (hE₀ (T p).1)]
    ac_rfl
  have hJoint : P.map T = ((ν.prod μU).prod μS).withDensity d := by
    unfold P
    rw [show (fun p ↦ (c p.1 * ENNReal.ofReal (F p)) *
      ENNReal.ofReal ((m p.1).selectionWeight q s p.2)) = d ∘ T from funext hPull]
    exact map_withDensity_comp_of_preserving hT hd
  let ρ := (ν.prod μU).withDensity (fun y ↦ b y * ENNReal.ofReal (∫ v, G (y, v) ∂μS))
  have hRaw : P.map T = ρ ⊗ₘ deletionExteriorConditional μS G :=
    hJoint.trans (unnormalizedGibbs_eq_compProd (ν.prod μU) μS b hb hG hG₀ hGInt)
  have hMarg : P.map (Prod.fst ∘ T) = ρ := by
    rw [← Measure.map_map measurable_fst T.measurable, hJoint, map_fst_withDensity_prod hd]
    congr 1
    funext y
    have hg : Measurable (fun v : S → X ↦ ENNReal.ofReal (G (y, v))) :=
      (hG.comp measurable_prodMk_left).ennreal_ofReal
    change (∫⁻ v, b y * ENNReal.ofReal (G (y, v)) ∂μS) = _
    rw [lintegral_const_mul _ hg,
      ← ofReal_integral_eq_lintegral_ofReal (hGInt y) (Eventually.of_forall fun v ↦ hG₀ (y, v))]
  rw [hMarg]
  exact hRaw

end
end BoseEinstein
