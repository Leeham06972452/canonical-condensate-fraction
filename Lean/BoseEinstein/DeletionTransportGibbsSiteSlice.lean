import BoseEinstein.DeletionTransportGibbsEdgeLoss
import BoseEinstein.DeletionTransportSingleSite

/-! # Gibbs partition losses on one position coordinate -/

namespace BoseEinstein

open Filter MeasureTheory

noncomputable section

variable {I X : Type*} [Fintype I] [DecidableEq I]

/-- Write the Gibbs weight in position coordinates. -/
def deletionPositionGibbsWeight (T : Finset (I × I)) (f : I → X → ℝ) (H : X → X → ℝ)
    (u : I → X) : ℝ :=
  (∏ a, f a (u a)) * ∏ e ∈ T, H (u e.1) (u e.2)

theorem deletionGibbsWeight_eq_position {J : Type*} {V : J → Type*}
    [Fintype J] [∀ j, Fintype (V j)] (T : Finset ((Σ j, V j) × (Σ j, V j)))
    (f : (j : J) → V j → X → ℝ) (H : X → X → ℝ) (u : (j : J) → V j → X) :
    deletionGibbsWeight T f H u =
      deletionPositionGibbsWeight T (fun a ↦ f a.1 a.2) H (fun a ↦ u a.1 a.2) :=
  rfl

/-- The edges incident to the coordinate being integrated. -/
def deletionIncidentEdges (T : Finset (I × I)) (a : I) : Finset (I × I) :=
  T.filter fun e ↦ e.1 = a ∨ e.2 = a

/-- The forbidden region of an edge as a function of the varying site. -/
def deletionSiteForbidden (bad : X → X → Prop) (u : I → X) (a : I) (e : I × I) : Set X :=
  {x | bad (Function.update u a x e.1) (Function.update u a x e.2)}

private theorem deletionPositionGibbsWeight_update
    (T : Finset (I × I)) (f : I → X → ℝ) (bad : X → X → Prop)
    [DecidableRel bad] (u : I → X) (a : I) (x : X) :
    deletionPositionGibbsWeight T f (fun x y ↦ if bad x y then 0 else 1) (Function.update u a x) =
      ((∏ b ∈ Finset.univ.erase a, f b (u b)) *
        ∏ e ∈ T.filter (fun e ↦ ¬ (e.1 = a ∨ e.2 = a)), if bad (u e.1) (u e.2) then 0 else 1) *
      ((⋃ e ∈ deletionIncidentEdges T a, deletionSiteForbidden bad u a e)ᶜ).indicator (f a) x := by
  let v := Function.update u a x
  let p (e : I × I) := e.1 = a ∨ e.2 = a
  let W (e : I × I) : ℝ := if bad (v e.1) (v e.2) then 0 else 1
  let s := deletionIncidentEdges T a
  have hs : s = T.filter p := rfl
  have hSite : (∏ b, f b (v b)) = (∏ b ∈ Finset.univ.erase a, f b (u b)) * f a x := by
    rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ a)]
    change (∏ b ∈ Finset.univ.erase a, f b (v b)) * f a (v a) = _
    rw [show v a = x from Function.update_self a x u]
    congr 1
    exact Finset.prod_congr rfl fun b hb ↦ by simp only [v, Function.update_of_ne (Finset.mem_erase.mp hb).1]
  have hRest : (∏ e ∈ T.filter (fun e ↦ ¬ p e), W e) =
      ∏ e ∈ T.filter (fun e ↦ ¬ p e), if bad (u e.1) (u e.2) then 0 else 1 := by
    refine Finset.prod_congr rfl fun e he ↦ ?_
    have hn := not_or.mp (Finset.mem_filter.mp he).2
    simp only [W, v, Function.update_of_ne hn.1, Function.update_of_ne hn.2]
  have hS : f a x * (∏ e ∈ s, W e) =
      ((⋃ e ∈ s, deletionSiteForbidden bad u a e)ᶜ).indicator (f a) x := by
    by_cases hx : x ∈ ⋃ e ∈ s, deletionSiteForbidden bad u a e
    · obtain ⟨e, he, hex⟩ := Set.mem_iUnion₂.mp hx
      have hW : W e = 0 := ite_eq_left hex
      rw [Finset.prod_eq_zero he hW, mul_zero, Set.indicator_of_notMem]
      simpa only [Set.mem_compl_iff, not_not] using hx
    · have hW : ∀ e ∈ s, W e = 1 := fun e he ↦ ite_eq_right fun he' ↦
        hx (Set.mem_iUnion₂.mpr ⟨e, he, he'⟩)
      rw [Finset.prod_eq_one hW, mul_one, Set.indicator_of_mem hx]
  change (∏ b, f b (v b)) * (∏ e ∈ T, W e) = _
  have hEdges := Finset.prod_filter_mul_prod_filter_not T p W
  rw [hSite, ← hEdges, ← hs, hRest, ← hS]
  ring

variable [MeasurableSpace X]

omit [Fintype I] in
private theorem measurable_deletionSiteForbidden
    (bad : X → X → Prop) (hBad : MeasurableSet {p : X × X | bad p.1 p.2})
    (u : I → X) (a : I) (e : I × I) :
    MeasurableSet (deletionSiteForbidden bad u a e) := by
  have hCoord (b : I) : Measurable (fun x ↦ Function.update u a x b) := by
    by_cases hb : b = a
    · subst b
      rw [show (fun x : X ↦ Function.update u a x a) = id from
        funext fun x ↦ Function.update_self a x u]
      exact measurable_id
    · simpa only [Function.update_of_ne hb] using (measurable_const : Measurable (fun _ : X ↦ u b))
  exact ((hCoord e.1).prodMk (hCoord e.2)) hBad

omit [Fintype I] in
private theorem deletionSiteForbidden_volume_le (μ : Measure X)
    (bad : X → X → Prop) (hSym : ∀ x y, bad x y ↔ bad y x) {v : ℝ}
    (hVol : ∀ y, μ.real {x | bad x y} ≤ v)
    (u : I → X) (a : I) (e : I × I) (hNoLoop : e.1 ≠ e.2)
    (hInc : e.1 = a ∨ e.2 = a) : μ.real (deletionSiteForbidden bad u a e) ≤ v := by
  rcases hInc with he | he
  · have hne : e.2 ≠ a := fun h ↦ hNoLoop (he.trans h.symm)
    simpa only [deletionSiteForbidden, he, Function.update_self, Function.update_of_ne hne] using hVol (u e.2)
  · have hne : e.1 ≠ a := fun h ↦ hNoLoop (h.trans he.symm)
    simpa only [deletionSiteForbidden, he, Function.update_self, Function.update_of_ne hne, hSym (u e.1)]
      using hVol (u e.1)

/-- Conditional on the other positions, enforcing an edge at the varying
endpoint costs at most the single-site estimate. -/
theorem deletionPositionGibbsPartition_update_ge
    (μ : Measure X) [IsFiniteMeasure μ] (T : Finset (I × I)) (f : I → X → ℝ)
    (bad : X → X → Prop) [DecidableRel bad] (u : I → X) (a : I) {e : I × I}
    (he : e ∉ T) (hInc : e.1 = a ∨ e.2 = a) (hNoLoop : ∀ t ∈ insert e T, t.1 ≠ t.2)
    (hBad : MeasurableSet {p : X × X | bad p.1 p.2}) (hSym : ∀ x y, bad x y ↔ bad y x)
    (hf : Integrable (f a) μ) (hNorm : (∫ x, f a x ∂μ) = 1) (hf₀ : ∀ b x, 0 ≤ f b x)
    {M v ε : ℝ} {d : ℕ} (hM₀ : 0 ≤ M) (hM : ∀ᵐ x ∂μ, f a x ≤ M)
    (hv : 0 ≤ v) (hVol : ∀ y, μ.real {x | bad x y} ≤ v)
    (hD : (deletionIncidentEdges T a).card ≤ d) (hSmall : 0 < 1 - M * ((d : ℝ) * v))
    (hε : M * v / (1 - M * ((d : ℝ) * v)) ≤ ε) :
    (1 - ε) * (∫ x, deletionPositionGibbsWeight T f
        (fun x y ↦ if bad x y then 0 else 1) (Function.update u a x) ∂μ) ≤
      ∫ x, deletionPositionGibbsWeight (insert e T) f
        (fun x y ↦ if bad x y then 0 else 1) (Function.update u a x) ∂μ := by
  let s := deletionIncidentEdges T a
  let B := deletionSiteForbidden bad u a
  let W := ((⋃ t ∈ s, B t)ᶜ).indicator (f a)
  let C := (∏ b ∈ Finset.univ.erase a, f b (u b)) *
    ∏ t ∈ T.filter (fun t ↦ ¬ (t.1 = a ∨ t.2 = a)), if bad (u t.1) (u t.2) then (0 : ℝ) else 1
  have hC : 0 ≤ C := mul_nonneg (Finset.prod_nonneg fun b _ ↦ hf₀ b _)
    (Finset.prod_nonneg fun _ _ ↦ by split <;> norm_num)
  have hCast : (s.card : ℝ) ≤ d := by exact_mod_cast hD
  have hCap : M * ((s.card : ℝ) * v) ≤ M * ((d : ℝ) * v) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCast hv) hM₀
  have hSmall' : 0 < 1 - M * ((s.card : ℝ) * v) :=
    hSmall.trans_le (sub_le_sub_left hCap _)
  have hPart := deletionSingleSite_partition_ge_of_extra_exclusion (μ := μ) s B hf hNorm
    (fun t _ ↦ measurable_deletionSiteForbidden bad hBad u a t)
    (fun t ht ↦ deletionSiteForbidden_volume_le μ bad hSym hVol u a t
      (hNoLoop t (Finset.mem_insert_of_mem ((Finset.mem_filter.mp ht).1))) (Finset.mem_filter.mp ht).2)
    (measurable_deletionSiteForbidden bad hBad u a e)
    (deletionSiteForbidden_volume_le μ bad hSym hVol u a e (hNoLoop e (Finset.mem_insert_self _ _)) hInc)
    hv hM₀ hM hSmall'
  have hErr : M * v / (1 - M * ((s.card : ℝ) * v)) ≤ ε :=
    (div_le_div_of_nonneg_left (mul_nonneg hM₀ hv) hSmall (sub_le_sub_left hCap _)).trans hε
  have hW₀ : 0 ≤ ∫ x, W x ∂μ :=
    integral_nonneg (fun x ↦ Set.indicator_nonneg (fun y _ ↦ hf₀ a y) x)
  have hScaled : (1 - ε) * (∫ x, W x ∂μ) ≤ ∫ x, (B e)ᶜ.indicator W x ∂μ :=
    (mul_le_mul_of_nonneg_right (sub_le_sub_left hErr _) hW₀).trans hPart
  have hOld (x : X) : deletionPositionGibbsWeight T f
      (fun x y ↦ if bad x y then 0 else 1) (Function.update u a x) = C * W x :=
    deletionPositionGibbsWeight_update T f bad u a x
  have hNew (x : X) : deletionPositionGibbsWeight (insert e T) f
      (fun x y ↦ if bad x y then 0 else 1) (Function.update u a x) = C * (B e)ᶜ.indicator W x := by
    let v := Function.update u a x
    let H (p q : X) : ℝ := if bad p q then 0 else 1
    have hFactor : deletionPositionGibbsWeight (insert e T) f H v =
        deletionPositionGibbsWeight T f H v * H (v e.1) (v e.2) := by
      unfold deletionPositionGibbsWeight
      rw [Finset.prod_insert he]
      ring
    change deletionPositionGibbsWeight (insert e T) f H v = _
    rw [hFactor, hOld]
    by_cases h : x ∈ B e
    · simp only [H, ite_eq_left (show bad (v e.1) (v e.2) from h), mul_zero,
        Set.indicator_of_notMem (show x ∉ (B e)ᶜ from fun hn ↦ hn h)]
    · rw [Set.indicator_of_mem (show x ∈ (B e)ᶜ from h)]
      simp only [H, ite_eq_right (show ¬ bad (v e.1) (v e.2) from h), mul_one]
  simp_rw [hOld, hNew, integral_const_mul]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hScaled hC

end
end BoseEinstein
