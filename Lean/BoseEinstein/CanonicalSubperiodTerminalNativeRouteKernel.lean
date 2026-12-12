import BoseEinstein.CanonicalSubperiodTerminalNativeSampler
import BoseEinstein.CanonicalSubperiodTerminalNativeNamedRoute

/-! # The native sampler averages precisely the fixed-tag route laws -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set GoodSiteRouting OpenArmFreezeContext
open scoped ENNReal Classical

noncomputable section

variable (b : Box) (j : CanonicalSubperiodPairStratum b)

local instance nativeRouteKernelEquivMeasurableSpace {A B : Type} : MeasurableSpace (A ≃ B) := ⊤
local instance nativeRouteKernelEquivMeasurableSingleton {A B : Type} : MeasurableSingletonClass (A ≃ B) :=
  ⟨fun _ ↦ trivial⟩

local notation "F" => Subtype.val (Sigma.fst (Sigma.fst j))
local notation "s" => Sigma.snd (Sigma.fst j)
local notation "D" => subperiodSplitRecordedMarkSet b F s
local notation "τ" => canonicalRecordedAnchorRepresentative D (Sigma.fst (Sigma.snd j))
local notation "σ" => canonicalRecordedAnchorRepresentative D (Sigma.fst (Sigma.snd (Sigma.snd j)))
local notation "π" => Sigma.snd (Sigma.snd (Sigma.snd j))
local notation "Anchor" => CanonicalSubperiodPairAnchor b j
local notation "Free" => CanonicalFreeMarks D
local notation "Names" => (Free ≃ Anchor)
local notation "Pos" => Torus b.side
local notation "Ω" => SubperiodRemainder b
local notation "E[" c "]" => CanonicalSubperiodPairCellFibre b j c
local notation "split[" c "]" => canonicalSubperiodPairCellSplit b j c
local notation "tag[" m "]" => canonicalSubperiodPairOriginalRootTag b F s τ σ m
local notation "Left[" m "]" => CanonicalAvailableAnchors D (SubperiodRemainderTag.leftAssignment tag[m])
local notation "emb[" c "," root "]" => canonicalSubperiodPairCellRouteEmbedding b j c root
local notation "initial" => canonicalRepresentativeFreeAnchors D τ
local notation "nameLaw" => (Fintype.card Names : ℝ≥0∞)⁻¹ • (Measure.count : Measure Names)
local notation "RouteNames[" c "," root "," a "]" => ({i : Free // i ≠ root} ≃ {i : Left[root] // i ≠ emb[c, root] a})

set_option maxHeartbeats 1600000 in
private theorem pairCellLabelKernel_apply {m : ℕ} (c : CanonicalSubperiodPairCellCode b j m)
    (κ : Kernel E[c] (c.1 → Pos)) [IsMarkovKernel κ] (a : c.1) (e : E[c]) :
    canonicalSubperiodPairCellLabelKernel b j c κ a e =
      ((nameLaw).prod (κ e)).map (fun p : Names × (c.1 → Pos) ↦
        canonicalSubperiodPairNamedErase b F s τ σ π p.1 a.val (split[c].symm (e, p.2))) := by
  let φ (p : Names × (E[c] × (c.1 → Pos))) := canonicalSubperiodPairNamedErase b F s τ σ π p.1 a.val
    (split[c].symm p.2)
  have hφ : Measurable φ := measurable_from_prod_countable_right fun n ↦
    (measurable_canonicalSubperiodPairNamedErase b F s τ σ π n a.val).comp split[c].symm.measurable
  change (((Kernel.const E[c] (nameLaw)) ×ₖ (Kernel.id ×ₖ κ)).map φ) e = _
  rw [Kernel.map_apply _ hφ, Kernel.prod_apply, Kernel.const_apply, Kernel.prod_apply,
    Kernel.id_apply, Measure.dirac_prod]
  have hProd := Measure.map_prod_map (nameLaw) (κ e) measurable_id
    (measurable_const.prodMk measurable_id : Measurable (Prod.mk e))
  rw [Measure.map_id] at hProd
  rw [hProd]
  have hMk : Measurable (Prod.mk e : (c.1 → Pos) → E[c] × (c.1 → Pos)) :=
    measurable_const.prodMk measurable_id
  exact Measure.map_map hφ (measurable_id.prodMap hMk)


set_option maxHeartbeats 1600000 in
private theorem pairCellLabelKernel_eq_sum_names {m : ℕ} (c : CanonicalSubperiodPairCellCode b j m)
    (κ : Kernel E[c] (c.1 → Pos)) [IsMarkovKernel κ] (a : c.1) (e : E[c]) :
    canonicalSubperiodPairCellLabelKernel b j c κ a e =
      (Fintype.card Names : ℝ≥0∞)⁻¹ • ∑ n : Names, (κ e).map
        (fun u ↦ canonicalSubperiodPairNamedErase b F s τ σ π n a.val (split[c].symm (e, u))) := by
  let φ (p : Names × (c.1 → Pos)) := canonicalSubperiodPairNamedErase b F s τ σ π p.1 a.val
    (split[c].symm (e, p.2))
  have hφ : Measurable φ := measurable_from_prod_countable_right fun n ↦
    (measurable_canonicalSubperiodPairNamedErase b F s τ σ π n a.val).comp
      (split[c].symm.measurable.comp (measurable_const.prodMk measurable_id))
  rw [pairCellLabelKernel_apply, Measure.prod_smul_left, Measure.count, Measure.prod_sum_left,
    Measure.map_smul _ hφ.aemeasurable, Measure.map_sum hφ.aemeasurable, Measure.sum_fintype]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  rw [Measure.dirac_prod, Measure.map_map hφ measurable_prodMk_left]
  rfl

/-- For a fixed drawn original root name, use exactly the uniformly
renamed surviving configurations from the fixed-tag route theorem. -/
def canonicalSubperiodPairCellFixedRootRouteMeasure {m : ℕ} (c : CanonicalSubperiodPairCellCode b j m)
    (root : Free) (a : c.1) (e : E[c]) (μ : Measure (c.1 → Pos)) : Measure Ω :=
  (Fintype.card RouteNames[c, root, a] : ℝ≥0∞)⁻¹ •
    ∑ n : RouteNames[c, root, a], μ.map (deletionCanonicalNamedRouteReadout b tag[root] emb[c, root] a
      (canonicalSubperiodPairCellRouteHeld b j c root e) e.1 e.2.1 n)

local notation "routeMeasure" => canonicalSubperiodPairCellFixedRootRouteMeasure b j

set_option maxHeartbeats 1800000 in
/-- The actual conditional physical-label kernel is the uniform mixture of
the fixed-root canonical route readouts. This equality is pointwise in the
native exterior and uses the same retained sample in every root fibre. -/
theorem canonicalSubperiodPairCellLabelKernel_eq_fixedRootSum
    {m : ℕ} (c : CanonicalSubperiodPairCellCode b j m) (κ : Kernel E[c] (c.1 → Pos))
    [IsMarkovKernel κ] (a : c.1) (e : E[c]) :
    canonicalSubperiodPairCellLabelKernel b j c κ a e =
      (Fintype.card Free : ℝ≥0∞)⁻¹ • ∑ root : Free, routeMeasure c root a e (κ e) := by
  rw [pairCellLabelKernel_eq_sum_names]
  ext A hA
  rw [Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply,
    Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply]
  let T (z : Σ root : Free, {k : Free // k ≠ root} ≃ {i : Anchor // i ≠ a.val}) :=
    ((κ e).map (fun u ↦ canonicalSubperiodPairComplementReadout b F s τ σ a.val z.1 z.2
      ((split[c].symm (e, u)).1, (split[c].symm (e, u)).2.1,
        deletionRetainedRemainder a.val (split[c].symm (e, u)).2.2))) A
  have hSum := sum_openArmExposeDeletedName_uniform initial a.val T
  calc
    _ = (Fintype.card Names : ℝ≥0∞)⁻¹ * ∑ n : Names, T (openArmExposeDeletedName a.val n) := by
      congr 1
      apply Finset.sum_congr rfl
      intro n _
      exact congrArg (fun f ↦ ((κ e).map f) A) (funext fun u ↦
        canonicalSubperiodPairNamedErase_eq_complement b F s τ σ π n a.val (split[c].symm (e, u)))
    _ = (Fintype.card Free : ℝ≥0∞)⁻¹ * ∑ root : Free,
        (Fintype.card ({k : Free // k ≠ root} ≃ {i : Anchor // i ≠ a.val}) : ℝ≥0∞)⁻¹ *
          ∑ n : {k : Free // k ≠ root} ≃ {i : Anchor // i ≠ a.val}, T ⟨root, n⟩ := hSum
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro root _
      let d := canonicalSubperiodPairRootIncomingComplement b F s τ σ a.val root
      let N := {k : Free // k ≠ root} ≃ {i : Anchor // i ≠ a.val}
      let V : N ≃ RouteNames[c, root, a] := Equiv.equivCongr (Equiv.refl _) d
      let read (n : RouteNames[c, root, a]) := deletionCanonicalNamedRouteReadout b tag[root] emb[c, root] a
        (canonicalSubperiodPairCellRouteHeld b j c root e) e.1 e.2.1 n
      unfold canonicalSubperiodPairCellFixedRootRouteMeasure
      rw [Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply, ← Fintype.card_congr V]
      congr 1
      change (∑ n : N, T ⟨root, n⟩) = ∑ n : RouteNames[c, root, a], ((κ e).map (read n)) A
      rw [← V.sum_comp (fun n ↦ ((κ e).map (read n)) A)]
      apply Finset.sum_congr rfl
      intro n _
      exact congrArg (fun f ↦ ((κ e).map f) A) (funext fun u ↦
        canonicalSubperiodPairCellComplementReadout_eq_namedRoute b j c root a n e u)


private theorem toSignedMeasure_finite_scaled_sum
    {I X : Type*} [Fintype I] [MeasurableSpace X] (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (M : I → Measure X) [∀ i, IsFiniteMeasure (M i)] :
    ∃ h : IsFiniteMeasure (c • ∑ i, M i),
      @Measure.toSignedMeasure X _ (c • ∑ i, M i) h =
        c.toReal • ∑ i, (M i).toSignedMeasure := by
  have h : IsFiniteMeasure (c • ∑ i, M i) := by
    refine ⟨?_⟩
    rw [Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply]
    exact ENNReal.mul_lt_top hc.lt_top (ENNReal.sum_lt_top.mpr (fun i _ ↦ measure_lt_top (M i) univ))
  refine ⟨h, ?_⟩
  ext A hA
  rw [Measure.toSignedMeasure_apply_measurable hA, Measure.real_def, Measure.smul_apply, smul_eq_mul,
    Measure.finsetSum_apply, ENNReal.toReal_mul, _root_.smul_apply, smul_eq_mul,
    ENNReal.toReal_sum (fun i _ ↦ (measure_lt_top (M i) A).ne)]
  congr 1
  let ev : SignedMeasure X →+ ℝ :=
    { toFun := fun μ ↦ μ A, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  change (∑ i, (M i A).toReal) = ev (∑ i, (M i).toSignedMeasure)
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (Measure.toSignedMeasure_apply_measurable hA).symm

set_option maxHeartbeats 1750000 in
/-- On each fixed original-root tag the positive kernel component has as
its signed measure exactly the law used in the total variation estimate. -/
theorem canonicalSubperiodPairCellFixedRootRouteMeasure_toSignedMeasure
    {m : ℕ} (c : CanonicalSubperiodPairCellCode b j m) (root : Free) (a : c.1)
    (e : E[c]) (μ : Measure (c.1 → Pos)) [IsFiniteMeasure μ] :
    ∃ h : IsFiniteMeasure (routeMeasure c root a e μ),
      @Measure.toSignedMeasure _ _ (routeMeasure c root a e μ) h =
        deletionCanonicalUniformRouteLaw b tag[root] emb[c, root] a
          (canonicalSubperiodPairCellRouteHeld b j c root e) e.1 e.2.1 μ := by
  let n : Names := (initial).trans (Equiv.swap (initial root) a.val)
  have hn : n.symm a.val = root := n.symm_apply_eq.mpr (by
    exact (Equiv.swap_apply_left (initial root) a.val).symm)
  let d := canonicalSubperiodPairRootIncomingComplement b F s τ σ a.val root
  let : Nonempty RouteNames[c, root, a] := ⟨(openArmNameComplement root a.val ⟨n, hn⟩).trans d⟩
  have hCard : (Fintype.card RouteNames[c, root, a] : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := RouteNames[c, root, a])).ne'
  have hInv : (Fintype.card RouteNames[c, root, a] : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hCard)).ne
  let read (n : RouteNames[c, root, a]) := deletionCanonicalNamedRouteReadout b tag[root] emb[c, root] a
    (canonicalSubperiodPairCellRouteHeld b j c root e) e.1 e.2.1 n
  let P (n : RouteNames[c, root, a]) := μ.map (read n)
  have (n : RouteNames[c, root, a]) : IsFiniteMeasure (P n) := inferInstanceAs (IsFiniteMeasure (μ.map (read n)))
  obtain ⟨h, he⟩ := toSignedMeasure_finite_scaled_sum (Fintype.card RouteNames[c, root, a] : ℝ≥0∞)⁻¹ hInv P
  refine ⟨h, ?_⟩
  have hScalar : ((Fintype.card RouteNames[c, root, a] : ℝ≥0∞)⁻¹).toReal =
      (Fintype.card RouteNames[c, root, a] : ℝ)⁻¹ := by simp
  exact he.trans (congrArg (fun x : ℝ ↦ x • ∑ n, (P n).toSignedMeasure) hScalar)

end
end BoseEinstein
