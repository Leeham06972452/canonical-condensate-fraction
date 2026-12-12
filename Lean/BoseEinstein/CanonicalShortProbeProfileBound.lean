import BoseEinstein.CanonicalShortProbeProfileSize
import BoseEinstein.LongPathLowerBoundCycleSelection
import BoseEinstein.FiniteCycleInsertion

/-! Canonical short-cycle coefficients with the exact complementary bath partition. -/

namespace BoseEinstein

open Classical MeasureTheory Set
open scoped ENNReal
open private image_loopSelectedLabelsSplit_inr from BoseEinstein.LongPathLowerBoundCycleSelection

noncomputable section

private theorem shortCycleFamily_eq_of_union_eq {N Q : ℕ} (σ : Equiv.Perm (Fin N))
    {S U : Finset (Finset (Fin N))} (hS : S ⊆ canonicalShortCycleSets σ Q)
    (hU : U ⊆ canonicalShortCycleSets σ Q) (hEq : S.biUnion id = U.biUnion id) : S = U := by
  suffices h : ∀ {V W : Finset (Finset (Fin N))}, V ⊆ canonicalShortCycleSets σ Q →
      W ⊆ canonicalShortCycleSets σ Q → V.biUnion id = W.biUnion id → V ⊆ W from
    Finset.Subset.antisymm (h hS hU hEq) (h hU hS hEq.symm)
  intro V W hV hW hVU s hs
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hV hs)
  have hj : j ∈ canonicalCycleLabels σ j := mem_canonicalCycleLabels.mpr Equiv.Perm.SameCycle.rfl
  obtain ⟨u, hu, hju⟩ := Finset.mem_biUnion.mp
    (hVU ▸ Finset.mem_biUnion.mpr ⟨canonicalCycleLabels σ j, hs, hj⟩)
  by_contra hNo
  have hne : canonicalCycleLabels σ j ≠ u := fun h ↦ hNo (h ▸ hu)
  exact Finset.disjoint_left.mp (canonicalShortCycleSets_pairwiseDisjoint σ Q (hV hs) (hW hu) hne) hj hju

/-- The selected block's free test, restricted to the exact target
multiplicities. The profile entries are natural numbers because the
original and selected boxes have different label counts. -/
def canonicalShortProbeFreeProfileTest (b : Box) (T : Temperature) (D : Set (Torus b.side))
    (Q : ℕ) (field : ℝ) (q : Fin Q → ℕ) (κ : Equiv.Perm (Fin b.particles)) (p : LoopPathSample b) : ℝ≥0∞ :=
  if ∀ j, (canonicalShortCycleMultiplicity Q (canonicalShortCycleSets κ Q) j).val = q j then
    ∏ s ∈ canonicalShortCycleSets κ Q,
      ENNReal.ofReal (Real.exp (field * canonicalCycleProbeCount b T D s (κ, p)) - 1)
  else 0

theorem measurable_canonicalShortProbeFreeProfileTest (b : Box) (T : Temperature)
    {D : Set (Torus b.side)} (hD : MeasurableSet D) (Q : ℕ) (field : ℝ) (q : Fin Q → ℕ)
    (κ : Equiv.Perm (Fin b.particles)) : Measurable (canonicalShortProbeFreeProfileTest b T D Q field q κ) := by
  unfold canonicalShortProbeFreeProfileTest
  split
  swap
  · exact measurable_const
  have hHalf (i : Bool) : Measurable (fun p : LoopPathSample b ↦ canonicalLoopHalfPath b T i (κ, p)) :=
    (measurable_canonicalLoopHalfPath b T i).comp (measurable_const.prodMk measurable_id)
  apply Finset.measurable_fun_prod
  intro S _
  apply Measurable.ennreal_ofReal
  apply Measurable.sub_const _ 1
  apply Measurable.exp
  apply Measurable.const_mul _ _
  apply Finset.measurable_fun_sum
  intro i _
  exact (((measurable_branchProbeOccupation b hD i).comp (hHalf false)).add
    ((measurable_branchProbeOccupation b hD i).comp (hHalf true))).div_const 2

set_option maxHeartbeats 1200000 in
/-- The integrated profile on the actual normalized closed canonical law
is bounded by the complementary bath partition times a fully free
profile coefficient in the selected sector. -/
theorem lintegral_canonicalShortCycleProfileWeight_le_freeProfile (b : Box) (v : Interaction)
    (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    {D : Set (Torus b.side)} (hD : MeasurableSet D) (Q : ℕ) (field : ℝ)
    (q : Fin Q → Fin (Fintype.card (Finset (Fin b.particles)) + 1))
    (hk : canonicalShortCycleProfileSize q ≤ b.particles) :
    let k := canonicalShortCycleProfileSize q
    let B := b.withParticles k
    (∫⁻ p, canonicalShortCycleProfileWeight b T D Q field q p ∂canonicalLoopMeasure b v T) ≤
      (ENNReal.ofReal (interactionPartitionFunction (b.withParticles (b.particles - k)) v T) /
        ENNReal.ofReal (interactionPartitionFunction b v T)) *
      ((∑ κ : Equiv.Perm (Fin k), ∫⁻ p, canonicalShortProbeFreeProfileTest B T D Q field
        (fun j ↦ (q j).val) κ p ∂freePermutationLoopMeasure B (T.val⁻¹ / 2) κ) / (k.factorial : ℝ≥0∞)) := by
  intro k B
  let N := b.particles
  let t := T.val⁻¹ / 2
  let Z := ENNReal.ofReal (interactionPartitionFunction b v T)
  let Zbath := ENNReal.ofReal (interactionPartitionFunction (b.withParticles (N - k)) v T)
  let test := canonicalShortProbeFreeProfileTest B T D Q field (fun j ↦ (q j).val)
  let V (σ : Equiv.Perm (Fin N)) := (canonicalShortCycleSets σ Q).powerset.filter
    (fun S ↦ canonicalShortCycleMultiplicity Q S = q)
  let Source := Σ σ : Equiv.Perm (Fin N), ↥(V σ)
  let Target := Σ a : loopSelectedLabels N k,
    {σ : Equiv.Perm (Fin N) // ∀ i, σ i ∈ a.val ↔ i ∈ a.val}
  let weight (σ : Equiv.Perm (Fin N)) (S : Finset (Finset (Fin N))) (p : LoopPathSample b) :=
    ∏ s ∈ S, ENNReal.ofReal (Real.exp (field * canonicalCycleProbeCount b T D s (σ, p)) - 1)
  have hHalf (σ : Equiv.Perm (Fin N)) (i : Bool) :
      Measurable (fun p : LoopPathSample b ↦ canonicalLoopHalfPath b T i (σ, p)) :=
    (measurable_canonicalLoopHalfPath b T i).comp (measurable_const.prodMk measurable_id)
  have hWeight (σ) (S) : Measurable (weight σ S) := by
    apply Finset.measurable_fun_prod
    intro s _
    apply Measurable.ennreal_ofReal
    apply Measurable.sub_const _ 1
    apply Measurable.exp
    apply Measurable.const_mul _ _
    apply Finset.measurable_fun_sum
    intro i _
    exact (((measurable_branchProbeOccupation b hD i).comp (hHalf σ false)).add
      ((measurable_branchProbeOccupation b hD i).comp (hHalf σ true))).div_const 2
  have hSub (d : Source) : d.2.val ⊆ canonicalShortCycleSets d.1 Q :=
    Finset.mem_powerset.mp (Finset.mem_filter.mp d.2.property).1
  have hProfile (d : Source) : canonicalShortCycleMultiplicity Q d.2.val = q :=
    (Finset.mem_filter.mp d.2.property).2
  let a (d : Source) : loopSelectedLabels N k := ⟨d.2.val.biUnion id, Finset.mem_powersetCard.mpr
    ⟨Finset.subset_univ _, (canonicalShortCycleUnion_card_eq_profileSize d.1 (hSub d)).trans
      (congrArg canonicalShortCycleProfileSize (hProfile d))⟩⟩
  let f (d : Source) : Target := ⟨a d, ⟨d.1, mem_canonicalShortCycleUnion_apply_iff d.1 Q (hSub d)⟩⟩
  have hf : Function.Injective f := by
    rintro ⟨σ, S⟩ ⟨τ, U⟩ h
    have hσ : σ = τ := congrArg (fun x : Target ↦ x.2.val) h
    subst τ
    have hU : S.val.biUnion id = U.val.biUnion id := congrArg (fun x : Target ↦ x.1.val) h
    have hEq : S = U := Subtype.ext (shortCycleFamily_eq_of_union_eq σ (hSub ⟨σ, S⟩) (hSub ⟨σ, U⟩) hU)
    subst U
    rfl
  let F (d : Target) := ∫⁻ p, test ((loopInvariantPermutationEquiv d.1).symm d.2).1
    (splitLoopPathSample b (loopSelectedLabelsSplit d.1) p).2 ∂fixedPermutationLoopMeasure b v t d.2.val
  have hTerm (d : Source) : (∫⁻ p, weight d.1 d.2.val p ∂fixedPermutationLoopMeasure b v t d.1) = F (f d) := by
    let e := loopSelectedLabelsSplit (a d)
    let pair := (loopInvariantPermutationEquiv (a d)).symm (f d).2
    let κ := pair.1
    have hσ : loopPermutationOfBlocks e pair.2 κ = d.1 :=
      congrArg Subtype.val ((loopInvariantPermutationEquiv (a d)).apply_symm_apply (f d).2)
    have hc (i) : d.1 (e (.inr i)) = e (.inr (κ i)) := by
      rw [← hσ, loopPermutationOfBlocks_apply_inr]
    have hU : d.2.val.biUnion id = Finset.univ.map (probeSelectedEmbedding e) := by
      change (a d).val = _
      rw [Finset.map_eq_image]
      exact (image_loopSelectedLabelsSplit_inr (a d)).symm
    have hC := canonicalShortCycleSets_image_eq_of_union d.1 κ _ hc Q (hSub d) hU
    have hPr (j : Fin Q) : (canonicalShortCycleMultiplicity Q (canonicalShortCycleSets κ Q) j).val = (q j).val := by
      rw [← canonicalShortCycleMultiplicity_image_map (probeSelectedEmbedding e), hC, hProfile d]
    change (∫⁻ p, weight d.1 d.2.val p ∂fixedPermutationLoopMeasure b v t d.1) =
      ∫⁻ p, test κ (splitLoopPathSample b e p).2 ∂fixedPermutationLoopMeasure b v t d.1
    apply lintegral_congr
    intro p
    unfold weight test canonicalShortProbeFreeProfileTest
    rw [ite_eq_left hPr]
    rw [← hC, Finset.prod_image (fun _ _ _ _ h ↦ Finset.map_injective _ h)]
    apply Finset.prod_congr rfl
    intro s _
    rw [canonicalCycleProbeCount_map_selected_eq b T D e d.1 κ hc]
  have hSum : (∑ σ, ∫⁻ p, canonicalShortCycleProfileWeight b T D Q field q (σ, p)
      ∂fixedPermutationLoopMeasure b v t σ) ≤ ∑ d : Target, F d := by
    calc
      _ = ∑ σ : Equiv.Perm (Fin N), ∑ S ∈ V σ, ∫⁻ p, weight σ S p ∂fixedPermutationLoopMeasure b v t σ := by
        apply Finset.sum_congr rfl
        intro σ _
        change (∫⁻ p, ∑ S ∈ V σ, weight σ S p ∂fixedPermutationLoopMeasure b v t σ) = _
        exact lintegral_finsetSum _ (fun S _ ↦ hWeight σ S)
      _ = ∑ d : Source, F (f d) := by
        rw [Fintype.sum_sigma]
        apply Finset.sum_congr rfl
        intro σ _
        rw [← Finset.sum_coe_sort]
        exact Finset.sum_congr rfl (fun S _ ↦ hTerm ⟨σ, S⟩)
      _ ≤ _ := by
        let e : Source ↪ Target := ⟨f, hf⟩
        have hMap : (∑ d ∈ Finset.univ.map e, F d) = ∑ d : Source, F (f d) := Finset.sum_map _ _ _
        rw [← hMap]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ zero_le)
  have hInt := factorial_partition_mul_lintegral_canonicalLoopMeasure b v T hZ
    (measurable_canonicalShortCycleProfileWeight b T hD Q field q)
  have hBath := sum_invariantSelectedLoopTests_le_bathPartition b v T hk test
    (measurable_canonicalShortProbeFreeProfileTest B T hD Q field (fun j ↦ (q j).val))
  change (k.factorial : ℝ≥0∞) * (∑ a : loopSelectedLabels N k,
    ∑ σ : {σ : Equiv.Perm (Fin N) // ∀ i, σ i ∈ a.val ↔ i ∈ a.val}, F ⟨a, σ⟩) ≤ _ at hBath
  rw [← Fintype.sum_sigma] at hBath
  let I := ∫⁻ p, canonicalShortCycleProfileWeight b T D Q field q p ∂canonicalLoopMeasure b v T
  let J := ∑ κ : Equiv.Perm (Fin k), ∫⁻ p, test κ p ∂freePermutationLoopMeasure B t κ
  have hMul : (k.factorial : ℝ≥0∞) * ((N.factorial : ℝ≥0∞) * (Z * I)) ≤
      (N.factorial : ℝ≥0∞) * Zbath * J := by
    apply le_trans (mul_le_mul' le_rfl ?_) hBath
    rw [hInt]
    exact hSum
  have hn₀ : (N.factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero N)
  have hZ₀ : Z ≠ 0 := (ENNReal.ofReal_pos.mpr hZ).ne'
  have hk₀ : (k.factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero k)
  have hCancel : (k.factorial : ℝ≥0∞) * Z * I ≤ Zbath * J := by
    let K := (N.factorial : ℝ≥0∞)
    have hMul' : K * ((k.factorial : ℝ≥0∞) * Z * I) ≤ K * (Zbath * J) := by
      dsimp only [K]
      convert hMul using 1 <;> ac_rfl
    have hScaled := mul_le_mul' (a := K⁻¹) le_rfl hMul'
    have hK : K⁻¹ * K = 1 := ENNReal.inv_mul_cancel hn₀ (ENNReal.natCast_ne_top _)
    simpa only [← mul_assoc, hK, one_mul] using hScaled
  change I ≤ (Zbath / Z) * (J / (k.factorial : ℝ≥0∞))
  have hDiv : (Zbath / Z) * (J / (k.factorial : ℝ≥0∞)) = (Zbath * J) / (Z * (k.factorial : ℝ≥0∞)) := by
    simp only [div_eq_mul_inv, ENNReal.mul_inv (.inl hZ₀) (.inl ENNReal.ofReal_ne_top)]
    ac_rfl
  rw [hDiv]
  exact (ENNReal.le_div_iff_mul_le (.inl (mul_ne_zero hZ₀ hk₀))
    (.inl (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _)))).mpr
    (by convert hCancel using 1; ac_rfl)

end
end BoseEinstein
