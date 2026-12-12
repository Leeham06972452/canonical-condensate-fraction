import BoseEinstein.ExchangeFillingNativeManyChartTensor
import BoseEinstein.LocalExchangeOutputMarginalBasis

/-! Complete product bases in the actual simultaneous occupation position spaces. -/
namespace BoseEinstein

open Filter MeasureTheory Set
open scoped BigOperators Classical ENNReal InnerProductSpace
noncomputable section

universe u v w

variable {S : Type u} [Fintype S] {X : S → Type v} [∀ s, MeasurableSpace (X s)]
variable (η : ∀ s, Measure (X s)) [∀ s, IsFiniteMeasure (η s)]

private abbrev exchangeFillingSelectedUnique (s : S) : Unique {t : S // t = s} :=
  ⟨⟨⟨s, rfl⟩⟩, fun t ↦ Subtype.ext t.property⟩

omit [Fintype S] in
/-- A measured product configuration split into one fixed arm and all spectators. -/
def exchangeFillingProductSplit (s : S) : (∀ t, X t) ≃ᵐ (X s × ∀ t : {t : S // t ≠ s}, X t.val) := by
  letI : Unique {t : S // t = s} := exchangeFillingSelectedUnique s
  exact (MeasurableEquiv.piEquivPiSubtypeProd X (fun t ↦ t = s)).trans
    ((MeasurableEquiv.piUnique (fun t : {t : S // t = s} ↦ X t.val)).prodCongr (MeasurableEquiv.refl _))

theorem measurePreserving_exchangeFillingProductSplit (s : S) :
    MeasurePreserving (exchangeFillingProductSplit (X := X) s) (Measure.pi η)
      ((η s).prod (Measure.pi fun t : {t : S // t ≠ s} ↦ η t.val)) := by
  let sel := exchangeFillingSelectedUnique s
  have hSplit := measurePreserving_piEquivPiSubtypeProd η (fun t ↦ t = s)
  have hFintype : Subtype.fintype (fun t : S ↦ t = s) = @Unique.fintype {t : S // t = s} sel :=
    Subsingleton.elim _ _
  rw [hFintype] at hSplit
  let : Unique {t : S // t = s} := sel
  have hSel := measurePreserving_piUnique (fun t : {t : S // t = s} ↦ η t.val)
  exact (hSel.prod (MeasurePreserving.id _)).comp hSplit

/-- The (L^2) map for a measured product arm split. -/
def exchangeFillingProductSplitL2 (s : S) :
    Lp ℂ 2 (Measure.pi η) →ₗᵢ[ℂ] Lp ℂ 2 ((η s).prod (Measure.pi fun t : {t : S // t ≠ s} ↦ η t.val)) :=
  Lp.compMeasurePreservingₗᵢ ℂ _
    ((measurePreserving_exchangeFillingProductSplit η s).symm (exchangeFillingProductSplit s))

omit [Fintype S] in
private theorem exchangeFillingProductSplit_symm_fst (s : S)
    (x : X s × ∀ t : {t : S // t ≠ s}, X t.val) :
    (exchangeFillingProductSplit s).symm x s = x.1 :=
  congrArg Prod.fst ((exchangeFillingProductSplit s).apply_symm_apply x)

omit [Fintype S] in
private theorem exchangeFillingProductSplit_symm_snd (s : S)
    (x : X s × ∀ t : {t : S // t ≠ s}, X t.val) (t : {t : S // t ≠ s}) :
    (exchangeFillingProductSplit s).symm x t.val = x.2 t :=
  congrFun (congrArg Prod.snd ((exchangeFillingProductSplit s).apply_symm_apply x)) t

set_option maxHeartbeats 1000000 in
/-- A finite tensor becomes the binary tensor of the selected arm and its spectator tensor. -/
theorem exchangeFillingProductSplitL2_tensor (s : S) (f : ∀ t, Lp ℂ 2 (η t)) :
    exchangeFillingProductSplitL2 η s (exchangeFillingFiniteTensor η f) =
      cutProductL2 (f s) (exchangeFillingFiniteTensor (fun t : {t : S // t ≠ s} ↦ η t.val)
        (fun t ↦ f t.val)) := by
  let ν := Measure.pi fun t : {t : S // t ≠ s} ↦ η t.val
  let g := exchangeFillingFiniteTensor (fun t : {t : S // t ≠ s} ↦ η t.val) (fun t ↦ f t.val)
  let e := exchangeFillingProductSplit (X := X) s
  let he := (measurePreserving_exchangeFillingProductSplit η s).symm e
  have h₁ := Lp.coeFn_compMeasurePreserving (exchangeFillingFiniteTensor η f) he
  have h₂ := he.quasiMeasurePreserving.ae (exchangeFillingFiniteTensor_ae η f)
  have h₃ := (Measure.quasiMeasurePreserving_snd (μ := η s) (ν := ν)).ae
    (exchangeFillingFiniteTensor_ae (fun t : {t : S // t ≠ s} ↦ η t.val) (fun t ↦ f t.val))
  apply Lp.ext
  filter_upwards [h₁, h₂, h₃, cutProductL2_ae (f s) g] with x hA hB hC hD
  change (exchangeFillingProductSplitL2 η s (exchangeFillingFiniteTensor η f)) x = _ at hA
  change g x.2 = _ at hC
  rw [hA, Function.comp_apply, hB, hD, hC]
  let q (t : S) := f t (e.symm x t)
  change (∏ t, q t) = _
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ s)]
  have hq : q s = f s x.1 := congrArg (f s) (exchangeFillingProductSplit_symm_fst s x)
  rw [hq]
  congr 1
  rw [Finset.prod_subtype (p := fun t ↦ t ≠ s) (Finset.univ.erase s) (by simp) q]
  exact Finset.prod_congr rfl fun t _ ↦ congrArg (f t.val) (exchangeFillingProductSplit_symm_snd s x t)

variable {I : S → Type w}

private theorem orthonormal_exchangeFillingProductBasisCandidate
    (B : ∀ s, HilbertBasis (I s) ℂ (Lp ℂ 2 (η s))) :
    Orthonormal ℂ (fun i : ∀ s, I s ↦ exchangeFillingFiniteTensor η fun s ↦ B s (i s)) := by
  apply orthonormal_iff_ite.mpr
  intro i j
  rw [inner_exchangeFillingFiniteTensor]
  by_cases h : i = j
  · subst j
    simp [fun s ↦ (B s).orthonormal.norm_eq_one]
  · rw [ite_eq_right h]
    have hDiff : ∃ s, i s ≠ j s := by
      by_contra! hh
      exact h (funext hh)
    obtain ⟨s, hs⟩ := hDiff
    exact Finset.prod_eq_zero (Finset.mem_univ s)
      (by simpa only [ite_eq_right hs] using (orthonormal_iff_ite.mp (B s).orthonormal) (i s) (j s))

open private productOrthogonal_eq_zero from BoseEinstein.LocalExchangeOutputMarginalBasis

set_option maxHeartbeats 1500000 in
private theorem exchangeFillingProductBasis_eq_zero
    [∀ s, Countable (I s)] (B : ∀ s, HilbertBasis (I s) ℂ (Lp ℂ 2 (η s))) (f : Lp ℂ 2 (Measure.pi η))
    (hf : ∀ i : ∀ s, I s, ⟪exchangeFillingFiniteTensor η (fun s ↦ B s (i s)), f⟫_ℂ = 0) : f = 0 := by
  classical
  have hInd (k : ℕ) : ∀ (A : Type u) [Fintype A] (Y : A → Type v) [∀ a, MeasurableSpace (Y a)]
      (μ : ∀ a, Measure (Y a)) [∀ a, IsFiniteMeasure (μ a)] (J : A → Type w) [∀ a, Countable (J a)],
      Fintype.card A = k → ∀ (D : ∀ a, HilbertBasis (J a) ℂ (Lp ℂ 2 (μ a))) (g : Lp ℂ 2 (Measure.pi μ)),
      (∀ i : ∀ a, J a, ⟪exchangeFillingFiniteTensor μ (fun a ↦ D a (i a)), g⟫_ℂ = 0) → g = 0 := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro A _ Y _ μ _ J _ hCard D g hg
      by_cases h : Nonempty A
      · let a := Classical.choice h
        let R := {b : A // b ≠ a}
        have hLt : Fintype.card R < k := by
          rw [← hCard]
          apply Fintype.card_lt_of_injective_not_surjective (f := (Subtype.val : R → A)) Subtype.val_injective
          intro hSurj
          obtain ⟨b, hb⟩ := hSurj a
          exact b.property hb
        let μR (r : R) := μ r.val
        let D₀ := fun i : ∀ r : R, J r.val ↦ exchangeFillingFiniteTensor μR (fun r ↦ D r.val (i r))
        have hBot : (Submodule.span ℂ (Set.range D₀))ᗮ = ⊥ := by
          apply (Submodule.eq_bot_iff _).2
          intro z hz
          exact ih (Fintype.card R) hLt R (fun r ↦ Y r.val) μR (fun r ↦ J r.val) rfl
            (fun r ↦ D r.val) z (fun i ↦ ((Submodule.span ℂ (Set.range D₀)).mem_orthogonal z).1 hz _
              (Submodule.subset_span (Set.mem_range_self i)))
        let Dᵣ := HilbertBasis.mkOfOrthogonalEqBot
          (orthonormal_exchangeFillingProductBasisCandidate μR (fun r ↦ D r.val)) hBot
        have hDᵣ (i : ∀ r : R, J r.val) : Dᵣ i = D₀ i := by
          dsimp only [Dᵣ]
          rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
        let E := exchangeFillingProductSplitL2 μ a
        suffices hc : E g = 0 by exact E.injective (hc.trans E.map_zero.symm)
        apply productOrthogonal_eq_zero (D a) Dᵣ (E g)
        intro i j
        let x := (Equiv.piSplitAt a J).symm (i, j)
        have hx₁ : x a = i := by simp [x]
        have hx₂ (r : R) : x r.val = j r := by
          simp [x, Equiv.piSplitAt_symm_apply, r.property]
          rfl
        have hx : E (exchangeFillingFiniteTensor μ (fun t ↦ D t (x t))) = cutProductL2 (D a i) (Dᵣ j) := by
          rw [exchangeFillingProductSplitL2_tensor, hx₁, hDᵣ]
          congr 1
          apply congrArg (exchangeFillingFiniteTensor μR)
          funext r
          rw [hx₂]
        rw [← hx, E.inner_map_map]
        exact hg x
      · have : IsEmpty A := not_nonempty_iff.mp h
        let y : ∀ a, Y a := fun a ↦ isEmptyElim a
        let j : ∀ a, J a := fun a ↦ isEmptyElim a
        have hp := exchangeFillingFiniteTensor_ae μ (fun a ↦ D a (j a))
        have hgy (x : ∀ a, Y a) : g x = g y := congrArg g (Subsingleton.elim _ _)
        have h0 : g y = 0 := by
          have hz := hg j
          rw [L2.inner_def] at hz
          have hInt : (∫ x, ⟪exchangeFillingFiniteTensor μ (fun a ↦ D a (j a)) x, g x⟫_ℂ ∂Measure.pi μ) =
              ∫ _ : ∀ a, Y a, g y ∂Measure.pi μ := by
            apply integral_congr_ae
            filter_upwards [hp] with x hx
            simp [hx, hgy x, RCLike.inner_apply]
          rw [hInt] at hz
          simpa [integral_const, measureReal_def, Measure.pi_univ] using hz
        apply Lp.ext
        filter_upwards [Lp.coeFn_zero ℂ 2 (Measure.pi μ)] with x hx
        simpa only [hgy, h0, Pi.zero_apply] using hx.symm
  exact hInd (Fintype.card S) S X η I rfl B f hf

/-- The exact product basis, indexed by one configuration basis vector in each arm. -/
def exchangeFillingProductBasis [∀ s, Countable (I s)]
    (B : ∀ s, HilbertBasis (I s) ℂ (Lp ℂ 2 (η s))) :
    HilbertBasis (∀ s, I s) ℂ (Lp ℂ 2 (Measure.pi η)) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_exchangeFillingProductBasisCandidate η B) (by
    apply (Submodule.eq_bot_iff _).2
    intro f hf
    exact exchangeFillingProductBasis_eq_zero η B f (fun i ↦
      (Submodule.mem_orthogonal _ _).1 hf _ (Submodule.subset_span (Set.mem_range_self i))))

@[simp]
theorem exchangeFillingProductBasis_apply [∀ s, Countable (I s)]
    (B : ∀ s, HilbertBasis (I s) ℂ (Lp ℂ 2 (η s))) (i : ∀ s, I s) :
    exchangeFillingProductBasis η B i = exchangeFillingFiniteTensor η (fun s ↦ B s (i s)) := by
  rw [exchangeFillingProductBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]

end
end BoseEinstein
