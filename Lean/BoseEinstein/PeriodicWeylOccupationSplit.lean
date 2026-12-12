import BoseEinstein.PeriodicWeylExponentialCoordinates
import BoseEinstein.FockSelectedHusimiPOVM

/-!
# The exact selected and exterior split of periodic occupation coordinates
-/

namespace BoseEinstein

open scoped BigOperators ENNReal InnerProductSpace

noncomputable section

/-- Possible occupations of the unselected physical Fourier modes. -/
abbrev ExteriorModeOccupation (S : Finset Mode) := {k : Mode // k ∉ S} →₀ ℕ

/-- Split an unrestricted physical occupation into its selected and
exterior occupation counts. -/
def selectedGrandOccupationEquiv (S : Finset Mode) :
    GrandOccupation ≃ (S → ℕ) × ExteriorModeOccupation S :=
  grandOccupationCountsEquiv.trans <|
    (Finsupp.domCongr (Equiv.sumCompl (fun k : Mode ↦ k ∈ S)).symm).toEquiv.trans <|
      Finsupp.sumFinsuppEquivProdFinsupp.trans
        (Finsupp.equivFunOnFinite.prodCongr (Equiv.refl (ExteriorModeOccupation S)))

@[simp] theorem selectedGrandOccupationEquiv_fst (S : Finset Mode) (a : GrandOccupation) (j : S) :
    (selectedGrandOccupationEquiv S a).1 j = a.2.counts j := by
  change (Finsupp.equivMapDomain (Equiv.sumCompl (fun k : Mode ↦ k ∈ S)).symm a.2.counts) (Sum.inl j) = _
  rw [Finsupp.equivMapDomain_apply]
  rfl

@[simp] theorem selectedGrandOccupationEquiv_snd (S : Finset Mode) (a : GrandOccupation)
    (j : {k : Mode // k ∉ S}) :
    (selectedGrandOccupationEquiv S a).2 j = a.2.counts j := by
  change (Finsupp.equivMapDomain (Equiv.sumCompl (fun k : Mode ↦ k ∈ S)).symm a.2.counts) (Sum.inr j) = _
  rw [Finsupp.equivMapDomain_apply]
  rfl

@[simp] theorem selectedGrandOccupationEquiv_symm_mem (S : Finset Mode)
    (a : (S → ℕ) × ExteriorModeOccupation S) (j : S) :
    ((selectedGrandOccupationEquiv S).symm a).2.counts j = a.1 j := by
  rw [← selectedGrandOccupationEquiv_fst S, Equiv.apply_symm_apply]

@[simp] theorem selectedGrandOccupationEquiv_symm_notMem (S : Finset Mode)
    (a : (S → ℕ) × ExteriorModeOccupation S) (j : {k : Mode // k ∉ S}) :
    ((selectedGrandOccupationEquiv S).symm a).2.counts j = a.2 j := by
  rw [← selectedGrandOccupationEquiv_snd S, Equiv.apply_symm_apply]

private def occupationAmplitudesReindexed {I J : Type*} (e : I ≃ J)
    (u : OccupationAmplitudes I) : OccupationAmplitudes J :=
  ⟨fun j ↦ u (e.symm j), memℓp_gen (by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Function.comp_def] using
      e.symm.summable_iff.mpr (hilbertSum_hasSum_norm_sq u).summable)⟩

/-- An exact reindexing of the physical square-summable amplitudes. -/
def occupationAmplitudesReindex {I J : Type*} (e : I ≃ J) :
    OccupationAmplitudes I ≃ₗᵢ[ℂ] OccupationAmplitudes J where
  toFun := occupationAmplitudesReindexed e
  invFun := occupationAmplitudesReindexed e.symm
  left_inv u := by
    apply lp.ext
    funext i
    change u (e.symm (e i)) = u i
    rw [e.symm_apply_apply]
  right_inv u := by
    apply lp.ext
    funext j
    change u (e (e.symm j)) = u j
    rw [e.apply_symm_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' u := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    exact (hilbertSum_hasSum_norm_sq (occupationAmplitudesReindexed e u)).unique
      (e.symm.hasSum_iff.mpr (hilbertSum_hasSum_norm_sq u))

@[simp] theorem occupationAmplitudesReindex_apply {I J : Type*} (e : I ≃ J)
    (u : OccupationAmplitudes I) (j : J) :
    occupationAmplitudesReindex e u j = u (e.symm j) := rfl

@[simp] theorem occupationAmplitudesReindex_symm_apply {I J : Type*} (e : I ≃ J)
    (u : OccupationAmplitudes J) (i : I) :
    (occupationAmplitudesReindex e).symm u i = u (e i) := rfl

/-- The exact periodic occupation-wave coordinates for a selected-band
tensor factor and its exterior complement. -/
def periodicSelectedModeEquiv (L : SideLength) (S : Finset Mode) :
    PeriodicBosonicFock L ≃ₗᵢ[ℂ] OccupationAmplitudes ((S → ℕ) × ExteriorModeOccupation S) :=
  (periodicOccupationBasis L).repr.trans (occupationAmplitudesReindex (selectedGrandOccupationEquiv S))

theorem periodicSelectedModeEquiv_apply (L : SideLength) (S : Finset Mode)
    (u : PeriodicBosonicFock L) (a : (S → ℕ) × ExteriorModeOccupation S) :
    periodicSelectedModeEquiv L S u a =
      ⟪periodicOccupationBasis L ((selectedGrandOccupationEquiv S).symm a), u⟫_ℂ := by
  change (periodicOccupationBasis L).repr u ((selectedGrandOccupationEquiv S).symm a) = _
  exact HilbertBasis.repr_apply_apply _ _ _

private theorem occupation_prod_subtypeDomain {P : Mode → Prop} [DecidablePred P]
    (a : Mode →₀ ℕ) (z : Mode → ℂ) :
    (a.subtypeDomain P).prod (fun k n ↦ oneModeExponentialCoefficient (z k) n) =
      (a.filter P).prod (fun k n ↦ oneModeExponentialCoefficient (z k) n) := by
  have hS (k : Mode) (hk : k ∈ (a.filter P).support) : P k := by
    rw [Finsupp.support_filter] at hk
    exact (Finset.mem_filter.mp hk).2
  have hEq : (a.filter P).subtypeDomain P = a.subtypeDomain P := by
    ext k
    simp [k.property]
  rw [← hEq]
  exact Finsupp.prod_subtypeDomain_index
    (h := fun k n ↦ oneModeExponentialCoefficient (z k) n) hS

/-- The actual position exponential factors over the selected counts and
the exterior counts, upon exactly reindexing the physical basis. -/
theorem cartesianModalExponential_split (L : SideLength) (S : Finset Mode)
    (u : CartesianCutOrbital (cartesianTerminalCube L.val))
    (n : S → ℕ) (e : ExteriorModeOccupation S) :
    cartesianModalExponential L u ((selectedGrandOccupationEquiv S).symm (n, e)) =
      (∏ k : S, oneModeExponentialCoefficient (cartesianOrbitalMode L u k) (n k)) *
        e.prod (fun k m ↦ oneModeExponentialCoefficient (cartesianOrbitalMode L u k) m) := by
  let a := ((selectedGrandOccupationEquiv S).symm (n, e)).2.counts
  let z := cartesianOrbitalMode L u
  let g (k : Mode) (j : ℕ) := oneModeExponentialCoefficient (z k) j
  have h₁ : a.subtypeDomain (· ∈ S) = Finsupp.equivFunOnFinite.symm n := by
    ext k
    exact selectedGrandOccupationEquiv_symm_mem S (n, e) k
  have h₂ : a.subtypeDomain (· ∉ S) = e := by
    ext k
    exact selectedGrandOccupationEquiv_symm_notMem S (n, e) k
  rw [cartesianModalExponential_apply]
  change a.prod g = _
  rw [← Finsupp.prod_filter_mul_prod_filter_not (· ∈ S) a g,
    ← occupation_prod_subtypeDomain (P := (· ∈ S)) a z,
    ← occupation_prod_subtypeDomain (P := (· ∉ S)) a z, h₁, h₂]
  congr 1
  rw [Finsupp.prod_fintype _ _ (fun k ↦ by simp [oneModeExponentialCoefficient])]
  rfl

end
end BoseEinstein
