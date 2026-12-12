import BoseEinstein.LocalExchangeOutputMarginal
import BoseEinstein.LocalScatteringObservable

/-!
# The shell operator with an exterior spectator

When the shell row ignores the spectator coordinate, contraction with a
spectator wave commutes with the shell operation. Parseval then identifies
the squared norm in the joint space with the local partial-trace expectation.
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace

noncomputable section

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  {μ : Measure X} {ν : Measure Y} {τ : Measure Z}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure τ]

private def exchangeColumnCLM (e : Lp ℂ 2 τ) : Lp ℂ 2 (ν.prod τ) →L[ℂ] Lp ℂ 2 ν :=
  (partialInnerProductL e).comp
    (Lp.compMeasurePreservingₗᵢ ℂ Prod.swap Measure.measurePreserving_swap).toContinuousLinearMap

/-- A measure-preserving change of local coordinates commutes with taking an exterior column. -/
theorem localExchangeOutputColumn_compMeasurePreserving {a : X → Y}
    (ha : MeasurePreserving a μ ν) (g : Lp ℂ 2 (ν.prod τ)) (v : Lp ℂ 2 τ) :
    localExchangeOutputColumn
        (Lp.compMeasurePreservingₗᵢ ℂ (Prod.map a id) (ha.prod (MeasurePreserving.id τ)) g) v =
      Lp.compMeasurePreservingₗᵢ ℂ a ha (localExchangeOutputColumn g v) := by
  let q := Lp.compMeasurePreservingₗᵢ ℂ (Prod.map a id) (ha.prod (MeasurePreserving.id τ)) g
  let u := localExchangeOutputColumn g v
  have hQ := Measure.ae_ae_of_ae_prod
    (Lp.coeFn_compMeasurePreserving g (ha.prod (MeasurePreserving.id τ)))
  have hU := Lp.coeFn_compMeasurePreserving u ha
  apply Lp.ext
  filter_upwards [localExchangeOutputColumn_ae q v, hQ, hU,
    ha.quasiMeasurePreserving.ae (localExchangeOutputColumn_ae g v)] with x hx hSlice hu hv
  change localExchangeOutputColumn q v x = Lp.compMeasurePreserving a ha u x
  change Lp.compMeasurePreserving a ha u x = u (a x) at hu
  rw [hx, hu, show u (a x) = _ from hv]
  apply integral_congr_ae
  exact hSlice.mono (fun z hz ↦ congrArg (conj (v z) * ·) hz)

private theorem exchangeColumn_cutProduct (u : Lp ℂ 2 ν) (v e : Lp ℂ 2 τ) :
    localExchangeOutputColumn (cutProductL2 u v) e = ⟪e, v⟫_ℂ • u := by
  apply Lp.ext
  filter_upwards [localExchangeOutputColumn_ae (cutProductL2 u v) e,
    Measure.ae_ae_of_ae_prod (cutProductL2_ae u v), Lp.coeFn_smul ⟪e, v⟫_ℂ u] with y hy hProd hScale
  rw [hy, hScale]
  change (∫ z, conj (e z) * cutProductL2 u v (y, z) ∂τ) = ⟪e, v⟫_ℂ * u y
  rw [L2.inner_def, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [hProd] with z hz
  change cutProductL2 u v (y, z) = u y * v z at hz
  rw [hz, RCLike.inner_apply]
  ac_rfl

variable (w : X × Y → ℂ) (hw : Measurable w) (C : ℝ≥0)
  (hC : ∀ y, (∫⁻ x, ‖w (x, y)‖ₑ ^ 2 ∂μ) ≤ (C : ℝ≥0∞) ^ 2)

private abbrev shellSpectatorRow : X × (Y × Z) → ℂ := fun p ↦ w (p.1, p.2.1)

private def shellSpectatorAssoc : Lp ℂ 2 ((μ.prod ν).prod τ) →ₗᵢ[ℂ] Lp ℂ 2 (μ.prod (ν.prod τ)) :=
  Lp.compMeasurePreservingₗᵢ ℂ
    (MeasurableEquiv.prodAssoc : (X × Y) × Z ≃ᵐ X × (Y × Z)).symm
    ((measurePreserving_prodAssoc μ ν τ).symm MeasurableEquiv.prodAssoc)

/-- Apply the shell row to the distinguished variable, leaving the spectator coordinate intact. -/
def shellSpectatorOperator : Lp ℂ 2 ((μ.prod ν).prod τ) →L[ℂ] Lp ℂ 2 (ν.prod τ) :=
  (shellFibreOperator (shellSpectatorRow (Z := Z) w)
    (hw.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
    C (fun p ↦ hC p.1)).comp shellSpectatorAssoc.toContinuousLinearMap

/-- The joint shell amplitude integrates the root at a fixed Cartesian bath and spectator. -/
theorem shellSpectatorOperator_ae (g : Lp ℂ 2 ((μ.prod ν).prod τ)) :
    shellSpectatorOperator w hw C hC g =ᵐ[ν.prod τ]
      fun p ↦ ∫ x, conj (w (x, p.1)) * g ((x, p.1), p.2) ∂μ := by
  let e : (X × Y) × Z ≃ᵐ X × (Y × Z) := MeasurableEquiv.prodAssoc
  let hPres := (measurePreserving_prodAssoc μ ν τ).symm e
  let g' := shellSpectatorAssoc (μ := μ) (ν := ν) (τ := τ) g
  have hAssoc : g' =ᵐ[μ.prod (ν.prod τ)] fun p ↦ g (e.symm p) :=
    Lp.coeFn_compMeasurePreserving g hPres
  have hRow : Measurable (shellSpectatorRow (Z := Z) w) :=
    hw.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  filter_upwards [shellFibreOperator_ae (shellSpectatorRow (Z := Z) w) hRow C (fun p ↦ hC p.1) g',
    ae_shellFibre hAssoc] with p hp hRoot
  change shellFibreOperator (shellSpectatorRow (Z := Z) w) hRow C (fun p ↦ hC p.1) g' p = _
  rw [hp, shellFibreAmplitude]
  apply integral_congr_ae
  filter_upwards [hRoot] with x hx
  exact congrArg (conj (w (x, p.1)) * ·) hx

/-- After integration of the distinguished variable, a product wave remains a product wave. -/
theorem shellSpectatorOperator_cutProduct (u : Lp ℂ 2 (μ.prod ν)) (v : Lp ℂ 2 τ) :
    shellSpectatorOperator w hw C hC (cutProductL2 u v) =
      cutProductL2 (shellFibreOperator w hw C hC u) v := by
  let e : (X × Y) × Z ≃ᵐ X × (Y × Z) := MeasurableEquiv.prodAssoc
  let hPres := (measurePreserving_prodAssoc μ ν τ).symm e
  let f := cutProductL2 u v
  let f' := shellSpectatorAssoc (μ := μ) (ν := ν) (τ := τ) f
  let T := shellFibreOperator (ν := ν) w hw C hC
  have hAssoc : f' =ᵐ[μ.prod (ν.prod τ)] fun p ↦ f (e.symm p) :=
    Lp.coeFn_compMeasurePreserving f hPres
  have hProd := hPres.quasiMeasurePreserving.ae (cutProductL2_ae u v)
  have hF := ae_shellFibre (hAssoc.trans hProd)
  have hRow : Measurable (shellSpectatorRow (Z := Z) w) :=
    hw.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hJoint := shellFibreOperator_ae (shellSpectatorRow (Z := Z) w) hRow C (fun p ↦ hC p.1) f'
  have hLocal := (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := τ)).ae
    (shellFibreOperator_ae w hw C hC u)
  apply Lp.ext
  filter_upwards [hJoint, cutProductL2_ae (T u) v, hLocal, hF] with p hJ hP hL hIn
  change shellFibreOperator (shellSpectatorRow (Z := Z) w) hRow C (fun p ↦ hC p.1) f' p =
    cutProductL2 (T u) v p
  rw [hJ, hP, hL, shellFibreAmplitude, shellFibreAmplitude, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [hIn] with x hx
  change f' (x, p) = u (x, p.1) * v p.2 at hx
  simp only [shellSpectatorRow, hx, mul_assoc]

/-- A spectator column may be taken before or after applying the shell row. -/
theorem shellSpectatorOperator_outputColumn {I J : Type*} [Countable I]
    (A : HilbertBasis I ℂ (Lp ℂ 2 (μ.prod ν))) (B : HilbertBasis J ℂ (Lp ℂ 2 τ))
    (g : Lp ℂ 2 ((μ.prod ν).prod τ)) (v : Lp ℂ 2 τ) :
    localExchangeOutputColumn (shellSpectatorOperator w hw C hC g) v =
      shellFibreOperator w hw C hC (localExchangeOutputColumn g v) := by
  let T := shellFibreOperator (ν := ν) w hw C hC
  let L := (exchangeColumnCLM (ν := ν) v).comp (shellSpectatorOperator w hw C hC)
  let R := T.comp (exchangeColumnCLM (ν := μ.prod ν) v)
  let E := localExchangeProductBasis A B
  have hBasis : EqOn L R (range E) := by
    rintro _ ⟨⟨i, j⟩, rfl⟩
    change localExchangeOutputColumn (shellSpectatorOperator w hw C hC (E (i, j))) v =
      T (localExchangeOutputColumn (E (i, j)) v)
    rw [show E (i, j) = cutProductL2 (A i) (B j) from localExchangeProductBasis_apply A B (i, j),
      shellSpectatorOperator_cutProduct, exchangeColumn_cutProduct, exchangeColumn_cutProduct, map_smul]
  have hSpan : (Submodule.span ℂ (range E) : Set _) ⊆ {f | L f = R f} :=
    fun _ hf ↦ LinearMap.eqOn_span (f := L.toLinearMap) (g := R.toLinearMap) hBasis hf
  have hDense : g ∈ (Submodule.span ℂ (range E)).topologicalClosure := by
    rw [E.dense_span]
    exact Submodule.mem_top
  exact closure_minimal hSpan (isClosed_eq L.continuous R.continuous) hDense

/-- The local partial trace of the shell quadratic form is exactly the
squared norm of the joint shell amplitude. -/
theorem localExchangeOutputMarginal_shellFibre {I J K : Type*} [Countable I] [Countable K]
    (A : HilbertBasis I ℂ (Lp ℂ 2 (μ.prod ν))) (B : HilbertBasis J ℂ (Lp ℂ 2 τ))
    (D : HilbertBasis K ℂ (Lp ℂ 2 ν)) (g : Lp ℂ 2 ((μ.prod ν).prod τ)) :
    localExchangeOutputMarginal B g
        ((shellFibreOperator w hw C hC).adjoint.comp (shellFibreOperator w hw C hC)) =
      ((‖shellSpectatorOperator w hw C hC g‖ ^ 2 : ℝ) : ℂ) := by
  rw [localExchangeOutputMarginal_apply A]
  have h := (hasSum_localExchangeOutputColumn_norm_sq D B (shellSpectatorOperator w hw C hC g)).mapL
    Complex.ofRealCLM
  refine (tsum_congr (fun j ↦ ?_)).trans h.tsum_eq
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    ← shellSpectatorOperator_outputColumn w hw C hC A B,
    inner_self_eq_norm_sq_to_K]
  exact (Complex.ofReal_pow _ _).symm

end
end BoseEinstein
