import BoseEinstein.ExchangeFillingNativeBosonicProduct

/-! The normalized product of input sector vectors in the actual native Fock sum. -/

namespace BoseEinstein

open Filter MeasureTheory
open scoped ENNReal InnerProductSpace
noncomputable section

open private measurePreserving_waveRelabel from BoseEinstein.ExchangeFillingCoordinateRotationWave

section Reindex

variable (L M : SideLength) {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

local notation "Point" => Torus L ⊕ Torus M
local notation "pointVolume" => localExchangeSumVolume L M

local instance : IsFiniteMeasure pointVolume := by unfold localExchangeSumVolume; infer_instance

omit [DecidableEq I] [DecidableEq J] in
private theorem measurePreserving_exchangeFillingLabelReindex (e : I ≃ J) :
    MeasurePreserving (fun x : J → Point ↦ x ∘ e)
      (Measure.pi fun _ : J ↦ pointVolume) (Measure.pi fun _ : I ↦ pointVolume) :=
  (measurePreserving_piCongrLeft (fun _ : J ↦ pointVolume) e).symm _

omit [DecidableEq I] [DecidableEq J] in
private def exchangeFillingLabelReindex (e : I ≃ J) :
    Lp ℂ 2 (Measure.pi fun _ : I ↦ pointVolume) →ₗᵢ[ℂ] Lp ℂ 2 (Measure.pi fun _ : J ↦ pointVolume) :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_exchangeFillingLabelReindex L M e)

/-- Change the finite label indexing of an actual native bosonic vector. -/
def exchangeFillingNativeBosonicReindex (e : I ≃ J)
    (u : exchangeFillingNativeBosonicInput (ι := I) L M) : exchangeFillingNativeBosonicInput (ι := J) L M := by
  let T := exchangeFillingLabelReindex L M e
  let hE := measurePreserving_exchangeFillingLabelReindex L M e
  refine ⟨T u.val, (mem_exchangeFillingNativeBosonicInput L M _).2 ?_⟩
  intro σ
  let τ : Equiv.Perm I := e.trans (σ.trans e.symm)
  have hσ := (measurePreserving_waveRelabel (μ := pointVolume) σ).quasiMeasurePreserving
  have hSym := (mem_exchangeFillingNativeBosonicInput L M _).1 u.property τ
  have hAE := Lp.coeFn_compMeasurePreserving u.val hE
  filter_upwards [hAE, hσ.ae hAE, hE.quasiMeasurePreserving.ae hSym] with x hx hxσ hxτ
  change T u.val x = u.val (x ∘ e) at hx
  change T u.val (x ∘ σ) = u.val ((x ∘ σ) ∘ e) at hxσ
  change u.val ((x ∘ e) ∘ τ) = u.val (x ∘ e) at hxτ
  rw [hx, hxσ]
  convert hxτ using 2
  funext i
  simp [τ, Function.comp_apply]

omit [DecidableEq I] [DecidableEq J] in
private theorem inner_exchangeFillingNativeBosonicReindex (e : I ≃ J)
    (u v : exchangeFillingNativeBosonicInput (ι := I) L M) :
    ⟪(exchangeFillingNativeBosonicReindex L M e u).val,
      (exchangeFillingNativeBosonicReindex L M e v).val⟫_ℂ = ⟪u.val, v.val⟫_ℂ :=
  (exchangeFillingLabelReindex L M e).inner_map_map u.val v.val

end Reindex

variable (b c : Box)

/-- The normalized physical–auxiliary tensor in its actual total-number
sector of the native two-torus Fock space. -/
def exchangeFillingNativeFockTensor (f : BosonicL2 b) (g : BosonicL2 c) :
    ExchangeFillingNativeInputFock b.side c.side :=
  lp.single 2 (b.particles + c.particles) (exchangeFillingNativeBosonicReindex b.side c.side
    finSumFinEquiv (exchangeFillingNativeBosonicTensor b c f g))

/-- Within a total-number sector the native product Fock inputs have the
usual tensor inner product, including the bosonic normalization. -/
theorem inner_exchangeFillingNativeFockTensor (f f' : BosonicL2 b) (g g' : BosonicL2 c) :
    ⟪exchangeFillingNativeFockTensor b c f g, exchangeFillingNativeFockTensor b c f' g'⟫_ℂ =
      ⟪f, f'⟫_ℂ * ⟪g, g'⟫_ℂ := by
  unfold exchangeFillingNativeFockTensor
  rw [lp.inner_single_left, lp.single_apply_self, Submodule.coe_inner]
  rw [inner_exchangeFillingNativeBosonicReindex, inner_exchangeFillingNativeBosonicTensor]

/-- Tensoring orthonormal physical and auxiliary spectral eigenvectors
gives an orthonormal family of actual native input Fock vectors. -/
theorem orthonormal_exchangeFillingNativeFockTensor {I J : Type*}
    {f : I → BosonicL2 b} {g : J → BosonicL2 c} (hf : Orthonormal ℂ f) (hg : Orthonormal ℂ g) :
    Orthonormal ℂ (fun ij : I × J ↦ exchangeFillingNativeFockTensor b c (f ij.1) (g ij.2)) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨i, j⟩ ⟨i', j'⟩
  simp only [inner_exchangeFillingNativeFockTensor, orthonormal_iff_ite.mp hf, orthonormal_iff_ite.mp hg]
  by_cases hi : i = i' <;> by_cases hj : j = j' <;> simp [hi, hj]

/-- Different auxiliary numbers are orthogonal for a fixed physical
number because their products occupy distinct total-number sectors. -/
theorem inner_exchangeFillingNativeFockTensor_auxNumber_ne (M : SideLength)
    {m n : ℕ} (hmn : m ≠ n) (f f' : BosonicL2 b)
    (g : BosonicL2 ⟨m, M⟩) (g' : BosonicL2 ⟨n, M⟩) :
    ⟪exchangeFillingNativeFockTensor b ⟨m, M⟩ f g,
      exchangeFillingNativeFockTensor b ⟨n, M⟩ f' g'⟫_ℂ = 0 := by
  unfold exchangeFillingNativeFockTensor
  rw [lp.inner_single_left, lp.single_apply_ne, inner_zero_right]
  exact fun h ↦ hmn (Nat.add_left_cancel h)

/-- A fixed-sector physical family can be tensored with all auxiliary
number sectors at once. This is the orthonormal support of the actual
product state before the native Fock exchange. -/
theorem orthonormal_exchangeFillingNativeFockTensor_fockAux {I : Type*} {J : ℕ → Type*}
    (M : SideLength) {f : I → BosonicL2 b} {g : ∀ m, J m → BosonicL2 ⟨m, M⟩}
    (hf : Orthonormal ℂ f) (hg : ∀ m, Orthonormal ℂ (g m)) :
    Orthonormal (E := ExchangeFillingNativeInputFock b.side M) ℂ (fun q : I × (Σ m, J m) ↦
      (exchangeFillingNativeFockTensor b ⟨q.2.1, M⟩ (f q.1) (g q.2.1 q.2.2) :
        ExchangeFillingNativeInputFock b.side M)) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨i, m, j⟩ ⟨i', m', j'⟩
  by_cases hm : m = m'
  · subst m'
    rw [inner_exchangeFillingNativeFockTensor, orthonormal_iff_ite.mp hf, orthonormal_iff_ite.mp (hg m)]
    by_cases hi : i = i' <;> by_cases hj : j = j' <;> simp [hi, hj]
  · rw [inner_exchangeFillingNativeFockTensor_auxNumber_ne b M hm]
    have h : (i, (⟨m, j⟩ : Σ m, J m)) ≠ (i', ⟨m', j'⟩) :=
      fun h ↦ hm (congrArg (fun q : I × (Σ m, J m) ↦ q.2.1) h)
    rw [ite_eq_right h]

end
end BoseEinstein
