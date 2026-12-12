import BoseEinstein.ExchangeFillingNativeOccupationPairSupport

/-! The native auxiliary occupation sectors retain the original hard-core plateau. -/
namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Classical ENNReal

open private exchangeNativePlateauPairOutputTest_eq_one_iff
  from BoseEinstein.ExchangeFillingNativePlateauHardCore

noncomputable section

variable {ι : Type*} [Fintype ι]
variable {L M : SideLength} (p : Torus M)

local notation "Z" => Fin 3 → ℝ
local notation "Species" => exchangeFillingOutputTorus L M
local notation "SpeciesVolume" => exchangeFillingOutputSpeciesVolume L M
local notation "InputVolume" => Measure.pi fun _ : ι ↦ localExchangeSumVolume L M
local notation "OutputVolume" => Measure.pi fun _ : ι ↦
  exchangeFillingWithSpectatorMeasure (localExchangeSumVolume L M) (volume : Measure (Torus M))

private theorem exchangeFillingOccupationAuxiliaryPlateauPairIndicator_eq_one_of_pair
    (P : Set Z) (B : Z → Z → Prop)
    (k : ExchangeOccupations (Option Bool) (Fintype.card ι))
    (x : ExchangeSectorPositions Species k.val)
    {i j : Fin (k.val (some true))} (hij : i ≠ j)
    (hi : localExchangeLift M p (x (some true) i) ∈ P)
    (hj : localExchangeLift M p (x (some true) j) ∈ P)
    (hB : B (localExchangeLift M p (x (some true) i)) (localExchangeLift M p (x (some true) j))) :
    exchangeFillingOccupationAuxiliaryPlateauTest (L := L) p (exchangePlateauSingleton P)
      (exchangePlateauPairIndicator B) k x = 1 := by
  let : DecidableEq Z := Classical.decEq Z
  let y : Fin (k.val (some true)) → Torus M := x (some true)
  let f := localExchangeLift M p
  let F (a : Fin (k.val (some true))) := if f (y a) ∈ P then some (f (y a)) else none
  have hPair := (exchangePlateauPairPresent_iff B F).mpr
    ⟨i, j, f (y i), f (y j), hij, ite_eq_left hi, ite_eq_left hj, hB⟩
  change (if exchangePlateauPairPresent B (fun z ↦
    ∑ s, if f (y s) ∈ exchangePlateauSingleton P z then 1 else 0) then (1 : ℝ) else 0) = 1
  rw [ite_eq_left]
  convert hPair using 1
  funext z
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : f (y s) ∈ P <;> simp [F, exchangePlateauSingleton, hs]

variable [DecidableEq ι]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2300000 in
/-- Each auxiliary occupation component of the actual native exchange is
hard-core up to the comparison radius on the exchanged plateau. -/
theorem exchangeFillingNativeOccupation_ae_plateauHardCore
    (o : Torus L)
    {H a r δ : ℝ} (hL : H ≤ L.val) (hM : H ≤ M.val) (hr : 0 < r) (hrδ : r < δ) (hra : r < a)
    (θ : ι → (ι → Torus L ⊕ Torus M) → ℝ) (hθ : ∀ i, Measurable (θ i))
    (hPhysical : ∀ x i y, x i = Sum.inl y → θ i x = 0)
    (hEqv : ∀ (σ : Equiv.Perm ι) x i, θ i (x ∘ σ) = θ (σ i) x)
    (φ : Z → ℝ) (hφ : Measurable φ) (hSupport : Function.support φ ⊆ localHalfOpenCube 0 H)
    (P : Set Z) (hP : MeasurableSet P) (hPlateau : ∀ z ∈ P, φ z = Real.pi / 2)
    (hInset : P ⊆ localExchangeInset H δ)
    (order : List ι) (hOrder : order.Nodup) (hAll : ∀ i, i ∈ order)
    (hPerm : ∀ σ : Equiv.Perm ι, (order.map σ).Perm order)
    (u : Lp ℂ 2 InputVolume)
    (hSym : ∀ σ : Equiv.Perm ι, ∀ᵐ x ∂InputVolume, u (x ∘ σ) = u x)
    (hInput : ∀ᵐ x ∂InputVolume, u x = 0 ∨
      ∀ i j : ι, ∀ y z : Torus L, i ≠ j → x i = .inl y → x j = .inl z → a ≤ torusDistance L y z) :
    let W := exchangeFillingNativeOccupation L M o p hL hM θ hθ hPhysical hEqv φ hφ hSupport order hPerm u hSym
    ∀ k : ExchangeOccupations (Option Bool) (Fintype.card ι),
      ∀ᵐ x ∂exchangeSectorMeasure SpeciesVolume k.val, (W k).val x = 0 ∨
        ∀ i j : Fin (k.val (some true)), i ≠ j →
          localExchangeLift M p (x (some true) i) ∈ P → localExchangeLift M p (x (some true) j) ∈ P →
          r < torusDistance M (x (some true) i) (x (some true) j) := by
  intro W
  let B (z w : Z) : Prop := torusDistance M (localExchangeProject M p z) (localExchangeProject M p w) ≤ r
  have hB : MeasurableSet {z : Z × Z | B z.1 z.2} :=
    (continuous_torusDistance M).measurable.comp
      (((continuous_localExchangeProject M p).measurable.comp measurable_fst).prodMk
        ((continuous_localExchangeProject M p).measurable.comp measurable_snd)) measurableSet_Iic
  let V := exchangeFillingNativeJointRotation o p hL hM θ hθ hPhysical φ hφ hSupport order u
  have hV := exchangeFillingNativeJointRotation_preserves_symmetry o p hL hM θ hθ hPhysical hEqv
    φ hφ hSupport order hPerm u hSym
  have hCore := exchangeFillingNativeJointRotation_ae_plateauHardCore o p hL hM hr hrδ hra θ hθ hPhysical
    φ hφ hSupport P hP hPlateau hInset order hOrder hAll u hInput
  have hOut : ∀ᵐ x ∂OutputVolume, V x = 0 ∨
      exchangeNativePlateauOutputTest p (exchangePlateauSingleton P) (exchangePlateauPairIndicator B) x = 0 := by
    filter_upwards [hCore] with x hx
    rcases hx with hx | hx
    · exact Or.inl hx
    right
    by_contra h
    have h1 : exchangeNativePlateauOutputTest p (exchangePlateauSingleton P) (exchangePlateauPairIndicator B) x = 1 := by
      unfold exchangeNativePlateauOutputTest exchangePlateauPairIndicator at h ⊢
      split <;> simp_all
    obtain ⟨i, j, y, z, hij, hi, hj, hy, hz, hab⟩ := (exchangeNativePlateauPairOutputTest_eq_one_iff p P B x).mp h1
    apply (hx i j y z hij hi hj hy hz).not_ge
    unfold B at hab
    simpa only [localExchangeProject_lift] using hab
  have hW := exchangeFillingNative_reblock_ae_auxiliaryPlateauPairSupport p P hP B hB V hV hOut
  intro k
  filter_upwards [hW k] with x hx
  rcases hx with hx | hx
  · exact Or.inl hx
  right
  intro i j hij hi hj
  by_contra! hClose
  have hClose' : B (localExchangeLift M p (x (some true) i)) (localExchangeLift M p (x (some true) j)) := by
    unfold B
    rwa [localExchangeProject_lift, localExchangeProject_lift]
  exact zero_ne_one (hx.symm.trans
    (exchangeFillingOccupationAuxiliaryPlateauPairIndicator_eq_one_of_pair p P B k x hij hi hj hClose'))

end
end BoseEinstein
