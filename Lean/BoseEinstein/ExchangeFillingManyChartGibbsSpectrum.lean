import BoseEinstein.ExchangeFillingManyChartSpeciesOrthogonality

/-! Put every genuine finite independent Gibbs spectrum in its correct total-number sector. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open MeasureTheory
open scoped BigOperators Classical ENNReal InnerProductSpace
noncomputable section

variable {C : Type} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable (L M : SideLength) (v : Option C → Interaction)
variable (input : ∀ s, FockSpectralTrial (inputSpeciesSide L M s) (v s))

private abbrev GibbsProductIndex := ∀ s, (input s).FullSpectralIndex
local notation "Ω" => GibbsProductIndex L M v input
local notation "InPoint" => ExchangeFillingManyChartInputPoint C L M

/-- Read the prescribed occupation tuple from the actual independent Gibbs index. -/
def nativeGibbsSpeciesCounts (x : Ω) (s : Option C) : ℕ := (x s).1.val

/-- The exact original total particle number in the independent Gibbs product. -/
def nativeGibbsTotalCount (x : Ω) : ℕ := ∑ s, nativeGibbsSpeciesCounts L M v input x s

/-- The original Gibbs spectral label in a specified species number block. -/
abbrev NativeGibbsSpeciesIndex (s : Option C) (n : ℕ) :=
  Σ' h : 0 < (input s).numberWeight n, ((input s).sector n h).Index

/-- The actual sector jet from each factor of the product spectrum. -/
def nativeGibbsSectorJet (k : Option C → ℕ)
    (x : ∀ s, NativeGibbsSpeciesIndex L M v input s (k s)) (s : Option C) :
    Jet (inputSpeciesBox L M k s) :=
  hilbertJetEquiv _ ((input s).sector (k s) (x s).1 |>.state (x s).2).val

/-- Regroup the product spectral labels by their conserved total particle number. -/
abbrev NativeGibbsTotalIndex (n : ℕ) :=
  Σ k : {k : Option C → ℕ // (∑ s, k s) = n}, ∀ s, NativeGibbsSpeciesIndex L M v input s (k.val s)

private def nativeGibbsSpeciesIndexEquiv (s : Option C) :
    (input s).FullSpectralIndex ≃ (Σ n, NativeGibbsSpeciesIndex L M v input s n) where
  toFun x := ⟨x.1.val, ⟨x.1.property, x.2⟩⟩
  invFun x := ⟨⟨x.1, x.2.1⟩, x.2.2⟩
  left_inv := by rintro ⟨⟨n, hn⟩, x⟩; rfl
  right_inv := by rintro ⟨n, hn, x⟩; rfl

/-- The independent product Gibbs index and its regrouping at every exact
total number describe exactly the same spectrum. -/
def nativeGibbsTotalIndexEquiv : Ω ≃ (Σ n, NativeGibbsTotalIndex L M v input n) :=
  let e := (Equiv.piCongrRight (nativeGibbsSpeciesIndexEquiv L M v input)).trans
    (exchangeFillingOccupationIndexEquiv (NativeGibbsSpeciesIndex L M v input))
  let f := Equiv.sigmaFiberEquiv (fun k : Option C → ℕ ↦ ∑ s, k s)
  (e.trans (Equiv.sigmaCongrLeft (β := fun k ↦ ∀ s, NativeGibbsSpeciesIndex L M v input s (k s)) f).symm).trans
    (Equiv.sigmaAssoc (fun (n : ℕ) (k : {k : Option C → ℕ // (∑ s, k s) = n}) ↦
      ∀ s, NativeGibbsSpeciesIndex L M v input s (k.val s)))

/-- Enumerate the disjoint original species labels once inside their total-number sector. -/
def nativeGibbsLabelEquiv (n : ℕ) (k : {k : Option C → ℕ // (∑ s, k s) = n}) :
    (Σ s, Fin (k.val s)) ≃ Fin n :=
  Fintype.equivOfCardEq (by rw [Fintype.card_sigma, Fintype.card_fin]; simpa using k.property)

/-- The true symmetric input wave of the independent Gibbs product. -/
def nativeGibbsTotalWave (n : ℕ) (x : NativeGibbsTotalIndex L M v input n) :
    Lp ℂ 2 (Measure.pi fun _ : Fin n ↦ inputVolume C L M) :=
  (symmetricProductJetAt L M x.1.val (nativeGibbsLabelEquiv n x.1)
    (nativeGibbsSectorJet L M v input x.1.val x.2)).1

omit [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C] in
/-- Every actual spectral factor has the form domain of its original interaction. -/
theorem nativeGibbsSectorJet_mem_formDomain (k : Option C → ℕ)
    (x : ∀ s, NativeGibbsSpeciesIndex L M v input s (k s)) (s : Option C) :
    nativeGibbsSectorJet L M v input k x s ∈ formDomain (inputSpeciesBox L M k s) (v s) :=
  (mem_hilbertFormDomain _ _ _).mp (((input s).sector (k s) (x s).1 |>.state (x s).2).property)

omit [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C] in
private theorem nativeGibbsSectorJet_bosonic (k : Option C → ℕ)
    (x : ∀ s, NativeGibbsSpeciesIndex L M v input s (k s)) (s : Option C) :
    IsBosonic (inputSpeciesBox L M k s) (nativeGibbsSectorJet L M v input k x s).1 :=
  (nativeGibbsSectorJet_mem_formDomain L M v input k x s).2

omit [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C] in
private theorem inner_nativeGibbsSectorJet (k : Option C → ℕ)
    (x y : ∀ s, NativeGibbsSpeciesIndex L M v input s (k s)) (s : Option C) :
    ⟪(nativeGibbsSectorJet L M v input k x s).1, (nativeGibbsSectorJet L M v input k y s).1⟫_ℂ =
      if x s = y s then 1 else 0 := by
  let a := x s
  let b := y s
  change _ = if a = b then 1 else 0
  let box := inputSpeciesBox L M k s
  let U : BosonicL2 box := formEmbedding box (v s) (((input s).sector (k s) a.1).state a.2)
  let V : BosonicL2 box := formEmbedding box (v s) (((input s).sector (k s) b.1).state b.2)
  have hInner : ⟪(nativeGibbsSectorJet L M v input k x s).1, (nativeGibbsSectorJet L M v input k y s).1⟫_ℂ =
      ⟪U, V⟫_ℂ := (bosonicSubmodule box).subtypeₗᵢ.inner_map_map U V
  have h := (orthonormal_iff_ite.mp ((input s).sector (k s) a.1).orthonormal_state) a.2 b.2
  have hv : a = b ↔ a.2 = b.2 := by
    rcases a with ⟨ha, a⟩
    rcases b with ⟨hb, b⟩
    simp
  have hSpectral : ⟪U, V⟫_ℂ = if a.2 = b.2 then 1 else 0 := by
    dsimp only [U, V, box, inputSpeciesBox]
    exact h
  exact hInner.trans (hSpectral.trans (by simp only [hv]))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- The product Gibbs family is genuinely orthonormal in every native total sector,
including tuples sharing a total but having different species occupations. -/
theorem orthonormal_nativeGibbsTotalWave (n : ℕ) : Orthonormal ℂ (nativeGibbsTotalWave L M v input n) := by
  apply orthonormal_iff_ite.mpr
  rintro ⟨k, x⟩ ⟨q, y⟩
  by_cases hk : k = q
  · subst q
    unfold nativeGibbsTotalWave
    rw [inner_symmetricProductJetAt_same_speciesCount L M k.val _ _ _
      (nativeGibbsSectorJet_bosonic L M v input k.val y)]
    by_cases h : x = y
    · subst y
      rw [ite_eq_left rfl]
      exact Finset.prod_eq_one fun s _ ↦ (inner_nativeGibbsSectorJet L M v input k.val x x s).trans (ite_eq_left rfl)
    · rw [ite_eq_right (fun e ↦ h ((Sigma.mk.inj_iff.mp e).2.eq))]
      have hDiff : ∃ s, x s ≠ y s := by
        by_contra! he
        exact h (funext he)
      obtain ⟨s, hs⟩ := hDiff
      exact Finset.prod_eq_zero (Finset.mem_univ s)
        ((inner_nativeGibbsSectorJet L M v input k.val x y s).trans (ite_eq_right hs))
  · rw [ite_eq_right (fun e ↦ hk (congrArg Sigma.fst e))]
    exact inner_symmetricProductJetAt_eq_zero_of_speciesCount_ne L M k.val (fun h ↦ hk (Subtype.ext h))
      (nativeGibbsLabelEquiv n k) (nativeGibbsLabelEquiv n q)
      (nativeGibbsSectorJet L M v input k.val x) (nativeGibbsSectorJet L M v input q.val y)
      (nativeGibbsTotalWave L M v input n ⟨k, x⟩) (nativeGibbsTotalWave L M v input n ⟨q, y⟩)
      (symmetricProductInputRepresentative_ae L M k.val (nativeGibbsLabelEquiv n k) _)
      (symmetricProductInputRepresentative_ae L M q.val (nativeGibbsLabelEquiv n q) _)

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
