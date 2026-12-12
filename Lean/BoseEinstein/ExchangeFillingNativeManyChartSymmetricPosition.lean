import BoseEinstein.ExchangeFillingNativeManyChartSymmetricGibbs

/-! Exact position readout of the actual symmetrized independent Gibbs input. -/

namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter Set MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace
noncomputable section

open private measurePreserving_inputLabelReindex from BoseEinstein.ExchangeFillingNativeManyChartGibbsCore
open private waveRelabel waveRelabel_ae measurePreserving_waveRelabel
  from BoseEinstein.ExchangeFillingCoordinateRotationWave

variable {C : Type*} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable (L M : SideLength) (k : Option C → ℕ) {N : ℕ}

local notation "Labels" => Σ s, Fin (k s)
local notation "InPoint" => ExchangeFillingManyChartInputPoint C L M
local notation "B" => inputSpeciesBox L M k
local notation "ν" => Measure.pi (fun _ : Fin N ↦ inputVolume C L M)
local notation "ν₁" => inputVolume C L M
local notation "η" => fun s : Option C ↦ (volume : Measure (Configuration (B s)))
local notation "Input" => InputSpeciesConfigurations L M k

/-- The ordered product of the actual L² representatives on the independent tori. -/
def orderedProductInputRep (E : Labels ≃ Fin N) (u : ∀ s, Jet (B s)) (x : Fin N → InPoint) : ℂ :=
  extendInputSpecies L M k (fun z : Input ↦ ∏ s, (u s).1 (z s)) (x ∘ E)

theorem orderedProductJetAt_ae_inputRep (E : Labels ≃ Fin N) (u : ∀ s, Jet (B s)) :
    (orderedProductJetAt L M k E u).1 =ᵐ[ν] orderedProductInputRep L M k E u := by
  let P := (orderedProductJet L M k u).1
  let hE := measurePreserving_inputLabelReindex L M k E
  exact (Lp.coeFn_compMeasurePreserving P hE).trans (hE.quasiMeasurePreserving.ae
    (inputSpeciesExtension_ae L M k _ _ (exchangeFillingFiniteTensor_ae η (fun s ↦ (u s).1))))

theorem orderedProductJetAt_supported (E : Labels ≃ Fin N) (u : ∀ s, Jet (B s)) :
    ∀ᵐ x ∂ν, x ∉ nativeAssignmentBranch (orderedInputAssignment k E) →
      (orderedProductJetAt L M k E u).1 x = 0 := by
  filter_upwards [orderedProductJetAt_ae_inputRep L M k E u] with x hx hB
  rw [hx, orderedProductInputRep, extendInputSpecies,
    indicator_of_notMem (fun h ↦ hB ((comp_mem_inputSpeciesBranch_iff L M k E x).1 h))]

omit [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C] in
private theorem mem_nativeAssignmentBranch_comp (s : Fin N → Option C) (x : Fin N → InPoint)
    (p : Equiv.Perm (Fin N)) (hp : s ∘ p = s) :
    x ∘ p ∈ nativeAssignmentBranch s ↔ x ∈ nativeAssignmentBranch s := by
  constructor
  · intro h
    have h' : s ∘ p.symm = s := by
      funext a
      simpa only [Function.comp_apply, p.apply_symm_apply] using (congrFun hp (p.symm a)).symm
    exact (show inputTag L M ∘ x = (inputTag L M ∘ (x ∘ p)) ∘ p.symm by funext a; simp [Function.comp_apply])
      |>.trans ((congrArg (· ∘ p.symm) h).trans h')
  · intro h
    exact (congrArg (· ∘ p) h).trans hp

omit [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C] in
private theorem exists_torusPerm_of_stabilizer (p : Equiv.Perm Labels) (hp : ∀ i, (p i).1 = i.1) (s : Option C) :
    ∃ q : Equiv.Perm (Fin (k s)), ∀ i : Fin (k s), p ⟨s, i⟩ = ⟨s, q i⟩ := by
  let f (i : Fin (k s)) : Fin (k s) := Fin.cast (congrArg k (hp ⟨s, i⟩)) (p ⟨s, i⟩).2
  have h (i : Fin (k s)) : p ⟨s, i⟩ = ⟨s, f i⟩ := by
    have hi := hp ⟨s, i⟩
    rcases he : p ⟨s, i⟩ with ⟨d, j⟩
    rw [he] at hi
    change d = s at hi
    subst d
    apply congrArg (Sigma.mk s)
    apply Fin.ext
    exact (congrArg (fun z : Labels ↦ z.2.val) he).symm
  have hf : Function.Injective f := by
    intro i j hij
    have hc : p (⟨s, i⟩ : Labels) = p ⟨s, j⟩ := by rw [h i, h j, hij]
    exact (Sigma.mk.inj_iff.mp (p.injective hc)).2.eq
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), h⟩

set_option maxHeartbeats 1650000 in
/-- Ordered product inputs made of bosonic sector factors are invariant under the
stabilizer of their complete physical and auxiliary label assignment. -/
theorem waveRelabel_orderedProductJetAt_stabilizer (E : Labels ≃ Fin N) (u : ∀ s, Jet (B s))
    (hu : ∀ s, IsBosonic (B s) (u s).1) (p : Equiv.Perm (Fin N))
    (hp : orderedInputAssignment k E ∘ p = orderedInputAssignment k E) :
    waveRelabel p (orderedProductJetAt L M k E u).1 = (orderedProductJetAt L M k E u).1 := by
  let p' : Equiv.Perm Labels := E.trans (p.trans E.symm)
  have hp' (i : Labels) : (p' i).1 = i.1 := by
    simpa only [p', Equiv.trans_apply, orderedInputAssignment, Function.comp_apply, E.symm_apply_apply] using
      congrFun hp (E i)
  choose q hq using fun s ↦ exists_torusPerm_of_stabilizer k p' hp' s
  have hProj (x : Fin N → InPoint) (s : Option C) :
      projectInputSpecies L M k ((x ∘ p) ∘ E) s =
        relabelConfiguration (B s) (q s) (projectInputSpecies L M k (x ∘ E) s) := by
    funext i
    have he : p (E ⟨s, i⟩) = E ⟨s, q s i⟩ := by
      simpa only [p', Equiv.trans_apply, E.apply_symm_apply] using congrArg E (hq s i)
    have hrel := relabelConfiguration_apply (B s) (q s) (projectInputSpecies L M k (x ∘ E) s) i
    rw [hrel]
    simp only [projectInputSpecies, Function.comp_apply, he]
    rfl
  have hFact : ∀ᵐ z ∂inputSpeciesConfigurationVolume L M k,
      (∏ s, (u s).1 (relabelConfiguration (B s) (q s) (z s))) = ∏ s, (u s).1 (z s) := by
    have hEach (s : Option C) :=
      (Measure.quasiMeasurePreserving_eval η s).ae (hu s (q s))
    filter_upwards [eventually_all.2 hEach] with z hz
    exact Finset.prod_congr rfl fun s _ ↦ by
      rw [show relabelConfiguration (B s) (q s) (z s) = (fun i ↦ z s (q s i)) from funext
        (relabelConfiguration_apply (B s) (q s) (z s))]
      exact hz s
  have hBranch := (measurePreserving_projectInputSpecies L M k).quasiMeasurePreserving.ae hFact
  have hFull := (ae_restrict_iff' (measurableSet_inputSpeciesBranch L M k)).1 hBranch
  have hLift := (measurePreserving_inputLabelReindex L M k E).quasiMeasurePreserving.ae hFull
  have hr := orderedProductJetAt_ae_inputRep L M k E u
  apply Lp.ext
  filter_upwards [waveRelabel_ae p (orderedProductJetAt L M k E u).1, hr,
    (measurePreserving_waveRelabel (μ := ν₁) p).quasiMeasurePreserving.ae hr, hLift] with x hPerm hx hx' hMass
  rw [hPerm, hx, hx']
  unfold orderedProductInputRep extendInputSpecies
  by_cases hB : x ∈ nativeAssignmentBranch (orderedInputAssignment k E)
  · have h0 := (comp_mem_inputSpeciesBranch_iff L M k E x).2 hB
    have h1 := (comp_mem_inputSpeciesBranch_iff L M k E (x ∘ p)).2
      ((mem_nativeAssignmentBranch_comp L M _ x p hp).2 hB)
    rw [indicator_of_mem h0, indicator_of_mem h1]
    simp only [Function.comp_apply, hProj]
    exact hMass h0
  · have h0 := fun h ↦ hB ((comp_mem_inputSpeciesBranch_iff L M k E x).1 h)
    have h1 := fun h ↦ hB ((mem_nativeAssignmentBranch_comp L M _ x p hp).1
      ((comp_mem_inputSpeciesBranch_iff L M k E (x ∘ p)).1 h))
    rw [indicator_of_notMem h0, indicator_of_notMem h1]

/-- All bounded label-invariant position observables of the actual symmetrized Gibbs
product agree exactly with the same observable on its independent ordered product. -/
theorem integral_symmetricProductJetAt_weightedPosition_eq (E : Labels ≃ Fin N) (u : ∀ s, Jet (B s))
    (hu : ∀ s, IsBosonic (B s) (u s).1)
    (g : (Fin N → InPoint) → ℝ) (hg : MemLp (fun x ↦ (g x : ℂ)) ∞ ν)
    (hInv : ∀ (p : Equiv.Perm (Fin N)) x, g (x ∘ p) = g x) :
    (∫ x, g x * ‖(symmetricProductJetAt L M k E u).1 x‖ ^ 2 ∂ν) =
      ∫ x, g x * ‖orderedProductInputRep L M k E u x‖ ^ 2 ∂ν := by
  refine (integral_symmetrizeInput_weightedPosition_eq (orderedInputAssignment k E)
    (orderedProductJetAt L M k E u).1 (orderedProductJetAt_supported L M k E u)
    (waveRelabel_orderedProductJetAt_stabilizer L M k E u hu) g hg hInv).trans ?_
  apply integral_congr_ae
  filter_upwards [orderedProductJetAt_ae_inputRep L M k E u] with x hx
  rw [hx]

set_option backward.isDefEq.respectTransparency false in
/-- Each independently normalized sector contributes its actual Hilbert-space norm. -/
theorem norm_symmetricProductJetAt_wave (E : Labels ≃ Fin N) (u : ∀ s, Jet (B s))
    (hu : ∀ s, IsBosonic (B s) (u s).1) :
    ‖(symmetricProductJetAt L M k E u).1‖ = ∏ s, ‖(u s).1‖ := by
  let J := orderedProductJetAt L M k E u
  have hS := orderedProductJetAt_supported L M k E u
  have h := inner_symmetrizeInput_eq (orderedInputAssignment k E) hS hS
    (waveRelabel_orderedProductJetAt_stabilizer L M k E u hu)
  have he : ‖(symmetricProductJetAt L M k E u).1‖ ^ 2 = ‖J.1‖ ^ 2 := by
    have hr := congrArg Complex.re h
    simp only [inner_self_eq_norm_sq_to_K] at hr
    change ((Complex.ofReal ‖(symmetricProductJetAt L M k E u).1‖) ^ 2).re =
      ((Complex.ofReal ‖J.1‖) ^ 2).re at hr
    simpa only [← Complex.ofReal_pow, Complex.ofReal_re] using hr
  rw [(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he]
  unfold J orderedProductJetAt
  simp only [LinearIsometry.norm_map]
  change ‖inputSpeciesExtension L M k (exchangeFillingFiniteTensor η (fun s ↦ (u s).1))‖ = _
  rw [(inputSpeciesExtension L M k).norm_map, norm_exchangeFillingFiniteTensor]

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
