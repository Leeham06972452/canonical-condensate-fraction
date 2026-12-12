import BoseEinstein.ExchangeFillingNativeManyChartSymmetricInput

/-! The actual bosonic multichart input graph from independent canonical Gibbs form factors. -/

namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter Set MeasureTheory
open scoped ENNReal Topology BigOperators
noncomputable section

open private mem_range_insertSpecies_iff measurePreserving_inputLabelReindex
  from BoseEinstein.ExchangeFillingNativeManyChartGibbsCore

variable {C : Type*} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable (L M : SideLength) (k : Option C → ℕ) {N : ℕ}

local notation "Labels" => Σ s, Fin (k s)
local notation "InPoint" => ExchangeFillingManyChartInputPoint C L M
local notation "B" => inputSpeciesBox L M k
local notation "ν" => Measure.pi (fun _ : Fin N ↦ inputVolume C L M)
local notation "Dir" => Fin N × Fin 3

/-- The ordered native input assignment after the placement in the total-number sector. -/
def orderedInputAssignment (E : Labels ≃ Fin N) (a : Fin N) : Option C := (E.symm a).1

omit [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C] in
theorem comp_mem_inputSpeciesBranch_iff (E : Labels ≃ Fin N) (x : Fin N → InPoint) :
    x ∘ E ∈ inputSpeciesBranch L M k ↔ x ∈ nativeAssignmentBranch (orderedInputAssignment k E) := by
  constructor
  · intro h
    funext a
    have ht := (mem_range_insertSpecies_iff L M (E.symm a).1 _).1 (h (E.symm a) (mem_univ _))
    simpa only [Function.comp_apply, E.apply_symm_apply, orderedInputAssignment] using ht
  · intro h a _
    apply (mem_range_insertSpecies_iff L M a.1 _).2
    have ht := congrFun h (E a)
    simpa only [Function.comp_apply, E.symm_apply_apply, orderedInputAssignment] using ht

/-- The actual bosonic form jet of one physical and all independent auxiliary sectors. -/
def symmetricProductJetAt (E : Labels ≃ Fin N) (u : ∀ s, Jet (B s)) :=
  symmetrizeInputJet (orderedInputAssignment k E) (orderedProductJetAt L M k E u)

/-- The normalized bosonic test representative formed from actual sector test vectors. -/
def symmetricProductValueAt (E : Labels ≃ Fin N) {v : Option C → Interaction}
    (f : ∀ s, SmoothTest (B s) (v s)) (x : Fin N → InPoint) : ℂ :=
  symmetrizeInputValue (orderedInputAssignment k E) (orderedProductValueAt L M k E f) x

omit [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C] in
theorem symmetricProductValueAt_symmetric (E : Labels ≃ Fin N) {v : Option C → Interaction}
    (f : ∀ s, SmoothTest (B s) (v s)) (p : Equiv.Perm (Fin N)) (x : Fin N → InPoint) :
    symmetricProductValueAt L M k E f (x ∘ p) = symmetricProductValueAt L M k E f x :=
  symmetrizeInputValue_symmetric _ _ p x

omit [DecidableEq C] in
theorem measurable_symmetricProductValueAt (E : Labels ≃ Fin N) {v : Option C → Interaction}
    (f : ∀ s, SmoothTest (B s) (v s)) : Measurable (symmetricProductValueAt L M k E f) :=
  measurable_symmetrizeInputValue _ (measurable_orderedProductValueAt L M k E f)

omit [MeasurableSpace C] [MeasurableSingletonClass C] in
theorem inputDirectionallyDifferentiable_symmetricProductValueAt (E : Labels ≃ Fin N)
    {v : Option C → Interaction} (f : ∀ s, SmoothTest (B s) (v s)) (a : Fin N) (j : Fin 3) :
    InputDirectionallyDifferentiable a j (symmetricProductValueAt L M k E f) :=
  inputDirectionallyDifferentiable_symmetrizeInputValue _ _
    (inputDirectionallyDifferentiable_orderedProductValueAt L M k E f) a j

omit [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C] in
theorem symmetricProductValueAt_fixedPhysicalNumber (E : Labels ≃ Fin N) {v : Option C → Interaction}
    (f : ∀ s, SmoothTest (B s) (v s)) (x : Fin N → InPoint)
    (hx : localExchangePhysicalCount (inputPhysicalTag ∘ x) ≠ k none) :
    symmetricProductValueAt L M k E f x = 0 :=
  symmetrizeInputValue_fixedPhysicalNumber _ _ _ (orderedProductValueAt_fixedPhysicalNumber L M k E f) x hx

theorem symmetricProductJetAt_ae_test (E : Labels ≃ Fin N) {v : Option C → Interaction}
    (f : ∀ s, SmoothTest (B s) (v s)) :
    let J := symmetricProductJetAt L M k E (fun s ↦ (f s).jet)
    let U := symmetricProductValueAt L M k E f
    J.1 =ᵐ[ν] U ∧ ∀ q : Dir, J.2 q =ᵐ[ν] inputDirectionalDerivative q.1 q.2 U := by
  have h := orderedProductJetAt_ae_test L M k E f
  exact symmetrizeInputJet_ae _ _ _ (inputDirectionallyDifferentiable_orderedProductValueAt L M k E f) h.1 h.2

theorem continuous_symmetricProductJetAt (E : Labels ≃ Fin N) : Continuous (symmetricProductJetAt L M k E) :=
  (continuous_symmetrizeInputJet (L := L) (M := M) (orderedInputAssignment k E)).comp
    (continuous_orderedProductJetAt L M k E)

theorem exists_symmetricProductJetAt_form_sequence (E : Labels ≃ Fin N)
    {v : Option C → Interaction} (u : ∀ s, Jet (B s)) (hu : ∀ s, u s ∈ formDomain (B s) (v s)) :
    ∃ f : ℕ → ∀ s, SmoothTest (B s) (v s),
      Tendsto (fun l ↦ symmetricProductJetAt L M k E (fun s ↦ (f l s).jet))
        atTop (𝓝 (symmetricProductJetAt L M k E u)) := by
  obtain ⟨f, hf⟩ := exists_orderedProductJetAt_form_sequence L M k E u hu
  exact ⟨f, ((continuous_symmetrizeInputJet (L := L) (M := M) (orderedInputAssignment k E)).tendsto
    (orderedProductJetAt L M k E u)).comp hf⟩

section ActualGibbsForm

variable {m : ℕ}
local notation "Θ" => Fin (m + 1) → (Fin (m + 1) → InPoint) → ℝ
local notation "Derivative" => Fin (m + 1) × Fin 3
local notation "νN" => Measure.pi (fun _ : Fin (m + 1) ↦ inputVolume C L M)
local notation "μN" => Measure.pi (fun _ : Fin (m + 1) ↦ pointVolume C L M)
local notation "Point" => ExchangeFillingManyChartPoint C L M

set_option maxHeartbeats 1800000 in
/-- The true bosonic Gibbs sector product of the physical and all independent auxiliary
form states admits simultaneous exchange with the exact measured kinetic charge. -/
theorem exists_jointIsometry_symmetricProduct_outputForm
    (E : Labels ≃ Fin (m + 1)) (F : ExchangeFillingNativeChartFamily C L M)
    (θ : Θ) (hθ : ∀ b, Measurable (θ b)) (hPhysical : ∀ x a u, x a = Sum.inl u → θ a x = 0)
    (hDiffθ : ∀ (q : Derivative) b, InputDirectionallyDifferentiable q.1 q.2 (θ b))
    (Bnd : Derivative → ℝ) (hB : ∀ q, 0 ≤ Bnd q)
    (hWeight : ∀ q x, F.kineticWeight θ q x ≤ ENNReal.ofReal (Bnd q))
    {v : Option C → Interaction} (u : ∀ s, Jet (B s)) (hu : ∀ s, u s ∈ formDomain (B s) (v s))
    (A : Set ((Fin (m + 1) → Point) → ℂ))
    (hA : ∀ f : ∀ s, SmoothTest (B s) (v s), F.jointValue θ (symmetricProductValueAt L M k E f) ∈ A) :
    ∃ e : Derivative → Lp ℂ 2 μN, (F.jointIsometry θ hθ hPhysical (symmetricProductJetAt L M k E u).1, e) ∈
      closure (outputDirectionalJets A) ∧
      ∀ q, ‖e q‖ ^ 2 = ‖(symmetricProductJetAt L M k E u).2 q‖ ^ 2 +
        ∫ x, (F.kineticWeight θ q x).toReal * ‖(symmetricProductJetAt L M k E u).1 x‖ ^ 2 ∂νN := by
  let J := symmetricProductJetAt L M k E u
  obtain ⟨f, hLim⟩ := exists_symmetricProductJetAt_form_sequence L M k E u hu
  let U (l : ℕ) := symmetricProductValueAt L M k E (f l)
  let Jl (l : ℕ) := symmetricProductJetAt L M k E (fun s ↦ (f l s).jet)
  have hRep (l : ℕ) := symmetricProductJetAt_ae_test L M k E (f l)
  have hULp (l : ℕ) : MemLp (U l) 2 νN := (Lp.memLp (Jl l).1).ae_eq (hRep l).1
  have hDLp (l : ℕ) (q : Derivative) : MemLp (inputDirectionalDerivative q.1 q.2 (U l)) 2 νN :=
    (Lp.memLp ((Jl l).2 q)).ae_eq ((hRep l).2 q)
  have hLeft : Tendsto (fun l ↦ (hULp l).toLp (U l)) atTop (𝓝 J.1) := by
    refine ((continuous_fst.tendsto J).comp hLim).congr fun l ↦ ?_
    exact Lp.ext ((hRep l).1.trans (hULp l).coeFn_toLp.symm)
  have hRight (q : Derivative) : Tendsto (fun l ↦ (hDLp l q).toLp
      (inputDirectionalDerivative q.1 q.2 (U l))) atTop (𝓝 (J.2 q)) := by
    refine ((((continuous_apply q).comp continuous_snd).tendsto J).comp hLim).congr fun l ↦ ?_
    exact Lp.ext (((hRep l).2 q).trans (hDLp l q).coeFn_toLp.symm)
  obtain ⟨e, hGraph, _, hExact⟩ := F.exists_jointIsometry_outputForm θ hθ hPhysical hDiffθ Bnd hB hWeight U
    (fun l ↦ measurable_symmetricProductValueAt L M k E (f l))
    (fun l q ↦ inputDirectionallyDifferentiable_symmetricProductValueAt L M k E (f l) q.1 q.2) (k none)
    (fun l ↦ symmetricProductValueAt_fixedPhysicalNumber L M k E (f l))
    hULp hDLp J.1 J.2 hLeft hRight A (fun l ↦ hA (f l))
  exact ⟨e, hGraph, hExact⟩

end ActualGibbsForm
end
end ExchangeFillingNativeChartFamily
end BoseEinstein
