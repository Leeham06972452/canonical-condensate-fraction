import BoseEinstein.ExchangeFillingNativeManyChartInputBranch
import BoseEinstein.ExchangeFillingNativeProductDerivative
import BoseEinstein.CuttingProductWave

/-! Ordered native input jets built from all independent canonical form cores. -/

namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter Set MeasureTheory
open scoped BigOperators ENNReal Topology
noncomputable section

open private hasDerivAt_update_configurationCoordinate from BoseEinstein.ExchangeFillingNativeProductDerivative
open private measurable_smoothTest_wave from BoseEinstein.CuttingProductWave

variable {C : Type*} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable (L M : SideLength) (k : Option C → ℕ)

local notation "InPoint" => ExchangeFillingManyChartInputPoint C L M
local notation "Labels" => Σ s, Fin (k s)
local notation "B" => inputSpeciesBox L M k
local notation "Config" => InputSpeciesConfigurations L M k
local notation "ν" => inputSpeciesConfigurationVolume L M k
local notation "μ" => Measure.pi (fun _ : Labels ↦ inputVolume C L M)
local notation "η" => fun s : Option C ↦ (volume : Measure (Configuration (B s)))
local notation "Pos" => fun s : Option C ↦ Configuration (B s)

omit [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C] in
private theorem mem_range_insertSpecies_iff (s : Option C) (t : InPoint) :
    t ∈ range (insertSpecies L M s) ↔ inputTag L M t = s := by
  constructor
  · rintro ⟨y, rfl⟩
    exact inputTag_insertSpecies L M s y
  · intro h
    rcases t with x | ⟨c, y⟩
    · change none = s at h
      subst s
      exact ⟨x, rfl⟩
    · change some c = s at h
      subst s
      exact ⟨y, rfl⟩

omit [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C] in
private theorem inputSpeciesBranch_shift (a : Labels) (j : Fin 3) (t : ℝ) (x : Labels → InPoint) :
    inputShiftAt a j t x ∈ inputSpeciesBranch L M k ↔ x ∈ inputSpeciesBranch L M k := by
  simp only [inputSpeciesBranch, mem_univ_pi, mem_range_insertSpecies_iff]
  refine forall_congr' fun i ↦ ?_
  by_cases h : i = a
  · subst i
    simp only [inputShiftAt, Function.update_self]
    rcases hx : x a with x | ⟨c, y⟩ <;> rfl
  · simp only [inputShiftAt, Function.update_of_ne h]

omit [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C] in
private theorem projectInputSpecies_shift (a : Labels) (j : Fin 3) (t : ℝ) (x : Labels → InPoint)
    (hx : x ∈ inputSpeciesBranch L M k) :
    let z := projectInputSpecies L M k x
    projectInputSpecies L M k (inputShiftAt a j t x) =
      Function.update z a.1 (Function.update (z a.1) a.2
        (z a.1 a.2 + exchangeTorusShift (inputSpeciesSide L M a.1) j t)) := by
  intro z
  funext s i
  obtain ⟨c, b⟩ := a
  by_cases hs : s = c
  · subst s
    by_cases hi : i = b
    · subst i
      have h := hx ⟨c, b⟩ (mem_univ _)
      obtain ⟨y, hy⟩ := h
      simp only [projectInputSpecies, inputShiftAt, z, Function.update_self, ← hy, readSpecies_insertSpecies]
      cases c <;> rfl
    · have he : (⟨c, i⟩ : Labels) ≠ ⟨c, b⟩ := fun h ↦ hi (Sigma.mk.inj_iff.mp h).2.eq
      simp only [projectInputSpecies, inputShiftAt, Function.update_of_ne he, Function.update_self,
        Function.update_of_ne hi, z]
  · have he : (⟨s, i⟩ : Labels) ≠ ⟨c, b⟩ := fun h ↦ hs (congrArg Sigma.fst h)
    simp only [projectInputSpecies, inputShiftAt, Function.update_of_ne he, Function.update_of_ne hs, z]

/-- The actual test wave of the product sector, supported in the chosen input assignment. -/
def orderedProductValue {v : Option C → Interaction} (f : ∀ s, SmoothTest (B s) (v s)) :
    (Labels → InPoint) → ℂ :=
  extendInputSpecies L M k fun z ↦ ∏ s, (f s).toFun (z s)

omit [DecidableEq C] in
theorem measurable_orderedProductValue {v : Option C → Interaction} (f : ∀ s, SmoothTest (B s) (v s)) :
    Measurable (orderedProductValue L M k f) :=
  ((Finset.measurable_prod _ fun s _ ↦ (measurable_smoothTest_wave (f s)).comp (measurable_pi_apply s)).comp
    (measurePreserving_projectInputSpecies L M k).measurable).indicator (measurableSet_inputSpeciesBranch L M k)

omit [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C] in
theorem orderedProductValue_fixedPhysicalNumber {v : Option C → Interaction} (f : ∀ s, SmoothTest (B s) (v s))
    (x : Labels → InPoint) (hx : localExchangePhysicalCount (inputPhysicalTag ∘ x) ≠ k none) :
    orderedProductValue L M k f x = 0 := by
  apply indicator_of_notMem
  intro h
  apply hx
  have hTag (i : Labels) : inputPhysicalTag (x i) = i.1.isSome := by
    have hp (s : Option C) (y : Torus (inputSpeciesSide L M s)) :
        inputPhysicalTag (insertSpecies L M s y) = s.isSome := by cases s <;> rfl
    obtain ⟨y, hy⟩ := h i (mem_univ i)
    rw [← hy]
    exact hp i.1 y
  unfold localExchangePhysicalCount
  simp_rw [Function.comp_apply, hTag, Fintype.sum_sigma]
  rw [Fintype.sum_option]
  simp

omit [MeasurableSpace C] [MeasurableSingletonClass C] in
private theorem hasDerivAt_orderedProductValue {v : Option C → Interaction} (f : ∀ s, SmoothTest (B s) (v s))
    (a : Labels) (j : Fin 3) (x : Labels → InPoint) :
    HasDerivAt (fun t ↦ orderedProductValue L M k f (inputShiftAt a j t x))
      (extendInputSpecies L M k (fun z ↦ ∏ s,
        (Function.update (fun s ↦ (f s).toFun) a.1 (coordinateDerivative (B a.1) (f a.1).toFun (a.2, j)) s)
          (z s)) x) 0 := by
  by_cases hx : x ∈ inputSpeciesBranch L M k
  · let z := projectInputSpecies L M k x
    let P := ∏ s ∈ Finset.univ.erase a.1, (f s).toFun (z s)
    let path (t : ℝ) := Function.update (z a.1) a.2
      (z a.1 a.2 + exchangeTorusShift (inputSpeciesSide L M a.1) j t)
    have hPath (t : ℝ) : orderedProductValue L M k f (inputShiftAt a j t x) =
        (f a.1).toFun (path t) * P := by
      rw [orderedProductValue, extendInputSpecies, indicator_of_mem ((inputSpeciesBranch_shift L M k a j t x).2 hx)]
      simp only [Function.comp_apply, projectInputSpecies_shift L M k a j t x hx]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a.1), Function.update_self]
      congr 1
      apply Finset.prod_congr rfl
      intro s hs
      rw [Function.update_of_ne (Finset.mem_erase.mp hs).1]
    have hD : extendInputSpecies L M k (fun z ↦ ∏ s, Function.update (fun s ↦ (f s).toFun) a.1
        (coordinateDerivative (B a.1) (f a.1).toFun (a.2, j)) s (z s)) x =
        coordinateDerivative (B a.1) (f a.1).toFun (a.2, j) (z a.1) * P := by
      rw [extendInputSpecies, indicator_of_mem hx]
      simp only [Function.comp_apply]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a.1), Function.update_self]
      congr 1
      apply Finset.prod_congr rfl
      intro s hs
      rw [Function.update_of_ne (Finset.mem_erase.mp hs).1]
    simp_rw [hPath, hD]
    exact (hasDerivAt_update_configurationCoordinate (B a.1) (f a.1) (z a.1) a.2 j).mul_const P
  · have he : (fun t ↦ orderedProductValue L M k f (inputShiftAt a j t x)) = fun _ ↦ 0 := by
      funext t
      exact indicator_of_notMem (fun ht ↦ hx ((inputSpeciesBranch_shift L M k a j t x).mp ht)) _
    rw [he, extendInputSpecies, indicator_of_notMem hx]
    exact hasDerivAt_const _ _

omit [MeasurableSpace C] [MeasurableSingletonClass C] in
theorem inputDirectionallyDifferentiable_orderedProductValue {v : Option C → Interaction}
    (f : ∀ s, SmoothTest (B s) (v s)) (a : Labels) (j : Fin 3) :
    InputDirectionallyDifferentiable a j (orderedProductValue L M k f) :=
  fun x ↦ (hasDerivAt_orderedProductValue L M k f a j x).differentiableAt

omit [MeasurableSpace C] [MeasurableSingletonClass C] in
theorem inputDirectionalDerivative_orderedProductValue {v : Option C → Interaction}
    (f : ∀ s, SmoothTest (B s) (v s)) (a : Labels) (j : Fin 3) :
    inputDirectionalDerivative a j (orderedProductValue L M k f) = extendInputSpecies L M k (fun z ↦
      ∏ s, Function.update (fun s ↦ (f s).toFun) a.1 (coordinateDerivative (B a.1) (f a.1).toFun (a.2, j)) s (z s)) :=
  funext fun x ↦ (hasDerivAt_orderedProductValue L M k f a j x).deriv

/-- The genuine tensor-product form graph, extended to its ordered labelled input branch. -/
def orderedProductJet (u : ∀ s, Jet (B s)) :
    Lp ℂ 2 μ × (Labels × Fin 3 → Lp ℂ 2 μ) :=
  (inputSpeciesExtension L M k (exchangeFillingFiniteTensor η (fun s ↦ (u s).1)),
    fun q ↦ inputSpeciesExtension L M k (exchangeFillingFiniteTensor η
      (Function.update (fun s ↦ (u s).1) q.1.1 ((u q.1.1).2 (q.1.2, q.2)))))

theorem continuous_orderedProductJet : Continuous (orderedProductJet L M k) := by
  apply Continuous.prodMk
  · exact (inputSpeciesExtension L M k).continuous.comp ((continuous_exchangeFillingFiniteTensor η).comp
      (continuous_pi fun s ↦ continuous_fst.comp (continuous_apply s)))
  · apply continuous_pi
    intro q
    apply (inputSpeciesExtension L M k).continuous.comp
    apply (continuous_exchangeFillingFiniteTensor η).comp
    apply continuous_pi
    intro s
    by_cases hs : s = q.1.1
    · subst s
      simp only [Function.update_self]
      exact (continuous_apply (q.1.2, q.2)).comp
        (continuous_snd.comp (continuous_apply q.1.1))
    · simp only [Function.update_of_ne hs]
      exact continuous_fst.comp (continuous_apply s)

set_option maxHeartbeats 1200000 in
/-- Evaluation on genuine independent factor tests reads the actual native wave and each
Cartesian derivative of its ordered product. -/
theorem orderedProductJet_ae_test {v : Option C → Interaction} (f : ∀ s, SmoothTest (B s) (v s)) :
    let J := orderedProductJet L M k (fun s ↦ (f s).jet)
    J.1 =ᵐ[μ] orderedProductValue L M k f ∧
      ∀ q : Labels × Fin 3, J.2 q =ᵐ[μ] inputDirectionalDerivative q.1 q.2 (orderedProductValue L M k f) := by
  intro J
  constructor
  · exact inputSpeciesExtension_ae L M k _ _ (exchangeFillingFiniteTensor_ae_representatives η
      (fun s ↦ (f s).jet.1) (fun s ↦ (f s).toFun) (fun s ↦ (f s).memLp.coeFn_toLp))
  · intro q
    rw [inputDirectionalDerivative_orderedProductValue]
    apply inputSpeciesExtension_ae
    apply exchangeFillingFiniteTensor_ae_representatives
    intro s
    by_cases hs : s = q.1.1
    · subst s
      rw [Function.update_self, Function.update_self]
      exact ((f q.1.1).partial_memLp (q.1.2, q.2)).coeFn_toLp
    · rw [Function.update_of_ne hs, Function.update_of_ne hs]
      exact (f s).memLp.coeFn_toLp

section Reindex

variable {N : ℕ}
local notation "νN" => Measure.pi (fun _ : Fin N ↦ inputVolume C L M)

omit [DecidableEq C] [MeasurableSingletonClass C] in
private theorem measurePreserving_inputLabelReindex (E : Labels ≃ Fin N) :
    MeasurePreserving (fun x : Fin N → InPoint ↦ x ∘ E) νN μ :=
  (measurePreserving_piCongrLeft (fun _ : Fin N ↦ inputVolume C L M) E).symm _

/-- Place the genuine product form jet in its chosen total-particle sector. -/
def orderedProductJetAt (E : Labels ≃ Fin N) (u : ∀ s, Jet (B s)) :
    Lp ℂ 2 νN × (Fin N × Fin 3 → Lp ℂ 2 νN) :=
  let T := Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_inputLabelReindex L M k E)
  let J := orderedProductJet L M k u
  (T J.1, fun q ↦ T (J.2 (E.symm q.1, q.2)))

theorem continuous_orderedProductJetAt (E : Labels ≃ Fin N) : Continuous (orderedProductJetAt L M k E) := by
  let T : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 νN :=
    Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_inputLabelReindex L M k E)
  have hJ := continuous_orderedProductJet (C := C) L M k
  apply Continuous.prodMk
  · exact T.continuous.comp (continuous_fst.comp hJ)
  · apply continuous_pi
    intro q
    exact T.continuous.comp ((continuous_apply (E.symm q.1, q.2)).comp (continuous_snd.comp hJ))

set_option backward.isDefEq.respectTransparency false in
/-- The input derivative norm factors into the actual derivative of its own
canonical sector and the wave norms of all other independent inputs. -/
theorem norm_sq_orderedProductJetAt_direction (E : Labels ≃ Fin N) (u : ∀ s, Jet (B s))
    (a : Labels) (j : Fin 3) :
    ‖(orderedProductJetAt L M k E u).2 (E a, j)‖ ^ 2 =
      ‖(u a.1).2 (a.2, j)‖ ^ 2 * ∏ s ∈ Finset.univ.erase a.1, ‖(u s).1‖ ^ 2 := by
  unfold orderedProductJetAt
  simp only [LinearIsometry.norm_map, E.symm_apply_apply]
  change ‖inputSpeciesExtension L M k (exchangeFillingFiniteTensor η (Function.update (fun s ↦ (u s).1)
    a.1 ((u a.1).2 (a.2, j))))‖ ^ 2 = _
  rw [(inputSpeciesExtension L M k).norm_map, norm_exchangeFillingFiniteTensor]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a.1), Function.update_self]
  have hProd : (∏ s ∈ Finset.univ.erase a.1, ‖Function.update (fun s ↦ (u s).1)
        a.1 ((u a.1).2 (a.2, j)) s‖) = ∏ s ∈ Finset.univ.erase a.1, ‖(u s).1‖ := by
    apply Finset.prod_congr rfl
    intro s hs
    rw [Function.update_of_ne (Finset.mem_erase.mp hs).1]
  rw [hProd, mul_pow, ← Finset.prod_pow]

/-- The genuine input form kinetic energy of a normalized independent sector product
is exactly the sum of the physical and auxiliary input kinetic energies. -/
theorem sum_norm_sq_orderedProductJetAt (E : Labels ≃ Fin N) (u : ∀ s, Jet (B s))
    (hNorm : ∀ s, ‖(u s).1‖ = 1) :
    (∑ q : Fin N × Fin 3, ‖(orderedProductJetAt L M k E u).2 q‖ ^ 2) =
      ∑ s, ∑ q : Direction (B s), ‖(u s).2 q‖ ^ 2 := by
  calc
    _ = ∑ q : Labels × Fin 3, ‖(orderedProductJetAt L M k E u).2 (E q.1, q.2)‖ ^ 2 :=
      (Equiv.sum_comp (E.prodCongr (Equiv.refl (Fin 3))) (fun q ↦ ‖(orderedProductJetAt L M k E u).2 q‖ ^ 2)).symm
    _ = ∑ q : Labels × Fin 3, ‖(u q.1.1).2 (q.1.2, q.2)‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro q _
      rw [norm_sq_orderedProductJetAt_direction L M k E u q.1 q.2]
      simp only [hNorm, one_pow, Finset.prod_const_one, mul_one]
    _ = _ := by
      simp only [Fintype.sum_prod_type, Fintype.sum_sigma]
      rfl

omit [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C] in
private theorem inputShiftAt_labelReindex (E : Labels ≃ Fin N) (a : Fin N) (j : Fin 3) (t : ℝ)
    (x : Fin N → InPoint) :
    inputShiftAt a j t x ∘ E = inputShiftAt (E.symm a) j t (x ∘ E) := by
  funext i
  by_cases hi : i = E.symm a
  · subst i
    simp only [Function.comp_apply, inputShiftAt, E.apply_symm_apply, Function.update_self]
  · have he : E i ≠ a := fun h ↦ hi (E.eq_symm_apply.mpr h)
    simp only [Function.comp_apply, inputShiftAt, Function.update_of_ne hi, Function.update_of_ne he]

/-- The ordered test product after the same total-number relabelling as its form jet. -/
def orderedProductValueAt (E : Labels ≃ Fin N) {v : Option C → Interaction} (f : ∀ s, SmoothTest (B s) (v s))
    (x : Fin N → InPoint) : ℂ :=
  orderedProductValue L M k f (x ∘ E)

omit [DecidableEq C] in
theorem measurable_orderedProductValueAt (E : Labels ≃ Fin N) {v : Option C → Interaction}
    (f : ∀ s, SmoothTest (B s) (v s)) :
    Measurable (orderedProductValueAt L M k E f) :=
  (measurable_orderedProductValue L M k f).comp (measurePreserving_inputLabelReindex L M k E).measurable

omit [MeasurableSpace C] [MeasurableSingletonClass C] in
theorem inputDirectionallyDifferentiable_orderedProductValueAt (E : Labels ≃ Fin N) {v : Option C → Interaction}
    (f : ∀ s, SmoothTest (B s) (v s)) (a : Fin N) (j : Fin 3) :
    InputDirectionallyDifferentiable a j (orderedProductValueAt L M k E f) := by
  intro x
  change DifferentiableAt ℝ (fun t ↦ orderedProductValue L M k f (inputShiftAt a j t x ∘ E)) 0
  simp_rw [inputShiftAt_labelReindex L M k E a j]
  exact inputDirectionallyDifferentiable_orderedProductValue L M k f (E.symm a) j (x ∘ E)

omit [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C] in
theorem orderedProductValueAt_fixedPhysicalNumber (E : Labels ≃ Fin N) {v : Option C → Interaction}
    (f : ∀ s, SmoothTest (B s) (v s)) (x : Fin N → InPoint)
    (hx : localExchangePhysicalCount (inputPhysicalTag ∘ x) ≠ k none) :
    orderedProductValueAt L M k E f x = 0 := by
  apply orderedProductValue_fixedPhysicalNumber
  rwa [show localExchangePhysicalCount (inputPhysicalTag ∘ (x ∘ E)) = localExchangePhysicalCount
    (inputPhysicalTag ∘ x) from Equiv.sum_comp E (fun i ↦ if inputPhysicalTag (x i) then 0 else 1)]

set_option maxHeartbeats 1050000 in
theorem orderedProductJetAt_ae_test (E : Labels ≃ Fin N) {v : Option C → Interaction}
    (f : ∀ s, SmoothTest (B s) (v s)) :
    let J := orderedProductJetAt L M k E (fun s ↦ (f s).jet)
    let U := orderedProductValueAt L M k E f
    J.1 =ᵐ[νN] U ∧ ∀ q : Fin N × Fin 3, J.2 q =ᵐ[νN] inputDirectionalDerivative q.1 q.2 U := by
  intro J U
  let P := orderedProductJet L M k (fun s ↦ (f s).jet)
  let hP := measurePreserving_inputLabelReindex L M k E
  have hR := orderedProductJet_ae_test L M k f
  constructor
  · exact (Lp.coeFn_compMeasurePreserving P.1 hP).trans (hP.quasiMeasurePreserving.ae hR.1)
  · intro q
    have h := (Lp.coeFn_compMeasurePreserving (P.2 (E.symm q.1, q.2)) hP).trans
      (hP.quasiMeasurePreserving.ae (hR.2 (E.symm q.1, q.2)))
    change J.2 q =ᵐ[νN] fun x ↦ deriv (fun t ↦
      orderedProductValue L M k f (inputShiftAt q.1 q.2 t x ∘ E)) 0
    simp_rw [inputShiftAt_labelReindex L M k E]
    exact h

/-- The actual ordered form product of any finite family of physical and auxiliary sector
form states is approximated by the independent canonical form tests. -/
theorem exists_orderedProductJetAt_form_sequence (E : Labels ≃ Fin N)
    {v : Option C → Interaction} (u : ∀ s, Jet (B s)) (hu : ∀ s, u s ∈ formDomain (B s) (v s)) :
    ∃ f : ℕ → ∀ s, SmoothTest (B s) (v s),
      Tendsto (fun l ↦ orderedProductJetAt L M k E (fun s ↦ (f l s).jet))
        atTop (𝓝 (orderedProductJetAt L M k E u)) := by
  choose f _ hf using fun s ↦ exists_exchangeFillingSmoothFormSeq (B s) (v s) (hu s)
  exact ⟨fun l s ↦ f s l, ((continuous_orderedProductJetAt L M k E).tendsto u).comp (tendsto_pi_nhds.2 hf)⟩

end Reindex

section ActualGibbsForm

variable {m : ℕ}
local notation "Θ" => Fin (m + 1) → (Fin (m + 1) → InPoint) → ℝ
local notation "Dir" => Fin (m + 1) × Fin 3
local notation "νN" => Measure.pi (fun _ : Fin (m + 1) ↦ inputVolume C L M)
local notation "μN" => Measure.pi (fun _ : Fin (m + 1) ↦ pointVolume C L M)
local notation "Point" => ExchangeFillingManyChartPoint C L M

set_option maxHeartbeats 1800000 in
/-- Simultaneous exchange sends the actual independent Gibbs form product into
the closed output directional form graph, with the exact measured kinetic correction.
The input approximants are actual product form tests of all the occupied sectors. -/
theorem exists_jointIsometry_orderedProduct_outputForm
    (E : Labels ≃ Fin (m + 1)) (F : ExchangeFillingNativeChartFamily C L M)
    (θ : Θ) (hθ : ∀ b, Measurable (θ b)) (hPhysical : ∀ x a u, x a = Sum.inl u → θ a x = 0)
    (_hDiffθ : ∀ (q : Dir) b, InputDirectionallyDifferentiable q.1 q.2 (θ b))
    (Bnd : Dir → ℝ) (_hB : ∀ q, 0 ≤ Bnd q)
    (_hWeight : ∀ q x, F.kineticWeight θ q x ≤ ENNReal.ofReal (Bnd q))
    {v : Option C → Interaction} (u : ∀ s, Jet (B s)) (_hu : ∀ s, u s ∈ formDomain (B s) (v s))
    (A : Set ((Fin (m + 1) → Point) → ℂ))
    (_hA : ∀ f : ∀ s, SmoothTest (B s) (v s), F.jointValue θ (orderedProductValueAt L M k E f) ∈ A) :
    ∃ e : Dir → Lp ℂ 2 μN, (F.jointIsometry θ hθ hPhysical (orderedProductJetAt L M k E u).1, e) ∈
      closure (outputDirectionalJets A) ∧
      ∀ q, ‖e q‖ ^ 2 = ‖(orderedProductJetAt L M k E u).2 q‖ ^ 2 +
        ∫ x, (F.kineticWeight θ q x).toReal * ‖(orderedProductJetAt L M k E u).1 x‖ ^ 2 ∂νN := by
  let J := orderedProductJetAt L M k E u
  obtain ⟨f, hLim⟩ := exists_orderedProductJetAt_form_sequence L M k E u _hu
  let U (l : ℕ) := orderedProductValueAt L M k E (f l)
  let Jl (l : ℕ) := orderedProductJetAt L M k E (fun s ↦ (f l s).jet)
  have hRep (l : ℕ) := orderedProductJetAt_ae_test L M k E (f l)
  have hULp (l : ℕ) : MemLp (U l) 2 νN := (Lp.memLp (Jl l).1).ae_eq (hRep l).1
  have hDLp (l : ℕ) (q : Dir) : MemLp (inputDirectionalDerivative q.1 q.2 (U l)) 2 νN :=
    (Lp.memLp ((Jl l).2 q)).ae_eq ((hRep l).2 q)
  have hLeft : Tendsto (fun l ↦ (hULp l).toLp (U l)) atTop (𝓝 J.1) := by
    refine ((continuous_fst.tendsto J).comp hLim).congr fun l ↦ ?_
    exact Lp.ext ((hRep l).1.trans (hULp l).coeFn_toLp.symm)
  have hRight (q : Dir) : Tendsto (fun l ↦ (hDLp l q).toLp
      (inputDirectionalDerivative q.1 q.2 (U l))) atTop (𝓝 (J.2 q)) := by
    refine ((((continuous_apply q).comp continuous_snd).tendsto J).comp hLim).congr fun l ↦ ?_
    exact Lp.ext (((hRep l).2 q).trans (hDLp l q).coeFn_toLp.symm)
  obtain ⟨e, hGraph, _, hExact⟩ := F.exists_jointIsometry_outputForm θ hθ hPhysical _hDiffθ Bnd _hB _hWeight U
    (fun l ↦ measurable_orderedProductValueAt L M k E (f l))
    (fun l q ↦ inputDirectionallyDifferentiable_orderedProductValueAt L M k E (f l) q.1 q.2) (k none)
    (fun l ↦ orderedProductValueAt_fixedPhysicalNumber L M k E (f l))
    hULp hDLp J.1 J.2 hLeft hRight A (fun l ↦ _hA (f l))
  exact ⟨e, hGraph, hExact⟩

end ActualGibbsForm
end
end ExchangeFillingNativeChartFamily
end BoseEinstein
