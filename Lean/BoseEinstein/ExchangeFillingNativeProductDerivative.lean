import BoseEinstein.ExchangeFillingNativeProductMeasure
import BoseEinstein.ExchangeFillingNativeKineticClosure

/-! Coordinate derivatives of ordered native input tensor products. -/

namespace BoseEinstein

open Filter Set MeasureTheory
open scoped ENNReal Topology
noncomputable section

open private exchangeFillingPhysicalConfiguration exchangeFillingAuxiliaryConfiguration
  from BoseEinstein.ExchangeFillingNativeProductInput
open private exchangeFillingOrderedInputProjection exchangeFillingOrderedInputBranch_eq_pi
  from BoseEinstein.ExchangeFillingNativeProductMeasure

variable (b c : Box)

local notation "Labels" => Fin b.particles ⊕ Fin c.particles
local notation "Point" => Torus b.side ⊕ Torus c.side

private theorem hasDerivAt_update_configurationCoordinate (B : Box) {v : Interaction} (f : SmoothTest B v)
    (X : Configuration B) (i : Fin B.particles) (j : Fin 3) :
    HasDerivAt (fun t ↦ f.toFun (Function.update X i (X i + exchangeTorusShift B.side j t)))
      (coordinateDerivative B f.toFun (i, j) X) 0 := by
  let Y := liftConfiguration B X
  let d : LiftedConfiguration B := Pi.single i (Pi.single j 1)
  let F (Z : LiftedConfiguration B) := f.toFun (projectConfiguration B Z)
  have hPath : HasDerivAt (fun t : ℝ ↦ Y + t • d) d 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add Y)
  have hF : HasFDerivAt F (fderiv ℝ F Y) (Y + (0 : ℝ) • d) := by
    rw [zero_smul, add_zero]
    exact (f.smooth.differentiable (by simp) _).hasFDerivAt
  have hP (t : ℝ) : projectConfiguration B (Y + t • d) =
      Function.update X i (X i + exchangeTorusShift B.side j t) := by
    funext k
    by_cases hk : k = i
    · subst k
      simp only [Function.update_self]
      change localTorusPositionProject B.side (Y i + t • d i) = _
      rw [localTorusPositionProject_add]
      have hY : localTorusPositionProject B.side (Y i) = X i := congrFun (project_liftConfiguration B X) i
      rw [hY]
      simp only [d, Pi.single_eq_same, exchangeTorusShift]
    · rw [Function.update_of_ne hk]
      change localTorusPositionProject B.side (Y k + t • d k) = _
      simp only [d, Pi.single_eq_of_ne hk, smul_zero, add_zero]
      exact congrFun (project_liftConfiguration B X) k
  have h := hF.comp_hasDerivAt 0 hPath
  change HasDerivAt (fun t ↦ f.toFun (projectConfiguration B (Y + t • d))) _ 0 at h
  change HasDerivAt _ ((fderiv ℝ F Y) d) 0
  simpa only [hP] using h

private theorem exchangeFillingInputPhysicalTag_shiftAt (a : Labels) (j : Fin 3) (t : ℝ) (x : Labels → Point) :
    exchangeFillingInputPhysicalTag ∘ exchangeFillingInputShiftAt a j t x =
      exchangeFillingInputPhysicalTag ∘ x := by
  funext i
  by_cases hi : i = a
  · subst i
    cases hx : x a <;> simp [exchangeFillingInputShiftAt, exchangeFillingInputPhysicalTag, hx]
  · simp [exchangeFillingInputShiftAt, hi]

private theorem exchangeFillingInputShiftAt_mem_orderedInputBranch
    (a : Labels) (j : Fin 3) (t : ℝ) (x : Labels → Point) :
    exchangeFillingInputShiftAt a j t x ∈ exchangeFillingOrderedInputBranch b c ↔
      x ∈ exchangeFillingOrderedInputBranch b c := by
  have hTag := exchangeFillingInputPhysicalTag_shiftAt b c a j t x
  simp only [exchangeFillingOrderedInputBranch, mem_ofPred_eq, ← Function.comp_apply (f := exchangeFillingInputPhysicalTag), hTag]

private theorem exchangeFillingNativeProductValue_eq_extend (f : Configuration b → ℂ) (g : Configuration c → ℂ) :
    exchangeFillingNativeProductValue b c f g = exchangeFillingOrderedInputExtend b c (fun z ↦ f z.1 * g z.2) := by
  funext x
  by_cases hx : x ∈ exchangeFillingOrderedInputBranch b c <;>
    simp [exchangeFillingNativeProductValue, exchangeFillingOrderedInputExtend,
      exchangeFillingOrderedInputProjection, hx]

/-- Differentiating a physical coordinate of the native ordered product
is the extension of the physical derivative times the auxiliary wave. -/
theorem exchangeFillingInputDirectionalDerivative_nativeProduct_left {v w : Interaction}
    (f : SmoothTest b v) (g : SmoothTest c w) (a : Fin b.particles) (j : Fin 3) :
    exchangeFillingInputDirectionalDerivative (Sum.inl a : Labels) j
      (exchangeFillingNativeProductValue b c f.toFun g.toFun) = exchangeFillingOrderedInputExtend b c
        (fun z ↦ coordinateDerivative b f.toFun (a, j) z.1 * g.toFun z.2) := by
  funext x
  let X := exchangeFillingPhysicalConfiguration b c x
  let Y := exchangeFillingAuxiliaryConfiguration b c x
  let z (t : ℝ) := exchangeFillingInputShiftAt (Sum.inl a : Labels) j t x
  by_cases hx : x ∈ exchangeFillingOrderedInputBranch b c
  · have hMem (t : ℝ) : z t ∈ exchangeFillingOrderedInputBranch b c :=
      (exchangeFillingInputShiftAt_mem_orderedInputBranch b c _ j t x).2 hx
    have ha : x (.inl a) ∈ range (Sum.inl : Torus b.side → Point) := by
      rw [exchangeFillingOrderedInputBranch_eq_pi, mem_univ_pi] at hx
      exact hx (.inl a)
    obtain ⟨u, hu⟩ := ha
    have hX (t : ℝ) : exchangeFillingPhysicalConfiguration b c (z t) =
        Function.update X a (X a + exchangeTorusShift b.side j t) := by
      funext i
      by_cases hi : i = a
      · subst i
        simp [z, exchangeFillingInputShiftAt, exchangeFillingPhysicalConfiguration, X, ← hu]
      · have hi' : (Sum.inl i : Labels) ≠ Sum.inl a := fun h ↦ hi (Sum.inl_injective h)
        simp [z, exchangeFillingInputShiftAt, exchangeFillingPhysicalConfiguration, X, hi, hi']
    have hY (t : ℝ) : exchangeFillingAuxiliaryConfiguration b c (z t) = Y := by
      funext i
      simp [z, exchangeFillingInputShiftAt, exchangeFillingAuxiliaryConfiguration, Y]
    have hEq : (fun t ↦ exchangeFillingNativeProductValue b c f.toFun g.toFun (z t)) =
        fun t ↦ f.toFun (Function.update X a (X a + exchangeTorusShift b.side j t)) * g.toFun Y := by
      funext t
      simp only [exchangeFillingNativeProductValue, ite_eq_left (hMem t), hX, hY]
    change deriv (fun t ↦ exchangeFillingNativeProductValue b c f.toFun g.toFun (z t)) 0 = _
    rw [hEq, ((hasDerivAt_update_configurationCoordinate b f X a j).mul_const (g.toFun Y)).deriv]
    simp [exchangeFillingOrderedInputExtend, exchangeFillingOrderedInputProjection, X, Y, hx]
  · have hEq : (fun t ↦ exchangeFillingNativeProductValue b c f.toFun g.toFun (z t)) = fun _ ↦ 0 := by
      funext t
      have ht : z t ∉ exchangeFillingOrderedInputBranch b c :=
        hx ∘ (exchangeFillingInputShiftAt_mem_orderedInputBranch b c _ j t x).1
      simp [exchangeFillingNativeProductValue, ht]
    change deriv (fun t ↦ exchangeFillingNativeProductValue b c f.toFun g.toFun (z t)) 0 = _
    rw [hEq, deriv_const]
    simp [exchangeFillingOrderedInputExtend, hx]

/-- The auxiliary coordinate differentiates its own factor on the
actual ordered native product branch. -/
theorem exchangeFillingInputDirectionalDerivative_nativeProduct_right {v w : Interaction}
    (f : SmoothTest b v) (g : SmoothTest c w) (a : Fin c.particles) (j : Fin 3) :
    exchangeFillingInputDirectionalDerivative (Sum.inr a : Labels) j
      (exchangeFillingNativeProductValue b c f.toFun g.toFun) = exchangeFillingOrderedInputExtend b c
        (fun z ↦ f.toFun z.1 * coordinateDerivative c g.toFun (a, j) z.2) := by
  funext x
  let X := exchangeFillingPhysicalConfiguration b c x
  let Y := exchangeFillingAuxiliaryConfiguration b c x
  let z (t : ℝ) := exchangeFillingInputShiftAt (Sum.inr a : Labels) j t x
  by_cases hx : x ∈ exchangeFillingOrderedInputBranch b c
  · have hMem (t : ℝ) : z t ∈ exchangeFillingOrderedInputBranch b c :=
      (exchangeFillingInputShiftAt_mem_orderedInputBranch b c _ j t x).2 hx
    have ha : x (.inr a) ∈ range (Sum.inr : Torus c.side → Point) := by
      rw [exchangeFillingOrderedInputBranch_eq_pi, mem_univ_pi] at hx
      exact hx (.inr a)
    obtain ⟨u, hu⟩ := ha
    have hY (t : ℝ) : exchangeFillingAuxiliaryConfiguration b c (z t) =
        Function.update Y a (Y a + exchangeTorusShift c.side j t) := by
      funext i
      by_cases hi : i = a
      · subst i
        simp [z, exchangeFillingInputShiftAt, exchangeFillingAuxiliaryConfiguration, Y, ← hu]
      · have hi' : (Sum.inr i : Labels) ≠ Sum.inr a := fun h ↦ hi (Sum.inr_injective h)
        simp [z, exchangeFillingInputShiftAt, exchangeFillingAuxiliaryConfiguration, Y, hi, hi']
    have hX (t : ℝ) : exchangeFillingPhysicalConfiguration b c (z t) = X := by
      funext i
      simp [z, exchangeFillingInputShiftAt, exchangeFillingPhysicalConfiguration, X]
    have hEq : (fun t ↦ exchangeFillingNativeProductValue b c f.toFun g.toFun (z t)) =
        fun t ↦ f.toFun X * g.toFun (Function.update Y a (Y a + exchangeTorusShift c.side j t)) := by
      funext t
      simp only [exchangeFillingNativeProductValue, ite_eq_left (hMem t), hX, hY]
    change deriv (fun t ↦ exchangeFillingNativeProductValue b c f.toFun g.toFun (z t)) 0 = _
    rw [hEq, ((hasDerivAt_update_configurationCoordinate c g Y a j).const_mul (f.toFun X)).deriv]
    simp [exchangeFillingOrderedInputExtend, exchangeFillingOrderedInputProjection, X, Y, hx]
  · have hEq : (fun t ↦ exchangeFillingNativeProductValue b c f.toFun g.toFun (z t)) = fun _ ↦ 0 := by
      funext t
      have ht : z t ∉ exchangeFillingOrderedInputBranch b c :=
        hx ∘ (exchangeFillingInputShiftAt_mem_orderedInputBranch b c _ j t x).1
      simp [exchangeFillingNativeProductValue, ht]
    change deriv (fun t ↦ exchangeFillingNativeProductValue b c f.toFun g.toFun (z t)) 0 = _
    rw [hEq, deriv_const]
    simp [exchangeFillingOrderedInputExtend, hx]

local notation "nativeVolume" => Measure.pi fun _ : Labels ↦ localExchangeSumVolume b.side c.side
local notation "productVolume" => Measure.prod (volume : Measure (Configuration b)) (volume : Measure (Configuration c))

/-- Extend the product wave and each product-graph derivative by zero
to the ordered native branch. -/
def exchangeFillingOrderedInputJet
    (u : Lp ℂ 2 productVolume × (Direction b ⊕ Direction c → Lp ℂ 2 productVolume)) :
    Lp ℂ 2 nativeVolume × (Labels × Fin 3 → Lp ℂ 2 nativeVolume) :=
  (exchangeFillingOrderedInputIsometry b c u.1, fun q ↦
    exchangeFillingOrderedInputIsometry b c (u.2 (Sum.elim (fun i ↦ .inl (i, q.2)) (fun j ↦ .inr (j, q.2)) q.1)))

/-- Both the original ordered wave and its native directional data
depend continuously on the actual Cartesian product jet. -/
theorem continuous_exchangeFillingOrderedInputJet : Continuous (exchangeFillingOrderedInputJet b c) := by
  apply Continuous.prodMk
  · exact (exchangeFillingOrderedInputIsometry b c).continuous.comp continuous_fst
  · apply continuous_pi
    intro ⟨a, j⟩
    cases a with
    | inl i =>
      exact (exchangeFillingOrderedInputIsometry b c).continuous.comp
        ((continuous_apply (Sum.inl (i, j) : Direction b ⊕ Direction c)).comp continuous_snd)
    | inr i =>
      exact (exchangeFillingOrderedInputIsometry b c).continuous.comp
        ((continuous_apply (Sum.inr (i, j) : Direction b ⊕ Direction c)).comp continuous_snd)

private theorem cutProductL2_ae_with_reps
    (u : ConfigurationL2 b) (v : ConfigurationL2 c) {f : Configuration b → ℂ} {g : Configuration c → ℂ}
    (hf : u =ᵐ[volume] f) (hg : v =ᵐ[volume] g) :
    cutProductL2 u v =ᵐ[productVolume] fun z ↦ f z.1 * g z.2 := by
  filter_upwards [cutProductL2_ae u v, Measure.quasiMeasurePreserving_fst.ae hf,
    Measure.quasiMeasurePreserving_snd.ae hg] with z hz h₁ h₂
  exact hz.trans (congrArg₂ (· * ·) h₁ h₂)

set_option maxHeartbeats 1400000 in
/-- On smooth core products the ordered graph extension is exactly the
wave and the derivatives used by the native kinetic balance. -/
theorem exchangeFillingOrderedInputJet_smooth {v w : Interaction}
    (f : SmoothTest b v) (g : SmoothTest c w) (o : Torus b.side) (p : Torus c.side) :
    let U := exchangeFillingNativeProductValue b c f.toFun g.toFun
    let hU := memLp_exchangeFillingInputSmooth o p (exchangeFillingNativeProductValue_smooth b c o p f g)
    exchangeFillingOrderedInputJet b c (exchangeFillingProductJet b c f.jet g.jet) =
      (hU.1.toLp U, fun q : Labels × Fin 3 ↦
        (hU.2 q.1 q.2).toLp (exchangeFillingInputDirectionalDerivative q.1 q.2 U)) := by
  intro U hU
  apply Prod.ext
  · have h := exchangeFillingOrderedInputIsometry_ae b c (cutProductL2 f.jet.1 g.jet.1)
      (cutProductL2_ae_with_reps b c f.jet.1 g.jet.1 f.memLp.coeFn_toLp g.memLp.coeFn_toLp)
    apply Lp.ext
    exact h.trans (by rw [← exchangeFillingNativeProductValue_eq_extend]; exact hU.1.coeFn_toLp.symm)
  · funext q
    obtain ⟨q, j⟩ := q
    cases q with
    | inl i =>
      have h := exchangeFillingOrderedInputIsometry_ae b c (cutProductL2 (f.jet.2 (i, j)) g.jet.1)
        (cutProductL2_ae_with_reps b c (f.jet.2 (i, j)) g.jet.1
          (f.partial_memLp (i, j)).coeFn_toLp g.memLp.coeFn_toLp)
      apply Lp.ext
      exact h.trans (by
        rw [← exchangeFillingInputDirectionalDerivative_nativeProduct_left]
        exact (hU.2 (.inl i) j).coeFn_toLp.symm)
    | inr i =>
      have h := exchangeFillingOrderedInputIsometry_ae b c (cutProductL2 f.jet.1 (g.jet.2 (i, j)))
        (cutProductL2_ae_with_reps b c f.jet.1 (g.jet.2 (i, j))
          f.memLp.coeFn_toLp (g.partial_memLp (i, j)).coeFn_toLp)
      apply Lp.ext
      exact h.trans (by
        rw [← exchangeFillingInputDirectionalDerivative_nativeProduct_right]
        exact (hU.2 (.inr i) j).coeFn_toLp.symm)

end
end BoseEinstein
