import BoseEinstein.ExchangeFillingNativeOneLabelExterior

/-! The native exchange on a physical torus with independently tagged auxiliary tori. -/

namespace BoseEinstein

open Filter Set
open scoped BigOperators Topology
noncomputable section

open private exchangeFilling_scalarKinetic from BoseEinstein.ExchangeFillingNativeOneLabelKinetic
open private exchangeFillingZone_eq_zero_of_outside exchangeFillingZone_eventually_outside
  exchangeFillingZone_notMem_of_outside from BoseEinstein.ExchangeFillingNativeOneLabelExterior

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- A physical point, or an auxiliary point with its torus and discard tag.
The side length of the auxiliary tori is common, while their positions are independent. -/
abbrev ExchangeFillingManyChartPoint (C : Type*) (L M : SideLength) :=
  Torus L ⊕ (C × Bool × Torus M)

/-- A collection of independent auxiliary charts with disjoint physical chart cells. -/
structure ExchangeFillingNativeChartFamily (C : Type*) (L M : SideLength) where
  H : C → ℝ
  margin : C → ℝ
  physicalOrigin : C → Torus L
  auxiliaryOrigin : C → Torus M
  angle : C → (Fin 3 → ℝ) → ℝ
  physicalFits : ∀ c, H c ≤ L.val
  auxiliaryFits : ∀ c, H c ≤ M.val
  margin_pos : ∀ c, 0 < margin c
  smooth_angle : ∀ c, ContDiff ℝ smoothOrder (angle c)
  support_angle : ∀ c, Function.support (angle c) ⊆ localExchangeInset (H c) (margin c)
  physicalDisjoint : Pairwise (fun c d ↦
    Disjoint (localExchangeCell L (physicalOrigin c) (H c))
      (localExchangeCell L (physicalOrigin d) (H d)))

namespace ExchangeFillingNativeChartFamily

variable {C ι : Type*} [Fintype C] [DecidableEq C] [DecidableEq ι]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M)

local notation "Point" => ExchangeFillingManyChartPoint C L M

/-- A physical position is encoded as false. -/
def physicalTag : Point → Bool := Sum.elim (fun _ ↦ false) (fun _ ↦ true)

/-- Translate one Cartesian component without changing the species or discard tag. -/
def shiftPoint (j : Fin 3) (t : ℝ) : Point → Point
  | .inl x => .inl (x + exchangeTorusShift L j t)
  | .inr (c, d, x) => .inr (c, d, x + exchangeTorusShift M j t)

/-- The actual periodic derivative of one label. -/
def directionalDerivative (a : ι) (j : Fin 3) (U : (ι → Point) → ℂ) (x : ι → Point) : ℂ :=
  deriv (fun t ↦ U (Function.update x a (shiftPoint j t (x a)))) 0

/-- The contribution of one chart to the change of a wave upon rotating one label. -/
def increment (c : C) (a : ι) (U : (ι → Point) → ℂ) (x : ι → Point) : ℂ :=
  match x a with
  | .inl y =>
    let φ := localExchangeAngle L (F.physicalOrigin c) (F.angle c) y
    ((Real.cos φ - 1 : ℝ) : ℂ) * U x + (Real.sin φ : ℂ) *
      U (Function.update x a (.inr (c, false,
        localExchangeTransport L M (F.physicalOrigin c) (F.auxiliaryOrigin c) y)))
  | .inr (d, false, y) =>
    if d = c then
      let φ := localExchangeAngle M (F.auxiliaryOrigin c) (F.angle c) y
      ((Real.cos φ - 1 : ℝ) : ℂ) * U x - (Real.sin φ : ℂ) *
        U (Function.update x a (.inl
          (localExchangeTransport M L (F.auxiliaryOrigin c) (F.physicalOrigin c) y)))
    else 0
  | .inr (_, true, _) => 0

/-- Rotate one label by the disjoint physical charts, all on their own auxiliary species. -/
def rotateLabel (a : ι) (U : (ι → Point) → ℂ) (x : ι → Point) : ℂ :=
  U x + ∑ c, F.increment c a U x

/-- Rotate the complete labelled wave. -/
def rotate (order : List ι) (U : (ι → Point) → ℂ) : (ι → Point) → ℂ :=
  order.foldr F.rotateLabel U

/-- The physical and retained auxiliary positions over one common chart coordinate. -/
def chartPoint (c : C) (b : Bool) (z : Fin 3 → ℝ) : Point :=
  if b then .inr (c, false, localExchangeProject M (F.auxiliaryOrigin c) z)
  else .inl (localExchangeProject L (F.physicalOrigin c) z)

omit [Fintype C] [DecidableEq C] in
private theorem chartPoint_shift (c : C) (b : Bool) (z : Fin 3 → ℝ) (j : Fin 3) (t : ℝ) :
    shiftPoint j t (F.chartPoint c b z) = F.chartPoint c b (z + t • (Pi.single j 1 : Fin 3 → ℝ)) := by
  cases b <;> simp [chartPoint, shiftPoint, localExchangeProject, exchangeTorusShift,
    localTorusPositionProject_add, add_right_comm]

omit [Fintype C] in
private theorem increment_eq_zero_physical (c : C) (a : ι) (U : (ι → Point) → ℂ)
    (x : ι → Point) {y : Torus L} (hx : x a = .inl y)
    (hy : y ∉ localExchangeProject L (F.physicalOrigin c) '' localExchangeInset (F.H c) (F.margin c)) :
    F.increment c a U x = 0 := by
  have hAngle := exchangeFillingZone_eq_zero_of_outside L (F.physicalOrigin c) (F.support_angle c) hy
  simp only [increment, hx, hAngle, Real.cos_zero, sub_self, Complex.ofReal_zero, zero_mul,
    Real.sin_zero, add_zero]

omit [Fintype C] in
private theorem increment_eq_zero_auxiliary (c : C) (a : ι) (U : (ι → Point) → ℂ)
    (x : ι → Point) {y : Torus M} (hx : x a = .inr (c, false, y))
    (hy : y ∉ localExchangeProject M (F.auxiliaryOrigin c) '' localExchangeInset (F.H c) (F.margin c)) :
    F.increment c a U x = 0 := by
  have hAngle := exchangeFillingZone_eq_zero_of_outside M (F.auxiliaryOrigin c) (F.support_angle c) hy
  simp only [increment, hx, hAngle, Real.cos_zero, sub_self, Complex.ofReal_zero,
    zero_mul, Real.sin_zero]
  simp

private theorem rotateLabel_apply_physical_chart (c : C) (a : ι) (U : (ι → Point) → ℂ)
    (x : ι → Point) {z : Fin 3 → ℝ} (hz : z ∈ localHalfOpenCube 0 (F.H c)) :
    F.rotateLabel a U (Function.update x a (F.chartPoint c false z)) =
      (Real.cos (F.angle c z) : ℂ) * U (Function.update x a (F.chartPoint c false z)) +
      (Real.sin (F.angle c z) : ℂ) * U (Function.update x a (F.chartPoint c true z)) := by
  let P := Function.update x a (F.chartPoint c false z)
  have hP : P a = Sum.inl (localExchangeProject L (F.physicalOrigin c) z) := Function.update_self _ _ _
  have hMem : localExchangeProject L (F.physicalOrigin c) z ∈
      localExchangeCell L (F.physicalOrigin c) (F.H c) := by
    change localExchangeLift L (F.physicalOrigin c) (localExchangeProject L (F.physicalOrigin c) z) ∈
      localHalfOpenCube 0 (F.H c)
    rwa [localExchangeLift_project L _ z (localExchange_cube_subset (F.physicalFits c) hz)]
  have hSum : (∑ d, F.increment d a U P) = F.increment c a U P := by
    rw [Finset.sum_eq_single c]
    · intro d _ hdc
      have hOut := Set.disjoint_left.mp (F.physicalDisjoint hdc.symm) hMem
      exact F.increment_eq_zero_physical d a U P hP (exchangeFillingZone_notMem_of_outside L
        (F.physicalOrigin d) (F.physicalFits d) (F.margin_pos d) hOut)
    · simp
  have hAngle : localExchangeAngle L (F.physicalOrigin c) (F.angle c)
      (localExchangeProject L (F.physicalOrigin c) z) = F.angle c z := by
    simp only [localExchangeAngle, Function.comp_apply,
      localExchangeLift_project L _ z (localExchange_cube_subset (F.physicalFits c) hz)]
  change U P + (∑ d, F.increment d a U P) = _
  rw [hSum, increment, hP]
  simp only [hAngle, localExchangeTransport_project L M _ _
    (localExchange_cube_subset (F.physicalFits c) hz), P, chartPoint, Bool.false_eq_true, ite_false,
    ite_true, Function.update_idem,
    Complex.ofReal_sub, Complex.ofReal_one]
  ring

private theorem rotateLabel_apply_auxiliary_chart (c : C) (a : ι) (U : (ι → Point) → ℂ)
    (x : ι → Point) {z : Fin 3 → ℝ} (hz : z ∈ localHalfOpenCube 0 (F.H c)) :
    F.rotateLabel a U (Function.update x a (F.chartPoint c true z)) =
      -(Real.sin (F.angle c z) : ℂ) * U (Function.update x a (F.chartPoint c false z)) +
      (Real.cos (F.angle c z) : ℂ) * U (Function.update x a (F.chartPoint c true z)) := by
  let Q := Function.update x a (F.chartPoint c true z)
  have hQ : Q a = Sum.inr (c, false, localExchangeProject M (F.auxiliaryOrigin c) z) :=
    Function.update_self _ _ _
  have hSum : (∑ d, F.increment d a U Q) = F.increment c a U Q := by
    rw [Finset.sum_eq_single c]
    · intro d _ hdc
      simp [increment, hQ, hdc.symm]
    · simp
  have hAngle : localExchangeAngle M (F.auxiliaryOrigin c) (F.angle c)
      (localExchangeProject M (F.auxiliaryOrigin c) z) = F.angle c z := by
    simp only [localExchangeAngle, Function.comp_apply,
      localExchangeLift_project M _ z (localExchange_cube_subset (F.auxiliaryFits c) hz)]
  change U Q + (∑ d, F.increment d a U Q) = _
  rw [hSum, increment, hQ]
  simp only [ite_true, hAngle,
    localExchangeTransport_project M L _ _ (localExchange_cube_subset (F.auxiliaryFits c) hz),
    Q, chartPoint, Bool.false_eq_true, ite_false, ite_true, Function.update_idem,
    Complex.ofReal_sub, Complex.ofReal_one]
  ring

omit [Fintype C] [DecidableEq C] in
private theorem oneLabel_pure [Fintype ι] (U : (ι → Point) → ℂ) (n : ℕ)
    (hNum : ∀ x, localExchangePhysicalCount (physicalTag ∘ x) ≠ n → U x = 0)
    (a : ι) (x : ι → Point) :
    (∀ y, U (Function.update x a (.inl y)) = 0) ∨
      (∀ y, U (Function.update x a (.inr y)) = 0) := by
  let s := Function.update (physicalTag ∘ x) a false
  have hL (y : Torus L) : physicalTag ∘ Function.update x a (.inl y) = s := by
    funext i
    by_cases hi : i = a
    · subst i
      simp [s, physicalTag]
    · simp [s, hi, Function.comp_apply]
  have hM (y : C × Bool × Torus M) : physicalTag ∘ Function.update x a (.inr y) =
      localExchangeFlip a s := by
    funext i
    by_cases hi : i = a
    · subst i
      simp [s, physicalTag]
    · rw [localExchangeFlip_apply_of_ne a s hi]
      simp [s, hi, Function.comp_apply]
  by_cases h : localExchangePhysicalCount s = n
  · right
    intro y
    apply hNum
    rw [hM y, ← h]
    exact localExchangePhysicalCount_flip_ne a s
  · left
    intro y
    apply hNum
    rwa [hL y]

set_option maxHeartbeats 1100000 in
/-- For the actual multichart rotation of one label, the physical and retained
auxiliary components over each chart have the exact directional kinetic correction.
Fixed total physical number eliminates the two-component interference. -/
theorem directionalKinetic_on_chart [Fintype ι] (c : C) (a : ι) (j : Fin 3)
    (U : (ι → Point) → ℂ)
    (hU : ∀ x, DifferentiableAt ℝ (fun t ↦ U (Function.update x a (shiftPoint j t (x a)))) 0)
    (n : ℕ) (hNum : ∀ x, localExchangePhysicalCount (physicalTag ∘ x) ≠ n → U x = 0)
    (x : ι → Point) (z : Fin 3 → ℝ) (hz : ∀ k, z k ∈ Ioo 0 (F.H c)) :
    let P := Function.update x a (F.chartPoint c false z)
    let Q := Function.update x a (F.chartPoint c true z)
    ‖directionalDerivative a j (F.rotateLabel a U) P‖ ^ 2 +
        ‖directionalDerivative a j (F.rotateLabel a U) Q‖ ^ 2 =
      ‖directionalDerivative a j U P‖ ^ 2 + ‖directionalDerivative a j U Q‖ ^ 2 +
        fderiv ℝ (F.angle c) z (Pi.single j 1) ^ 2 * (‖U P‖ ^ 2 + ‖U Q‖ ^ 2) := by
  let zt (t : ℝ) := z + t • (Pi.single j 1 : Fin 3 → ℝ)
  let Y (b : Bool) (t : ℝ) := Function.update x a (F.chartPoint c b (zt t))
  let A (t : ℝ) := U (Y false t)
  let B (t : ℝ) := U (Y true t)
  have hPath (b : Bool) (t : ℝ) :
      Function.update (Y b 0) a (shiftPoint j t (Y b 0 a)) = Y b t := by
    simp [Y, zt, F.chartPoint_shift]
  have hNear : ∀ᶠ t in 𝓝 0, zt t ∈ localHalfOpenCube 0 (F.H c) := by
    have hI (k : Fin 3) : ∀ᶠ t in 𝓝 0, zt t k ∈ Ioo 0 (F.H c) := by
      have hFun : Continuous (fun t ↦ zt t k) :=
        (continuous_apply k).comp (continuous_const.add (continuous_id.smul continuous_const))
      exact hFun.continuousAt (by simpa [zt] using Ioo_mem_nhds (hz k).1 (hz k).2)
    filter_upwards [eventually_all.2 hI] with t ht
    exact fun k _ ↦ ⟨(ht k).1.le, by simpa only [Pi.zero_apply, zero_add] using (ht k).2⟩
  have hP : (fun t ↦ F.rotateLabel a U (Y false t)) =ᶠ[𝓝 0]
      (fun t ↦ (Real.cos (F.angle c (zt t)) : ℂ) * A t + (Real.sin (F.angle c (zt t)) : ℂ) * B t) := by
    filter_upwards [hNear] with t ht
    exact F.rotateLabel_apply_physical_chart c a U x ht
  have hQ : (fun t ↦ F.rotateLabel a U (Y true t)) =ᶠ[𝓝 0]
      (fun t ↦ -(Real.sin (F.angle c (zt t)) : ℂ) * A t + (Real.cos (F.angle c (zt t)) : ℂ) * B t) := by
    filter_upwards [hNear] with t ht
    exact F.rotateLabel_apply_auxiliary_chart c a U x ht
  have hg : HasDerivAt (fun t ↦ F.angle c (zt t)) (fderiv ℝ (F.angle c) z (Pi.single j 1)) 0 := by
    have hZ : HasDerivAt zt (Pi.single j 1) 0 := by
      simpa only [zt, one_smul] using
        (((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single j (1 : ℝ))).const_add z)
    have hφ : HasFDerivAt (F.angle c) (fderiv ℝ (F.angle c) z) (zt 0) := by
      simpa only [zt, zero_smul, add_zero] using ((F.smooth_angle c).differentiable (by simp) z).hasFDerivAt
    exact hφ.comp_hasDerivAt 0 hZ
  have hDeriv (b : Bool) : HasDerivAt (fun t ↦ U (Y b t)) (directionalDerivative a j U (Y b 0)) 0 := by
    simpa only [directionalDerivative, hPath] using (hU (Y b 0)).hasDerivAt
  have hPure : (∀ t, A t = 0) ∨ (∀ t, B t = 0) :=
    (oneLabel_pure U n hNum a x).imp (fun h t ↦ h _) (fun h t ↦ h _)
  have hK := exchangeFilling_scalarKinetic hg (hDeriv false) (hDeriv true) hPure
  rw [← hP.deriv_eq, ← hQ.deriv_eq] at hK
  have hD (b : Bool) : directionalDerivative a j (F.rotateLabel a U) (Y b 0) =
      deriv (fun t ↦ F.rotateLabel a U (Y b t)) 0 := by simp only [directionalDerivative, hPath]
  rw [← hD false, ← hD true] at hK
  simpa only [A, B, Y, zt, zero_smul, add_zero] using hK

private theorem rotateLabel_apply_physical_exterior (a : ι) (U : (ι → Point) → ℂ)
    (x : ι → Point) {y : Torus L} (hx : x a = .inl y)
    (hy : ∀ c, y ∉ localExchangeProject L (F.physicalOrigin c) '' localExchangeInset (F.H c) (F.margin c)) :
    F.rotateLabel a U x = U x := by
  have hZero (c : C) : F.increment c a U x = 0 := F.increment_eq_zero_physical c a U x hx (hy c)
  simp [rotateLabel, hZero]

private theorem rotateLabel_apply_auxiliary_exterior (c : C) (a : ι) (U : (ι → Point) → ℂ)
    (x : ι → Point) {y : Torus M} (hx : x a = .inr (c, false, y))
    (hy : y ∉ localExchangeProject M (F.auxiliaryOrigin c) '' localExchangeInset (F.H c) (F.margin c)) :
    F.rotateLabel a U x = U x := by
  have hZero (d : C) : F.increment d a U x = 0 := by
    by_cases h : c = d
    · subst d
      exact F.increment_eq_zero_auxiliary c a U x hx hy
    · simp [increment, hx, h]
  simp [rotateLabel, hZero]

private theorem rotateLabel_apply_discarded (c : C) (a : ι) (U : (ι → Point) → ℂ)
    (x : ι → Point) {y : Torus M} (hx : x a = .inr (c, true, y)) :
    F.rotateLabel a U x = U x := by
  simp [rotateLabel, increment, hx]

/-- Away from all physical charts, the actual multichart rotation does not change the
physical directional derivative. The margins give a neighborhood of identity. -/
theorem directionalDerivative_eq_physical_exterior (a : ι) (j : Fin 3) (U : (ι → Point) → ℂ)
    (x : ι → Point) {y : Torus L}
    (hy : ∀ c, y ∉ localExchangeCell L (F.physicalOrigin c) (F.H c)) :
    directionalDerivative a j (F.rotateLabel a U) (Function.update x a (.inl y)) =
      directionalDerivative a j U (Function.update x a (.inl y)) := by
  have hOutside (c : C) := exchangeFillingZone_eventually_outside L (F.physicalOrigin c)
    (exchangeFillingZone_notMem_of_outside L (F.physicalOrigin c) (F.physicalFits c) (F.margin_pos c)
      (hy c)) j
  unfold directionalDerivative
  apply EventuallyEq.deriv_eq
  filter_upwards [eventually_all.2 hOutside] with t ht
  simpa only [Function.update_self, shiftPoint, Function.update_idem] using
    F.rotateLabel_apply_physical_exterior a U
      (Function.update x a (.inl (y + exchangeTorusShift L j t))) (Function.update_self _ _ _) ht

/-- The retained auxiliary derivative is unchanged outside its own chart. -/
theorem directionalDerivative_eq_auxiliary_exterior (c : C) (a : ι) (j : Fin 3) (U : (ι → Point) → ℂ)
    (x : ι → Point) {y : Torus M}
    (hy : y ∉ localExchangeCell M (F.auxiliaryOrigin c) (F.H c)) :
    directionalDerivative a j (F.rotateLabel a U) (Function.update x a (.inr (c, false, y))) =
      directionalDerivative a j U (Function.update x a (.inr (c, false, y))) := by
  have hOutside := exchangeFillingZone_eventually_outside M (F.auxiliaryOrigin c)
    (exchangeFillingZone_notMem_of_outside M (F.auxiliaryOrigin c) (F.auxiliaryFits c) (F.margin_pos c)
      hy) j
  unfold directionalDerivative
  apply EventuallyEq.deriv_eq
  filter_upwards [hOutside] with t ht
  simpa only [Function.update_self, shiftPoint, Function.update_idem] using
    F.rotateLabel_apply_auxiliary_exterior c a U
      (Function.update x a (.inr (c, false, y + exchangeTorusShift M j t))) (Function.update_self _ _ _) ht

/-- The discarded derivative is unchanged everywhere on its original auxiliary torus. -/
theorem directionalDerivative_eq_discarded (c : C) (a : ι) (j : Fin 3) (U : (ι → Point) → ℂ)
    (x : ι → Point) (y : Torus M) :
    directionalDerivative a j (F.rotateLabel a U) (Function.update x a (.inr (c, true, y))) =
      directionalDerivative a j U (Function.update x a (.inr (c, true, y))) := by
  unfold directionalDerivative
  apply congrArg (fun f : ℝ → ℂ ↦ deriv f 0)
  funext t
  simpa only [Function.update_self, shiftPoint, Function.update_idem] using
    F.rotateLabel_apply_discarded c a U
      (Function.update x a (.inr (c, true, y + exchangeTorusShift M j t))) (Function.update_self _ _ _)

end ExchangeFillingNativeChartFamily
end
end BoseEinstein
