import BoseEinstein.Thermodynamic

/-!
# Periodic cube and interacting energy forms

The torus coordinates and the hard-core Dirichlet form use the same
construction as OpenAI's HardSphere development in openai/math, family 267.
The bounded-potential case adds the periodized pair energy of Section 1.
-/

namespace BoseEinstein

open MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

instance (L : SideLength) : Fact (0 < L.val) := ⟨L.property⟩

abbrev Torus (L : SideLength) := Fin 3 → AddCircle L.val
abbrev Configuration (b : Box) := Fin b.particles → Torus b.side
abbrev LiftedConfiguration (b : Box) := Fin b.particles → Fin 3 → ℝ
abbrev Direction (b : Box) := Fin b.particles × Fin 3
abbrev Position := EuclideanSpace ℝ (Fin 3)

/-- The distance induced by the Euclidean metric under the cubic quotient. -/
def torusDistance (L : SideLength) (x y : Torus L) : ℝ :=
  Real.sqrt (∑ j : Fin 3, dist (x j) (y j) ^ 2)

theorem continuous_torusDistance (L : SideLength) :
    Continuous (fun z : Torus L × Torus L ↦ torusDistance L z.1 z.2) := by
  unfold torusDistance
  fun_prop

def hardSphereDomain (b : Box) (a : ℝ) : Set (Configuration b) :=
  ⋂ i : Fin b.particles, ⋂ j : Fin b.particles,
    if i < j then
      (fun X : Configuration b ↦ torusDistance b.side (X i) (X j)) ⁻¹' Set.Ioi a
    else Set.univ

theorem mem_hardSphereDomain (b : Box) (a : ℝ) (X : Configuration b) :
    X ∈ hardSphereDomain b a ↔
      ∀ i j : Fin b.particles, i < j → a < torusDistance b.side (X i) (X j) := by
  simp only [hardSphereDomain, Set.mem_iInter]
  constructor
  · intro h i j hij
    simpa [hij] using h i j
  · intro h i j
    by_cases hij : i < j
    · simpa [hij] using h i j hij
    · simp [hij]

theorem isOpen_hardSphereDomain (b : Box) (a : ℝ) : IsOpen (hardSphereDomain b a) := by
  unfold hardSphereDomain
  refine isOpen_iInter_of_finite (fun i ↦ isOpen_iInter_of_finite (fun j ↦ ?_))
  by_cases hij : i < j
  · rw [ite_eq_left hij]
    have hpair : Continuous (fun X : Configuration b ↦ (X i, X j)) :=
      (continuous_apply i).prodMk (continuous_apply j)
    exact isOpen_Ioi.preimage ((continuous_torusDistance b.side).comp hpair)
  · rw [ite_eq_right hij]
    exact isOpen_univ

/-- A bounded repulsive potential with the hypotheses of Theorem 1. -/
structure BoundedRepulsion where
  value : Position → ℝ
  measurable : Measurable value
  nonnegative : ∀ x, 0 ≤ value x
  bounded : ∃ C : ℝ, ∀ x, value x ≤ C
  radial : ∀ x y, ‖x‖ = ‖y‖ → value x = value y
  range : ℝ
  range_pos : 0 < range
  zero_outside : ∀ x, range < ‖x‖ → value x = 0
  nonzero_measure : 0 < volume {x | 0 < value x}

inductive Interaction
  | bounded (v : BoundedRepulsion)
  | hardSphere (a : {a : ℝ // 0 < a})

def liftedCoordinate (L : SideLength) (x : AddCircle L.val) : ℝ :=
  (AddCircle.equivIco L.val 0 x).val

theorem liftedCoordinate_mem_Ico (L : SideLength) (x : AddCircle L.val) :
    liftedCoordinate L x ∈ Set.Ico 0 L.val := by
  simpa only [liftedCoordinate, zero_add] using (AddCircle.equivIco L.val 0 x).property

theorem measurable_liftedCoordinate (L : SideLength) : Measurable (liftedCoordinate L) :=
  (AddCircle.measurableEquivIco L.val 0).measurable.subtype_coe

def projectConfiguration (b : Box) (X : LiftedConfiguration b) : Configuration b :=
  fun i j ↦ (X i j : AddCircle b.side.val)

def liftConfiguration (b : Box) (X : Configuration b) : LiftedConfiguration b :=
  fun i j ↦ liftedCoordinate b.side (X i j)

theorem project_liftConfiguration (b : Box) (X : Configuration b) :
    projectConfiguration b (liftConfiguration b X) = X := by
  funext i j
  simp [projectConfiguration, liftConfiguration, liftedCoordinate]

theorem measurable_liftConfiguration (b : Box) : Measurable (liftConfiguration b) :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    (measurable_liftedCoordinate b.side).comp ((measurable_pi_apply j).comp (measurable_pi_apply i))

/-- The periodic image sum of the bounded pair potential. -/
def BoundedRepulsion.periodize (v : BoundedRepulsion) (L : SideLength) (x : Torus L) : ℝ :=
  ∑' m : Mode, v.value (WithLp.toLp 2 (fun j ↦ liftedCoordinate L (x j) + L.val * (m j : ℝ)))

theorem BoundedRepulsion.periodize_nonneg (v : BoundedRepulsion) (L : SideLength)
    (x : Torus L) : 0 ≤ v.periodize L x :=
  tsum_nonneg (fun _ ↦ v.nonnegative _)

def Interaction.allowed (v : Interaction) (b : Box) : Set (Configuration b) :=
  match v with
  | .bounded _ => Set.univ
  | .hardSphere a => hardSphereDomain b a.val

theorem Interaction.isOpen_allowed (v : Interaction) (b : Box) : IsOpen (v.allowed b) := by
  cases v with
  | bounded _ => exact isOpen_univ
  | hardSphere a => exact isOpen_hardSphereDomain b a.val

/-- The soft pair energy. A hard core acts through the form domain. -/
def Interaction.pairEnergy (v : Interaction) (b : Box) (X : Configuration b) : ℝ :=
  match v with
  | .bounded w =>
    ∑ i : Fin b.particles, ∑ j ∈ Finset.univ.filter (fun j : Fin b.particles ↦ i < j),
      w.periodize b.side (X i - X j)
  | .hardSphere _ => 0

theorem Interaction.pairEnergy_nonneg (v : Interaction) (b : Box) (X : Configuration b) :
    0 ≤ v.pairEnergy b X := by
  cases v with
  | bounded w =>
    exact Finset.sum_nonneg (fun _ _ ↦ Finset.sum_nonneg (fun _ _ ↦ w.periodize_nonneg _ _))
  | hardSphere _ => exact le_rfl

/-- A differentiated lift of a smooth function on the periodic configuration
space, in one Cartesian direction. -/
def coordinateDerivative (b : Box) (f : Configuration b → ℂ)
    (p : Direction b) (X : Configuration b) : ℂ :=
  fderiv ℝ (fun Y : LiftedConfiguration b ↦ f (projectConfiguration b Y))
    (liftConfiguration b X) (Pi.single p.1 (Pi.single p.2 1))

abbrev ConfigurationL2 (b : Box) := Lp ℂ 2 (volume : Measure (Configuration b))
abbrev Jet (b : Box) := ConfigurationL2 b × (Direction b → ConfigurationL2 b)

structure SmoothTest (b : Box) (v : Interaction) where
  toFun : Configuration b → ℂ
  smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
    (fun X : LiftedConfiguration b ↦ toFun (projectConfiguration b X))
  support_allowed : tsupport toFun ⊆ v.allowed b
  memLp : MemLp toFun 2 (volume : Measure (Configuration b))
  partial_memLp : ∀ p, MemLp (coordinateDerivative b toFun p) 2
    (volume : Measure (Configuration b))

def SmoothTest.jet {b : Box} {v : Interaction} (f : SmoothTest b v) : Jet b :=
  (f.memLp.toLp f.toFun, fun p ↦ (f.partial_memLp p).toLp (coordinateDerivative b f.toFun p))

/-- Permutations act on particle labels. Bosonic states are their fixed points. -/
def IsBosonic (b : Box) (ψ : ConfigurationL2 b) : Prop :=
  ∀ σ : Equiv.Perm (Fin b.particles),
    (fun X : Configuration b ↦ ψ (fun i ↦ X (σ i))) =ᵐ[volume] ψ

/-- The form domain obtained by closing smooth tests in the graph of the gradient. -/
def formDomain (b : Box) (v : Interaction) : Set (Jet b) :=
  {u | u ∈ closure (Set.range (SmoothTest.jet (b := b) (v := v))) ∧ IsBosonic b u.1}

def quadraticEnergy (b : Box) (v : Interaction) (u : Jet b) : ℝ :=
  (∑ p : Direction b, ‖u.2 p‖ ^ 2) +
    ∫ X, v.pairEnergy b X * ‖u.1 X‖ ^ 2

theorem quadraticEnergy_nonneg (b : Box) (v : Interaction) (u : Jet b) :
    0 ≤ quadraticEnergy b v u :=
  add_nonneg (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))
    (integral_nonneg (fun X ↦ mul_nonneg (v.pairEnergy_nonneg b X) (sq_nonneg _)))

/-- The normalized one-particle plane wave \(L^{-3/2}e^{2\pi i k\cdot x/L}\). -/
def planeWave (L : SideLength) (k : Mode) (x : Torus L) : ℂ :=
  ((Real.sqrt (L.val ^ 3) : ℝ) : ℂ)⁻¹ * ∏ j : Fin 3, fourier (k j) (x j)

@[simp] theorem planeWave_zero (L : SideLength) (x : Torus L) :
    planeWave L 0 x = ((Real.sqrt (L.val ^ 3) : ℝ) : ℂ)⁻¹ := by
  simp [planeWave]

end
end BoseEinstein
