import BoseEinstein.OpenArmRecordedPositiveLaw
import Mathlib.Probability.Kernel.Composition.MapComap

/-! # Building the arm model from individual endpoint kernels -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

variable {Y V : Type*} [MeasurableSpace Y] [Fintype V]
  {A : V → Type*} [∀ v, MeasurableSpace (A v)]

/-- Finite independent sampling from a family of kernels with a common
conditioning variable and dependent target types. -/
def openArmProductKernel (κ : (v : V) → Kernel Y (A v)) [∀ v, IsMarkovKernel (κ v)] :
    Kernel Y ((v : V) → A v) where
  toFun y := Measure.pi fun v ↦ κ v y
  measurable' := by
    apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure generateFrom_pi.symm isPiSystem_pi
    rintro _ ⟨s, hs, rfl⟩
    simp only [Measure.pi_pi]
    exact Finset.measurable_prod _ (fun v _ ↦
      (κ v).measurable_coe (hs v (Set.mem_univ v)))

instance (κ : (v : V) → Kernel Y (A v)) [∀ v, IsMarkovKernel (κ v)] :
    IsMarkovKernel (openArmProductKernel κ) where
  isProbabilityMeasure y := inferInstanceAs (IsProbabilityMeasure (Measure.pi fun v ↦ κ v y))

theorem openArmProductKernel_map_eval (κ : (v : V) → Kernel Y (A v))
    [∀ v, IsMarkovKernel (κ v)] (y : Y) (v : V) :
    ((openArmProductKernel κ) y).map (fun a ↦ a v) = κ v y :=
  (measurePreserving_eval (fun v ↦ κ v y) v).map_eq

theorem openArmProductKernel_independent (κ : (v : V) → Kernel Y (A v))
    [∀ v, IsMarkovKernel (κ v)] (y : Y) :
    iIndepFun (fun (v : V) (a : (j : V) → A j) ↦ a v) (openArmProductKernel κ y) :=
  iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)

variable {I X E : Type*} [DecidableEq V] [MeasurableSpace X]

/-- The pair position selects each arm's own endpoint law. Independence
and dependence on the recorded endpoints follow from the product construction. -/
def OpenArmEndpointModel.ofIndividualKernels (pair : V → I)
    (κ : (v : V) → Kernel X (A v)) [∀ v, IsMarkovKernel (κ v)]
    (ends : E → Finset V) (edges : Finset E)
    (d : (e : E) → ((v : ends e) → A v.val) → ℝ)
    (hd : ∀ e, Measurable (d e)) (h₀ : ∀ e a, 0 ≤ d e a) (h₁ : ∀ e a, d e a ≤ 1) :
    OpenArmEndpointModel I X V E A where
  pair := pair
  ends := ends
  edges := edges
  deficit := d
  measurable_deficit := hd
  sample := openArmProductKernel (fun v ↦ (κ v).comap (fun u ↦ u (pair v)) (measurable_pi_apply _))
  markov := inferInstance
  independent := openArmProductKernel_independent _
  endpoint_marginal v u w h := by
    rw [openArmProductKernel_map_eval, openArmProductKernel_map_eval, Kernel.comap_apply,
      Kernel.comap_apply, h]
  deficit_nonneg := h₀
  deficit_le_one := h₁

end
end BoseEinstein
