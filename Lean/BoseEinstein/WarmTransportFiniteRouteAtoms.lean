import BoseEinstein.WarmTransportPhysicalRouteMarks
import BoseEinstein.DeletionTransportRouteAssembly

/-! # Finite path and label atoms for the actual warm sampler -/

namespace BoseEinstein.GoodSiteRouting

open MeasureTheory ProbabilityTheory Set SimpleGraph

noncomputable section

variable {base depth : ℕ} {x y : ℕ → Child base}

local notation "Output" => WarmRouteOutput base depth x y
local notation "Site" => Child (base ^ depth)

/-- The finite code records the ordered path support and reserves one value for rejection. -/
def warmRouteOutputCode : Output → Option {l : List Site // l.Nodup}
  | .rejected => none
  | .route p => some ⟨p.val.support, p.property.support_nodup⟩

theorem injective_warmRouteOutputCode : Function.Injective (@warmRouteOutputCode base depth x y) := by
  intro p q h
  cases p with
  | rejected =>
    cases q <;> simp_all [warmRouteOutputCode]
  | route p =>
    cases q with
    | rejected => simp [warmRouteOutputCode] at h
    | route q =>
      apply congrArg WarmRouteOutput.route
      exact Subtype.ext (SimpleGraph.Walk.support_injective (congrArg Subtype.val (Option.some.inj h)))

instance : Fintype Output := Fintype.ofInjective warmRouteOutputCode injective_warmRouteOutputCode

/-- The label choice on the ordered path is determined by the atom, independently
of the held environment in which this atom has positive probability. -/
def warmPathAssignedLabels {a₁ a₂ : Site} (p : (periodicGrid (base ^ depth)).Path a₁ a₂)
    {n : ℕ} (assign : Site → Fin (n + 1))
    (h : Function.Injective (fun i : Fin (p.val.length + 1) ↦ assign (p.val.getVert i))) :
    Fin (p.val.length + 1) ↪ Fin (n + 1) :=
  ⟨fun i ↦ assign (p.val.getVert i), h⟩

end
end BoseEinstein.GoodSiteRouting
