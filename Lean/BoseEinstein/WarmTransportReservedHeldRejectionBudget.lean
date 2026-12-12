import BoseEinstein.WarmTransportReservedHeldPhysicalRoute

/-! The measured held route has the same rejected mass as the physical route. -/

namespace BoseEinstein

open Filter MeasureTheory ProbabilityTheory Set GoodSiteRouting

noncomputable section

variable (b : Box) (T : Temperature) (k : ℕ) (v : Interaction) (r reg clearance : ℝ) (cap visitors quota : ℕ)

/-- Passing to the original reserved held environment preserves the
rejection integral required by the accepted terminal variation estimate. -/
theorem integral_one_sub_warmTransportReservedHeldRouteKernel_acceptance
    {base depth : ℕ} (hb : 4 ≤ base) (x y : ℕ → Child base) (α q : ℝ)
    {sites : Set (Torus b.side)} (hSites : MeasurableSet sites)
    (hSubset : torusMeshCell b.side (ancestor x depth) ⊆ sites) (hQuota : 1 < quota) :
    let R := warmTransportReservedHeldRouteKernel b T k r quota (depth := depth) hb x y
    let ν := warmTransportReservedHeldEnvironmentMeasure b T k v r reg clearance cap visitors α q sites
    let κ := warmTransportRetainedPhysicalKernel b T k r quota (depth := depth) hb x y
    let μ := warmTransportClosedEnvironmentMeasure b T k v r reg clearance cap visitors α q
    (∫ e, 1 - warmTransportRouteAcceptance R (Prod.snd ⁻¹' {WarmRouteOutput.rejected}ᶜ) e ∂ν) =
      ∫ z, 1 - warmTransportRouteAcceptance κ (Prod.snd ⁻¹' {WarmRouteOutput.rejected}ᶜ) z ∂μ := by
  intro R ν κ μ
  let read := warmTransportReservedHeldRead b T k r sites ∘ warmTransportReserveEnvironment b T k
  have hRead : Measurable read := (measurable_warmTransportReservedHeldRead b T k r hSites).comp
    (measurable_warmTransportReserveEnvironment b T k)
  let A : Set (WarmTransportReservedHeldEnvironment b T k × WarmRouteOutput base depth x y) :=
    Prod.snd ⁻¹' {WarmRouteOutput.rejected}ᶜ
  have hA : MeasurableSet A := measurable_snd (measurableSet_singleton _).compl
  have hF : Measurable (fun e ↦ 1 - warmTransportRouteAcceptance R A e) :=
    measurable_const.sub (measurable_warmTransportRouteAcceptance R A hA)
  change (∫ e, 1 - warmTransportRouteAcceptance R A e ∂ν) = _
  have hν : μ.map read = ν :=
    map_warmTransportReservedHeldRead_reserveEnvironment b T k v r reg clearance cap visitors α q hSites
  rw [← hν, integral_map hRead.aemeasurable hF.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with z
  change 1 - (R (read z)).real {WarmRouteOutput.rejected}ᶜ = 1 - (κ z).real {WarmRouteOutput.rejected}ᶜ
  exact congrArg (fun m : Measure (WarmRouteOutput base depth x y) ↦ 1 - m.real {WarmRouteOutput.rejected}ᶜ)
    (warmTransportReservedHeldRouteKernel_read_reserveEnvironment b T k r quota hb x y hSubset hQuota z)

end
end BoseEinstein
