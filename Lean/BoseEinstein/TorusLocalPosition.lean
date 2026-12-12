import BoseEinstein.TorusShellVolume
import BoseEinstein.RadialVacancyMap

/-!
# Local position coordinates for the vacancy displacement

In a ball small compared with the side length, centered representatives
give exact Euclidean distances. The radial deformation then has the
same clearance on the position torus.
-/

namespace BoseEinstein

noncomputable section

/-- Translate the centered coordinate cube to the specified center. -/
def torusLocalPosition (L : SideLength) (z x : Torus L) : Position :=
  centeredPosition L (x - z)

/-- Project a centered Euclidean position back to the cubic torus. -/
def torusProjectLocalPosition (L : SideLength) (z : Torus L) (x : Position) : Torus L :=
  fun j ↦ (x j : AddCircle L.val) + z j

theorem torusProjectLocalPosition_torusLocalPosition (L : SideLength) (z x : Torus L) :
    torusProjectLocalPosition L z (torusLocalPosition L z x) = x := by
  funext j
  change (↑(centeredPosition L (x - z) j) : AddCircle L.val) + z j = x j
  rw [show (↑(centeredPosition L (x - z) j) : AddCircle L.val) = (x - z) j from centralCoordinate_projects L _]
  exact sub_add_cancel (x j) (z j)

theorem norm_torusLocalPosition (L : SideLength) (z x : Torus L) :
    ‖torusLocalPosition L z x‖ = torusDistance L z x := by
  rw [torusLocalPosition, ← torusDistance_zero_eq_norm_centeredPosition, torusDistance_comm L z x]
  unfold torusDistance
  congr 1
  exact Finset.sum_congr rfl
    (fun j _ ↦ by simp only [dist_eq_norm, Pi.sub_apply, Pi.zero_apply, sub_zero])

/-- Each scalar coordinate is bounded by the Euclidean norm. -/
theorem abs_position_apply_le_norm (x : Position) (j : Fin 3) : |x j| ≤ ‖x‖ := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  have h := Finset.single_le_sum (f := fun δ : Fin 3 ↦ ‖x δ‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
  simpa only [Real.norm_eq_abs, sq_abs] using h

/-- Projection is distance preserving for pairs whose displacement is
shorter than half the torus period. -/
theorem torusDistance_projectLocalPosition_eq (L : SideLength) (z : Torus L) (x y : Position)
    (h : ‖x - y‖ ≤ L.val / 2) :
    torusDistance L (torusProjectLocalPosition L z x) (torusProjectLocalPosition L z y) = ‖x - y‖ := by
  rw [torusDistance, EuclideanSpace.norm_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have hC : ‖(((x - y) j : ℝ) : AddCircle L.val)‖ = |(x - y) j| :=
    (AddCircle.norm_coe_eq_abs_iff L.val L.property.ne').mpr (by
      rw [abs_of_pos L.property]
      exact (abs_position_apply_le_norm (x - y) j).trans h)
  change dist ((x j : AddCircle L.val) + z j) ((y j : AddCircle L.val) + z j) ^ 2 = ‖(x - y) j‖ ^ 2
  have hDist : dist ((x j : AddCircle L.val) + z j) ((y j : AddCircle L.val) + z j) =
      ‖(((x - y) j : ℝ) : AddCircle L.val)‖ := by
    rw [dist_eq_norm]
    congr 1
    change ((x j : ℝ) : AddCircle L.val) + z j - ((y j : AddCircle L.val) + z j) =
      ((x j - y j : ℝ) : AddCircle L.val)
    rw [AddCircle.coe_sub]
    abel
  rw [hDist, hC, Real.norm_eq_abs]

/-- The projected radius agrees with the Euclidean radius within half a period. -/
theorem torusDistance_projectLocalPosition_center_eq (L : SideLength) (z : Torus L) (x : Position)
    (hx : ‖x‖ ≤ L.val / 2) : torusDistance L (torusProjectLocalPosition L z x) z = ‖x‖ := by
  have hZ : torusProjectLocalPosition L z 0 = z := by
    funext j
    change ((0 : ℝ) : AddCircle L.val) + z j = z j
    simp only [AddCircle.coe_zero, zero_add]
  simpa only [hZ, sub_zero] using torusDistance_projectLocalPosition_eq L z x 0 (by rwa [sub_zero])

/-- At positions near the center, the local coordinates reproduce the
original distance of any pair. -/
theorem torusDistance_eq_norm_torusLocalPosition_sub (L : SideLength) (z x y : Torus L) {R : ℝ}
    (hR : 2 * R ≤ L.val / 2) (hx : torusDistance L z x ≤ R) (hy : torusDistance L z y ≤ R) :
    torusDistance L x y = ‖torusLocalPosition L z x - torusLocalPosition L z y‖ := by
  have h : ‖torusLocalPosition L z x - torusLocalPosition L z y‖ ≤ L.val / 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_torusLocalPosition, norm_torusLocalPosition]
    linarith
  have he := torusDistance_projectLocalPosition_eq L z _ _ h
  rwa [torusProjectLocalPosition_torusLocalPosition, torusProjectLocalPosition_torusLocalPosition] at he

variable {ι : Type*}

/-- The radial vacancy displacement in the centered position coordinates. -/
def torusVacancyRadialLift (L : SideLength) (a : ℝ) (z : Torus L) (X : ι → Torus L) (i : ι) : Position :=
  radialPush (torusLocalPosition L z (X i)) (hardSphereRadialIncrease L a z X i)

/-- The radial vacancy displacement mapped back to the torus. -/
def torusVacancyRadialPush (L : SideLength) (a : ℝ) (z : Torus L) (X : ι → Torus L) (i : ι) : Torus L :=
  torusProjectLocalPosition L z (torusVacancyRadialLift L a z X i)

theorem torusVacancyRadialPush_eq_self_of_increase_zero (L : SideLength) (a : ℝ)
    (z : Torus L) (X : ι → Torus L) (i : ι) (h : hardSphereRadialIncrease L a z X i = 0) :
    torusVacancyRadialPush L a z X i = X i := by
  rw [torusVacancyRadialPush, torusVacancyRadialLift, h]
  simp only [radialPush, zero_smul, add_zero, torusProjectLocalPosition_torusLocalPosition]

theorem torusVacancyRadialPush_eq_self_of_cut (L : SideLength) {a : ℝ} (ha : 0 ≤ a)
    (z : Torus L) (X : ι → Torus L) (hCut : ∀ i, 3 * a ≤ torusDistance L z (X i)) (i : ι) :
    torusVacancyRadialPush L a z X i = X i := by
  exact torusVacancyRadialPush_eq_self_of_increase_zero L a z X i
    (hardSphereRadialIncrease_eq_zero_of_cut L ha z X hCut i)

set_option maxHeartbeats 850000 in
/-- The push clears the center and preserves pair clearance in a local group. -/
theorem torusVacancyRadialPush_clearance (L : SideLength) {a R : ℝ} (ha : 0 ≤ a)
    (hR : 2 * (R + 3 * a) ≤ L.val / 2) (z : Torus L) (X : ι → Torus L)
    (hX : ∀ i, 0 < torusDistance L z (X i) ∧ torusDistance L z (X i) ≤ R) :
    (∀ i, 3 * a ≤ torusDistance L (torusVacancyRadialPush L a z X i) z) ∧
      (∀ i j, a ≤ torusDistance L (X i) (X j) →
        (torusDistance L (X i) (X j) + a) / 2 ≤
          torusDistance L (torusVacancyRadialPush L a z X i) (torusVacancyRadialPush L a z X j)) := by
  let v (i : ι) := torusLocalPosition L z (X i)
  let d := hardSphereRadialIncrease L a z X
  let w (i : ι) := radialPush (v i) (d i)
  have hv (i : ι) : v i ≠ 0 := norm_pos_iff.mp (by rw [norm_torusLocalPosition]; exact (hX i).1)
  have hd (i : ι) := (hardSphereRadialIncrease_nonneg_and_clear L ha z X i).1
  have hw (i : ι) : ‖w i‖ ≤ R + 3 * a := by
    change ‖radialPush (torusLocalPosition L z (X i)) (d i)‖ ≤ R + 3 * a
    rw [norm_radialPush _ (hv i) (hd i), norm_torusLocalPosition]
    exact add_le_add (hX i).2 (hardSphereRadialIncrease_le L ha z X i)
  constructor
  · intro i
    change 3 * a ≤ torusDistance L (torusProjectLocalPosition L z (w i)) z
    rw [torusDistance_projectLocalPosition_center_eq L z (w i)
      (by linarith [hw i, (hX i).1, (hX i).2])]
    change 3 * a ≤ ‖radialPush (torusLocalPosition L z (X i)) (d i)‖
    rw [norm_radialPush _ (hv i) (hd i), norm_torusLocalPosition]
    exact (hardSphereRadialIncrease_nonneg_and_clear L ha z X i).2
  · intro i j hij
    have hD : torusDistance L (X i) (X j) = ‖v i - v j‖ :=
      torusDistance_eq_norm_torusLocalPosition_sub L z _ _ (by linarith) (hX i).2 (hX j).2
    have hGap : |d i - d j| ≤ (‖v i - v j‖ - a) / 2 :=
      hD ▸ abs_hardSphereRadialIncrease_sub_le L ha z X i j hij
    have hNew := torusDistance_projectLocalPosition_eq L z (w i) (w j)
      ((norm_sub_le _ _).trans (by linarith [hw i, hw j]))
    change _ ≤ torusDistance L (torusProjectLocalPosition L z (w i)) (torusProjectLocalPosition L z (w j))
    rw [hNew, hD]
    exact norm_sub_radialPush_ge _ _ (hv i) (hv j) (hd i) (hd j) hGap

end
end BoseEinstein
