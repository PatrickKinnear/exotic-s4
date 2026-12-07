module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The doubled product bend at the radial wire

In a small angular chart use coordinates (angle, radius, height). The routed
straight strand and its height reflection are opposite halves of a meridional
oval. Reading the split hoop obliquely gives the two sites of F 3757–3766.
Angular displacements over the *same meridional disk* straighten relative to
the two feet, carrying every angular ribbon offset (X 4685–4698).
-/

@[expose] public noncomputable section

namespace ExoticS4.Annular.ReflectedMeridian

open scoped ContDiff

/-- Subtract the indicated fraction of the angular displacement of the meridional
disk. The transverse coordinates continue to label its points (X 4687–4692). -/
def slide (a : ℝ × ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1 - t * a p.2, p.2)

/-- All angular pushoffs keep their prescribed offsets through the slide.
In particular the final map straightens the full ribbon (X 4696–4698). -/
theorem slide_ribbon (a : ℝ × ℝ → ℝ) (t u : ℝ) (p : ℝ × ℝ) :
    slide a t (a p + u, p) = ((1 - t) * a p + u, p) :=
  Prod.ext (by dsimp [slide]; ring) rfl

/-- The motion fixes entire angular fibres over any unchanged foot collar. -/
theorem slide_relative {a : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (h : a p = 0) (t u : ℝ) :
    slide a t (u, p) = (u, p) := by simp [slide, h]

/-- The paths of chart maps are ambient equivalences, also for large bends. -/
def slideEquiv (a : ℝ × ℝ → ℝ) (t : ℝ) : (ℝ × ℝ × ℝ) ≃ (ℝ × ℝ × ℝ) where
  toFun := slide a t
  invFun := slide a (-t)
  left_inv p := Prod.ext (by dsimp [slide]; ring) rfl
  right_inv p := Prod.ext (by dsimp [slide]; ring) rfl

/-- Smooth dependence on time and space. The same formula at negative time
gives the smooth inverse (X 4685–4698). -/
theorem smooth_slide {a : ℝ × ℝ → ℝ} (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (fun q : ℝ × (ℝ × ℝ × ℝ) => slide a q.1 q.2) := by
  simpa only [slide] using (show ContDiff ℝ ∞ (fun q : ℝ × (ℝ × ℝ × ℝ) =>
    (q.2.1 - q.1 * a q.2.2, q.2.2)) from by fun_prop)

/-- Oblique annular diagram coordinates. Height is retained separately as the
over/under reading. This changes the view, leaving the two feet in space. -/
def diagram (ε : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ := (p.1 + ε * p.2.2, p.2.1)

/-- No two points of the meridional disk have the same oblique projection. -/
theorem diskDiagram_injective {ε : ℝ} (hε : ε ≠ 0) :
    Function.Injective (fun p : ℝ × ℝ => diagram ε (0, p)) :=
  fun _ _ h => Prod.ext (congrArg Prod.snd h)
    (mul_left_cancel₀ hε (by simpa [diagram] using congrArg Prod.fst h))

/-- The reflected circle and the exterior wire have exactly the two projected
crossings of the split-hoop calculation (F 3757–3766). The sign of the core
height chooses the side. Here the first coordinate of the wire is its actual
angular coordinate before projecting. -/
theorem wire_meets_hoop_iff (ε c s x z : ℝ) (hoop : x ^ 2 + z ^ 2 = 1) :
    diagram ε (0, x, z) = diagram ε (s, 0, c) ↔
      x = 0 ∧ ((z = 1 ∧ s = ε * (1 - c)) ∨ (z = -1 ∧ s = ε * (-1 - c))) := by
  simp only [diagram, Prod.mk.injEq, zero_add]
  grind

/-- At both crossings the exterior wire is on the same side of the *whole*
meridional disk. The other placement reverses both height readings (X 4685–4692). -/
theorem wire_outside_disk {x z c : ℝ} (disk : x ^ 2 + z ^ 2 ≤ 1) :
    (1 < c → z < c) ∧ (c < -1 → c < z) := by
  constructor <;> intro h <;> nlinarith [sq_nonneg x, sq_nonneg (z - c)]

/-- Rotate the angular first normal to a vector in the viewing kernel.
Its angular component stays positive on the whole interval, so the field is
never tangent even at the two extremal feet of the meridional oval.
This compares framings for the diagram, leaving the ribbon in space fixed. -/
theorem frame_to_view {ε : ℝ} (tilt : 0 < ε) :
    let v := fun t : ℝ => (1 - t + t * ε, (0 : ℝ), -t)
    v 0 = (1, 0, 0) ∧ diagram ε (v 1) = (0, 0) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < (v t).1 := by
  refine ⟨by simp, by simp [diagram], fun t ht => ?_⟩
  rcases eq_or_lt_of_le ht.1 with rfl | pos
  · simp
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht.2) (mul_pos pos tilt)

/-- The oriented planar crossing determinant of the longitude with the oblique
image of the meridional tangent at the indicated point (F 3757–3764). -/
def crossingDet (ε x z : ℝ) : ℝ :=
  let tangent := diagram ε (0, -z, x)
  let wire := diagram ε (1, 0, 0)
  wire.1 * tangent.2 - wire.2 * tangent.1

/-- At the marked and reflected sites the two oriented determinants have
opposite unit signs before applying the common over/under convention. -/
theorem opposite_crossings (ε : ℝ) :
    crossingDet ε 0 1 = -1 ∧ crossingDet ε 0 (-1) = 1 := by
  simp [crossingDet, diagram]

/-- The correction on the reversed blue traversal is uniquely one positive
red longitude. This is the homology of the red chain with multiplicity one,
before making the local trivalent cancellation (X 4477–4482, 4584–4596). -/
theorem red_longitude {n r : ℤ} (traversal : n = 1 ∨ n = -1) :
    n + 2 * r = 1 ↔ (n = 1 ∧ r = 0) ∨ (n = -1 ∧ r = 1) := by omega

end ExoticS4.Annular.ReflectedMeridian
