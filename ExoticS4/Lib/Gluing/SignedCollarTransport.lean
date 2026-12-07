module

public import ExoticS4.Lib.Gluing.SweepWidth
public import ExoticS4.Lib.Annular.ExteriorChartHomotopies

/-! # Transport of the signed collar insertion (F 2485–2496, X 2229–2242)

When a change of chart removes a split contractible summand in the middle
of a marked placement, the two placements differ by the chart interval.
Apply it to each signed cyclic representative before reading the old ends.
-/

@[expose] public noncomputable section

namespace ExoticS4.SignedSweepReading

open GComplex Annular.ExteriorChart
variable {k : Type} [Field k] {E B D : GComplex k} (R : SignedSweepReading E)

/-- Replace the middle chart of a marked placement by its retract. The
same signed cyclic representative is used at every Laurent order. -/
def splitPlacement (f : Hom (Strict.Trace.complex R.exterior) B) (g : Hom B E)
    (r : DeformationRetract B D) : SignedSweepReading E :=
  { R with place := (g.comp r.embed).comp (r.project.comp f) }

/-- The interval for the change of chart gives an explicit primitive in
the old-end complex. This also applies to a placement evaluated on a cap
(F 2485–2488, 2524–2543). -/
theorem splitPlacement_boundary (f : Hom (Strict.Trace.complex R.exterior) B) (g : Hom B E)
    (r : DeformationRetract B D) (place : ∀ x, R.place.f x = g.f (f.f x)) (n : ℤ) :
    E.d (g.f (r.homotopy (f.f (R.cycle n).val))) =
      R.place.f (R.cycle n).val - (R.splitPlacement f g r).place.f (R.cycle n).val := by
  have closed : (Strict.Trace.complex R.exterior).d (R.cycle n).val = 0 := (R.cycle n).property
  change _ = R.place.f _ - g.f (r.embed.f (r.project.f (f.f _)))
  simpa only [closed, map_zero, add_zero, place, splitPlacement, Hom.comp,
    LinearMap.comp_apply, Cell.post, Cell.interval, Cell.point] using
    Cell.compose_homotopy f g r (R.cycle n).val

/-- Equality of the actual signed coefficients, including the positive
width leading term with its original grading (X 2235–2237). -/
theorem coeff_splitPlacement (f : Hom (Strict.Trace.complex R.exterior) B) (g : Hom B E)
    (r : DeformationRetract B D) (place : ∀ x, R.place.f x = g.f (f.f x)) (n : ℤ) :
    R.coeff n = (R.splitPlacement f g r).coeff n :=
  E.cls_eq_of_sub_eq_d _ _ _ (R.splitPlacement_boundary f g r place n)

end ExoticS4.SignedSweepReading
