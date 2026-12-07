module

public import ExoticS4.Lib.Movie.PolynomialArcTests
public import ExoticS4.Lib.Movie.DistantProjectionSites

/-!
# Arc equations for branch and double height

F l.596–601. Work on the original source before changing its height coordinate.
All derivatives are taken after applying the same three-component ambient
polynomial, including its height component. The arc variable runs in a
single time slice in the source charts constructed below.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.PolynomialArc

open Function Set Filter MeasureTheory TauCeti ContinuousLinearMap
open scoped ContDiff Topology

variable {ι X : Type*} [Fintype ι] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] {k r d : ℕ}
local notation "E" => EuclideanSpace ℝ ι
local notation "P" => (Fin 3 → FlagPolynomialCoefficients ι d)
local notation "A" => FlagAmbientSpace
local notation "Q" => (Fin 3 → ℝ)

/-- Arc tracks in physical space-time, with configurations in `X`. Smooth
extensions can be restricted to the original chart domains (F l.596–601). -/
structure ArcChart (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (k : ℕ) where
  track : Fin (k + 1) → X × ℝ → ℝ × FlagAmbientSpace
  smooth : ∀ i, ContDiff ℝ ∞ (track i)

namespace ArcChart

variable (C : ArcChart X k) (e : (ℝ × FlagAmbientSpace) ≃L[ℝ] EuclideanSpace ℝ ι)

/-- The active, distinct, immersed arc centres at which interpolation applies. -/
def domain (b : E → ℝ) : Set X := {x |
  Injective (fun i => e (C.track i (x, 0))) ∧
  (∀ i, b (e (C.track i (x, 0))) ≠ 0) ∧
  ∀ i, Injective (fderiv ℝ (fun t => e (C.track i (x, t))) 0)}

/-- The actual projected derivatives of the polynomially displaced arc. -/
def jets (r : ℕ) (b : E → ℝ) (a : P) (x : X) :=
  displacedJets r d b (fun i => e ∘ C.track i)
    (fun i j q => flagCoordinate j (C.track i q).2.1) a x

omit [FiniteDimensional ℝ X] in
/-- The chart reads the projection of the transported point itself (F l.596–601). -/
theorem jets_eq (b : E → ℝ) (a : P) (x : X) (i : Fin (k + 1)) (j : Fin 3)
    (n : Fin (r + 1)) :
    C.jets e r b a x i j n = iteratedDeriv n.val (fun t =>
      let w := C.track i (x, t)
      flagCoordinate j (w.2 + projectedPolynomialMotion e b a w).1) 0 := by
  fin_cases j <;> simp [jets, displacedJets, projectedPolynomialMotion, flagCoordinate,
    Fin.sum_univ_three]

private theorem regular_rows {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] {b : E → ℝ} (hb : ContDiff ℝ ∞ b)
    (budget : r + (r + 1) * k ≤ d)
    (L : X → (Fin (k + 1) → Fin 3 → Fin (r + 1) → ℝ) →L[ℝ] Y)
    (sm : ContDiff ℝ ∞ (fun q : X × _ => L q.1 q.2)) (onto : ∀ x, Surjective (L x))
    {target : X → Y} (ht : ContDiff ℝ ∞ target) :
    ∀ᵐ a : P ∂Measure.addHaar, ∀ x ∈ C.domain e b,
      let row := fun y => L y (C.jets e r b a y) - target y
      row x = 0 → Surjective (fderiv ℝ row x) :=
  ae_regular_arcRows hb (fun i => e.contDiff.comp (C.smooth i))
    (fun i j => (flagCoordinate j).contDiff.comp (C.smooth i).snd.fst) (C.domain e b) budget
    (fun _ h => h.1) (fun _ h => h.2.1) (fun _ h => h.2.2) L sm (fun x _ => onto x) ht

end ArcChart

abbrev Data (k r : ℕ) := Fin (k + 1) → Fin 3 → Fin (r + 1) → ℝ

def col {k r : ℕ} (i : Fin (k + 1)) (n : Fin (r + 1)) : Data k r →L[ℝ] Q :=
  pi fun j => (proj (R := ℝ) (φ := fun _ : Fin (r + 1) => ℝ) n).comp
    ((proj (R := ℝ) (φ := fun _ : Fin 3 => Fin (r + 1) → ℝ) j).comp (proj i))

/-- At a branch of a level curve the projected velocity vanishes. Failure of
the cubic test means its jerk is proportional to its acceleration. We also
impose vanishing height acceleration (F l.596–601). -/
def branchRows (ratio : ℝ) : Data 0 3 →L[ℝ] (Q × ℝ × Q) :=
  (col 0 1).prod (((proj 2).comp (col 0 2)).prod (col 0 3 - ratio • col 0 2))

private theorem onto_branchRows (ratio : ℝ) : Surjective (branchRows ratio) := fun ⟨v, h, j⟩ =>
  ⟨fun _ l => ![0, v l, h, j l + ratio * h], Prod.ext rfl
    (Prod.ext rfl (funext fun _ => add_sub_cancel_right _ _))⟩

/-- The cubic branch test is regular throughout a configuration chart for
almost every common coefficient. Seven rows act on six variables at a fixed
time and seven in a moving movie (F l.596–601). -/
theorem ae_regular_branchRows (C : ArcChart X 0) (e : (ℝ × A) ≃L[ℝ] E)
    {b : E → ℝ} (hb : ContDiff ℝ ∞ b) {ratio : X → ℝ} (hs : ContDiff ℝ ∞ ratio)
    (hd : 3 ≤ d) :
    ∀ᵐ a : P ∂Measure.addHaar, ∀ x ∈ C.domain e b,
      let row := fun y => branchRows (ratio y) (C.jets e 3 b a y)
      row x = 0 → Surjective (fderiv ℝ row x) := by
  simpa only [sub_zero] using C.regular_rows e hb (r := 3) (by simpa using hd)
    (fun y => branchRows (ratio y)) (show ContDiff ℝ ∞ (fun q : X × Data 0 3 =>
      (col 0 1 q.2, (col 0 2 q.2) 2, col 0 3 q.2 - ratio q.1 • col 0 2 q.2)) by fun_prop)
    (fun _ => onto_branchRows _) (target := fun _ => 0) contDiff_const

/-- Equal projected positions, velocities and accelerations on a double.
The last four components normalize a common planar coordinate and the
height velocity and acceleration. The height target is zero (F l.596–601). -/
def doubleRows (i : Fin 2) : Data 1 2 →L[ℝ] (Q × Q × Q × (ℝ × ℝ) × (ℝ × ℝ)) :=
  let mark (n : Fin 3) := ((proj i.castSucc).comp (col 0 n)).prod ((proj 2).comp (col 0 n))
  (col 1 0 - col 0 0).prod ((col 1 1 - col 0 1).prod
    ((col 1 2 - col 0 2).prod ((mark 1).prod (mark 2))))

private theorem onto_doubleRows (i : Fin 2) : Surjective (doubleRows i) := fun ⟨v, u, w, a, b⟩ =>
  let sel (q : ℝ × ℝ) (j : Fin 3) := if j = 2 then q.2 else q.1
  let first (j : Fin 3) : Fin 3 → ℝ := ![0, sel a j, sel b j]
  let second (j : Fin 3) : Fin 3 → ℝ := ![v j, u j + sel a j, w j + sel b j]
  have ne : i.castSucc ≠ (2 : Fin 3) := Fin.ne_of_lt i.castSucc_lt_last
  ⟨![first, second], by ext j <;> simp [doubleRows, col, first, second, sel, ne]⟩

/-- Almost every coefficient makes both charts of normalized second-order
contact on a double regular. There are thirteen rows and twelve fixed-time
source variables. The target makes the chosen planar velocity one and its
acceleration zero (F l.596–601). -/
theorem ae_regular_doubleRows (C : ArcChart X 1) (e : (ℝ × A) ≃L[ℝ] E)
    {b : E → ℝ} (hb : ContDiff ℝ ∞ b) (hd : 5 ≤ d) :
    ∀ᵐ a : P ∂Measure.addHaar, ∀ i : Fin 2, ∀ x ∈ C.domain e b,
      let row := fun y => doubleRows i (C.jets e 2 b a y) - (0, 0, 0, (1, 0), (0, 0))
      row x = 0 → Surjective (fderiv ℝ row x) :=
  ae_all_iff.mpr fun i => C.regular_rows e hb (r := 2) hd (fun _ => doubleRows i)
    ((doubleRows i).contDiff.comp contDiff_snd) (fun _ => onto_doubleRows i) contDiff_const

/-- Position and null projected velocity at the active branch. The target is
the frozen companion's position and three zero velocity components. -/
def companionRows : Data 0 1 →L[ℝ] (Q × Q) := (col 0 0).prod (col 0 1)

private theorem onto_companionRows : Surjective companionRows := fun ⟨u, v⟩ =>
  ⟨fun _ j => ![u j, v j], rfl⟩

def coords : FlagAmbientSpace →L[ℝ] Q :=
  pi fun j => (flagCoordinate j).comp (fst ℝ FlagProjectionSpace ℝ)

/-- The branch/separate-sheet equation on the actual motion. The companion
uses the same ambient displacement as the active source, even at the boundary
of the cutoff (F l.589–601). -/
def companionEquation (C : ArcChart X 0) (e : (ℝ × A) ≃L[ℝ] E)
    (b : E → ℝ) (a : P) (w : X → ℝ × A) (x : X) : Q × Q :=
  companionRows (C.jets e 1 b a x) -
    (coords ((w x).2 + projectedPolynomialMotion e b a (w x)), 0)

/-- At every flat frozen companion, the six rows have full rank at their
zeros for almost every common coefficient. No independent parameter on the
frozen sheet or assumption on its tangent plane is required (F l.589–601). -/
theorem ae_regular_companionEquation (C : ArcChart X 0) (e : (ℝ × A) ≃L[ℝ] E)
    {b : E → ℝ} (hb : ContDiff ℝ ∞ b) (hd : 1 ≤ d) {w : X → ℝ × A} (hw : ContDiff ℝ ∞ w) :
    ∀ᵐ a : P ∂Measure.addHaar, ∀ x ∈ C.domain e b,
      SameJetAt ℝ 1 (w x) (b ∘ e) (fun _ => 0) →
      companionEquation C e b a w x = 0 → Surjective (fderiv ℝ (companionEquation C e b a w) x) := by
  let target (x : X) : Q × Q := (coords (w x).2, 0)
  have ht : ContDiff ℝ ∞ target := (coords.contDiff.comp hw.snd).prodMk contDiff_const
  have reg := C.regular_rows e hb (r := 1) (by simpa using hd) (fun _ => companionRows)
    (companionRows.contDiff.comp contDiff_snd) (fun _ => onto_companionRows) ht
  exact reg.mono fun a ha x hx flat zero => by
    let u := projectedPolynomialMotion e b a
    have hu : ContDiff ℝ ∞ u := ContDiff.sum fun j _ =>
      (((contDiff_flagPolynomialEval d hb).comp e.contDiff).clm_apply
        (contDiff_const (c := a j))).smul contDiff_const
    have jet := sameJetAt_projectedPolynomialMotion hb e a flat
    have du : fderiv ℝ u (w x) = 0 := (jet.fderiv_eq le_rfl).trans (by simp)
    let extra (y : X) : Q × Q := (coords (u (w y)), 0)
    have dx : HasFDerivAt (𝕜 := ℝ) extra 0 x := by
      simpa only [extra, Function.comp_def, du, zero_comp, comp_zero, show (0 : X →L[ℝ] Q).prod 0 = 0 from
        ContinuousLinearMap.ext fun _ => rfl] using
        (coords.hasFDerivAt.comp x (((hu.differentiable (by simp) _).hasFDerivAt).comp x
          (hw.differentiable (by simp) x).hasFDerivAt)).prodMk (hasFDerivAt_const (0 : Q) x)
    let ref (y : X) := companionRows (C.jets e 1 b a y) - target y
    have eqn : companionEquation C e b a w = ref - extra := funext fun y =>
      show _ = _ from by
        simp only [companionEquation, map_add, ref, extra, target, Pi.sub_apply,
          ← sub_add_eq_sub_sub, Prod.mk_add_mk, add_zero, u]
    have atx : extra x = 0 := Prod.ext ((congrArg coords jet.apply_eq).trans (map_zero coords)) rfl
    have h0 : ref x = 0 := by simpa only [eqn, Pi.sub_apply, atx, sub_zero] using zero
    have sr : ContDiff ℝ ∞ (fun y => C.jets e 1 b a y) := contDiff_pi.mpr fun i =>
      contDiff_pi.mpr fun j => contDiff_pi.mpr fun n => smooth_arc_derivative
        (((flagCoordinate j).contDiff.comp (C.smooth i).snd.fst).add
          ((((contDiff_flagPolynomialEval d hb).comp e.contDiff).comp (C.smooth i)).clm_apply
            contDiff_const)) n.val
    have dr := (((companionRows.contDiff.comp sr).sub ht).differentiable (by simp) x).hasFDerivAt
    exact eqn ▸ (show fderiv ℝ (ref - extra) x = fderiv ℝ ref x from
      (dr.sub dx).fderiv.trans (sub_zero _)).symm ▸ ha x hx h0

end ExoticS4.Movie.PolynomialArc
