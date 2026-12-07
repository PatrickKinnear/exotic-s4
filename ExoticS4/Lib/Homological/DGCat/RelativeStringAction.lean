module

public import ExoticS4.Lib.Homological.DGCat.WidthProductBar
public import ExoticS4.Lib.Homological.DGCat.RelativeStringClasses
public import ExoticS4.Lib.Strict.BarFirst

/-!
# Even cap symbols on the fixed-string coefficients

At F 3017–3033 and X 2238–2243 the relative balances are derived. An
even, differential-commuting action at the right cap need only intertwine
the symbol-category arrows there. It then acts on the range of every
fixed-string projector, including positive inner bar lengths.
-/

@[expose] public noncomputable section

namespace ExoticS4.DGCat.RelativeString

open GComplex

variable {k : Type} [Field k] {C D : DGCat k} (F : DGFunctor C D) (L : D.LeftModule)
    (disj : DisjointVertices C) (M : C.RightModule)

/-- An action on the incident cap chains, allowed to move bidegrees by
even homological shifts (F 3019–3033). -/
structure EvenCapSymbols (M : C.RightModule) (A : Type) [CommRing A] where
  act : ∀ c, A →+* Module.End k (M.obj c).V
  chain : ∀ r c x, (M.obj c).d (act c r x) = act c r ((M.obj c).d x)
  parity : ∀ r c x, (M.obj c).sgn (act c r x) = act c r ((M.obj c).sgn x)
  natural : ∀ r a b x f, act a r (M.actR a b x f) = M.actR a b (act b r x) f

namespace EvenCapSymbols

variable {M} {A : Type} [CommRing A] (Z : EvenCapSymbols M A)

/-- The whole symbol ring acts on the outer bar chains with any left term. -/
def onChains (N : C.LeftModule) : A →+* Module.End k (barTensor M N).V where
  toFun r := barMapFirst (fun c => Z.act c r) N
  map_zero' := (barMapFirst_congr (M := M) (M' := M) (fun c x =>
    LinearMap.congr_fun (map_zero (Z.act c)) x) N).trans ((barMapFirstLinear M M N).map_zero)
  map_one' := (barMapFirst_congr (M := M) (M' := M) (fun c x =>
    LinearMap.congr_fun (map_one (Z.act c)) x) N).trans (barMapFirst_id M N)
  map_add' r s := (barMapFirst_congr (M := M) (M' := M) (fun c x =>
    LinearMap.congr_fun (map_add (Z.act c) r s) x) N).trans (barMapFirst_add _ _ N)
  map_mul' r s := (barMapFirst_congr (M := M) (M' := M) (fun c x =>
    LinearMap.congr_fun (map_mul (Z.act c) r s) x) N).trans (barMapFirst_comp _ _ N).symm

theorem comm_d (N : C.LeftModule) (r : A) (x : (barTensor M N).V) :
    Z.onChains N r ((barTensor M N).d x) = (barTensor M N).d (Z.onChains N r x) :=
  let g := fun c => Z.act c r
  have hd := barMapFirst_d (M := M) (M' := M) g 0 g
    (fun c z => (Z.chain r c z).trans (zero_add _).symm)
    (Z.parity r) (Z.natural r) N
  by
    change barMapFirst g N _ = (barTensor M N).d (barMapFirst g N x)
    simpa only [LinearMap.add_apply, LinearMap.comp_apply,
      show barMapFirst (M := M) (M' := M) 0 N = 0 from (barMapFirstLinear M M N).map_zero,
      LinearMap.zero_apply, zero_add] using (LinearMap.congr_fun hd x).symm

/-- The cap symbols act on total cohomology, retaining the multiplication
law even for symbols of nonzero bidegree (F 3022–3033). -/
def onCohomology (N : C.LeftModule) : A →+* Module.End k (barTensor M N).H where
  toFun r := mapTotalH (Z.onChains N r) (Z.comm_d N r)
  map_zero' := LinearMap.ext fun ξ => by
    obtain ⟨x, hx, rfl⟩ := (barTensor M N).exists_cls ξ
    apply (cls_eq_zero_iff_exists _ _ _).2
    exact ⟨0, (map_zero _).trans (LinearMap.congr_fun (map_zero (Z.onChains N)) x).symm⟩
  map_one' := LinearMap.ext fun ξ => by
    obtain ⟨x, hx, rfl⟩ := (barTensor M N).exists_cls ξ
    exact (barTensor M N).cls_congr _ _ (LinearMap.congr_fun (map_one (Z.onChains N)) x)
  map_add' r s := LinearMap.ext fun ξ => by
    obtain ⟨x, hx, rfl⟩ := (barTensor M N).exists_cls ξ
    let T := barTensor M N
    let c (t : A) : T.cocycles := ⟨Z.onChains N t x, map_closed_of_comm _ (Z.comm_d N t) hx⟩
    have h : c (r+s) = c r + c s := Subtype.ext (LinearMap.congr_fun (map_add (Z.onChains N) r s) x)
    exact (congrArg (Submodule.mkQ (T.coboundaries.comap T.cocycles.subtype)) h).trans
      (map_add _ (c r) (c s))
  map_mul' r s := LinearMap.ext fun ξ => by
    obtain ⟨x, hx, rfl⟩ := (barTensor M N).exists_cls ξ
    exact (barTensor M N).cls_congr _ _ (LinearMap.congr_fun (map_mul (Z.onChains N) r s) x)

/-- The right cap action preserves the actual fixed-string image, even
when there are inner higher Tor classes (F 3022–3033). -/
theorem mem_range (i : ℕ) (s : Vertices C.Obj i) (r : A) :
    ∀ y ∈ (classOperator F L disj M i s).range,
      Z.onCohomology (F.relativeLeftTerm L i) r y ∈ (classOperator F L disj M i s).range := by
  let N := F.relativeLeftTerm L i
  rintro _ ⟨ξ, rfl⟩
  refine ⟨Z.onCohomology N r ξ, ?_⟩
  obtain ⟨x, hx, rfl⟩ := (barTensor M N).exists_cls ξ
  exact (barTensor M N).cls_congr _ _
    (LinearMap.congr_fun (barMapFirst_barMapV (M := M) (M' := M)
      (fun c => Z.act c r) (L := N) (L' := N)
      (fun c => ((operator F L disj i s).app c).f)) x).symm

/-- Restrict the whole ring action to one fixed-string coefficient group. -/
def onString (i : ℕ) (s : Vertices C.Obj i) :
    A →+* Module.End k (classOperator F L disj M i s).range where
  toFun r := (Z.onCohomology _ r).restrict (Z.mem_range F L disj i s r)
  map_zero' := LinearMap.ext fun x => Subtype.ext
    (LinearMap.congr_fun (map_zero (Z.onCohomology _)) x.val)
  map_one' := LinearMap.ext fun x => Subtype.ext
    (LinearMap.congr_fun (map_one (Z.onCohomology _)) x.val)
  map_add' r t := LinearMap.ext fun x => Subtype.ext
    (LinearMap.congr_fun (map_add (Z.onCohomology _) r t) x.val)
  map_mul' r t := LinearMap.ext fun x => Subtype.ext
    (LinearMap.congr_fun (map_mul (Z.onCohomology _) r t) x.val)

/-- The symbol ring module used for the coefficient of a fixed string.
The scalar action can change the bigrading (X 2238–2243). -/
@[instance_reducible] def stringModule (i : ℕ) (s : Vertices C.Obj i) :
    Module A (classOperator F L disj M i s).range :=
  Module.compHom _ (Z.onString F L disj i s)

/-- A cap equation that is locally nilpotent at each right vertex remains
locally nilpotent on every fixed-string class, in all derived degrees.
There is no uniform exponent hypothesis (F 3022–3033, X 2241–2242). -/
theorem torsion_onString (i : ℕ) (s : Vertices C.Obj i) (r : A)
    (kill : ∀ c μ, ∃ m : ℕ,
      (mapTotalH (Z.act c r) (fun x => (Z.chain r c x).symm) ^ m) μ = 0)
    (x : (classOperator F L disj M i s).range) :
    ∃ m : ℕ, Z.onString F L disj i s (r ^ m) x = 0 := by
  let N := F.relativeLeftTerm L i
  obtain ⟨m, hm⟩ := barMapFirst_torsion M N (fun c => Z.act c r)
    (fun c y => (Z.chain r c y).symm) (Z.comm_d N r) kill x.val
  exact ⟨m, Subtype.ext ((LinearMap.congr_fun (map_pow (Z.onCohomology N) r m) x.val).trans hm)⟩

/-- An exact relation on the incident cap chains acts as zero on every
derived fixed-string coefficient. Apply to the shifted product minus one
once its geometric cap comparison has been supplied (X 2235–2242). -/
theorem zero_onString (i : ℕ) (s : Vertices C.Obj i) {r : A} (h : ∀ c, Z.act c r = 0) :
    Z.onString F L disj i s r = 0 := by
  let N := F.relativeLeftTerm L i
  have chain : Z.onChains N r = 0 :=
    (barMapFirst_congr (M := M) (M' := M) (fun c x => LinearMap.congr_fun (h c) x) N).trans
      (barMapFirstLinear M M N).map_zero
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  obtain ⟨z, hz, e⟩ := (barTensor M N).exists_cls x.val
  change Z.onCohomology N r x.val = 0
  rw [← e]
  apply (cls_eq_zero_iff_exists _ _ _).2
  exact ⟨0, (map_zero _).trans (LinearMap.congr_fun chain z).symm⟩

end EvenCapSymbols
end ExoticS4.DGCat.RelativeString
