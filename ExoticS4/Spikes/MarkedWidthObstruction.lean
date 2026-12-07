module

public import ExoticS4.Paper.SewingWidthSupport
public import ExoticS4.Lib.Homological.DGCat.WidthCounit

/-!
# A test for the geometric hypotheses of the width theorem

The marked presentation equivalence and collar geometry determine the widths,
but the dg Hom complexes and the cap modules are independent fields. On the
same tuples give every width-zero object the zero vector space and the other
objects the ground field. Two caps represented by a positive tuple then detect
its identity in the full sewing (X l.2023–2038, 2224–2244).
-/

public section

namespace ExoticS4.Spikes.MarkedWidthObstruction

open GComplex DGCat TensorProduct

variable {k : Type} [Field k]

set_option allowUnsafeReducibility true in
attribute [local reducible] GComplex.ofModule

private def ordinaryBilinear {U V W : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module k U] [Module k V] [Module k W] (f : U →ₗ[k] V →ₗ[k] W) :
    GComplex.Hom ((ofModule (k := k) U).tensor (ofModule V)) (ofModule W) where
  f := TensorProduct.lift f
  comm := TensorProduct.ext' fun x y => by
    change TensorProduct.lift f ((0 : U) ⊗ₜ[k] y + x ⊗ₜ[k] (0 : V)) = 0
    simp
  deg_le h q _ hz := tensorDeg_le (ofModule U) (ofModule V)
    (S := ((ofModule (k := k) W).deg h q).comap (TensorProduct.lift f))
    (fun i j x y hx hy => by
      by_cases h₀ : i = 0 ∧ j = 0
      · by_cases h₁ : h - i = 0 ∧ q - j = 0
        · obtain ⟨rfl, rfl⟩ : h = 0 ∧ q = 0 := by omega
          exact mem_ofModule_deg_zero (k := k) W (TensorProduct.lift f (x ⊗ₜ[k] y))
        · simpa only [eq_zero_of_mem_ofModule_deg V h₁ hy, tmul_zero] using
            (zero_mem (((ofModule (k := k) W).deg h q).comap (TensorProduct.lift f)))
      · simpa only [eq_zero_of_mem_ofModule_deg U h₀ hx, zero_tmul] using
          (zero_mem (((ofModule (k := k) W).deg h q).comap (TensorProduct.lift f)))) hz

/-- Functions on a subsingleton give a copy of the field exactly on the
omitted objects (X l.2027–2028). -/
private abbrev Fiber {I : Type} (keep : I → Prop) (a : I) := PLift (¬ keep a) → k

private def testCategory {I : Type} (keep : I → Prop) : DGCat k where
  Obj := I
  Hom a b := ofModule (Fiber (k := k) keep a →ₗ[k] Fiber (k := k) keep b)
  comp a b c := ordinaryBilinear (LinearMap.llcomp k (Fiber keep a) (Fiber keep b) (Fiber keep c))
  id _ := LinearMap.id
  id_deg _ := mem_ofModule_deg_zero _ _
  id_closed _ := rfl
  id_comp _ _ _ := rfl
  comp_id _ _ _ := rfl
  assoc _ _ _ _ _ _ _ := rfl

private theorem retained_acyclic {I : Type} (keep : I → Prop) (a b : I) (hb : keep b) :
    ((testCategory (k := k) keep).Hom a b).Acyclic :=
  acyclic_of_cycles_bound fun _ _ => ⟨0, LinearMap.ext fun _ => funext fun i => (i.down hb).elim⟩

private theorem omitted_id {I : Type} (keep : I → Prop) (a : I) (ha : ¬ keep a) :
    let C := testCategory (k := k) keep
    (C.Hom a a).cls (C.id a) (C.id_closed a) ≠ 0 := fun h =>
  let ⟨_, he⟩ := (cls_eq_zero_iff_exists _ _ _).mp h
  zero_ne_one (congrFun (LinearMap.congr_fun he (fun _ => (1 : k))) ⟨ha⟩)

variable [CharZero k] {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂} {T : ThomModel}
    {F : FaceTheory k K.o K.cutY T} {pin : MatchedPin k K.bars}
    {Y : SweepFaceGeometry F} {P : InitialPageMarking K pin T}

/-- Keep the actual slots, cuff charts and marked presentations. Place the
representable caps at the chosen tuple in the test category (X l.2025–2038). -/
noncomputable def testSewing (S : MarkedInitialSewing Y P) (a : S.localized.Obj) :
    MarkedInitialSewing Y P :=
  let C := testCategory (k := k) S.Zero
  { S with localized := C, presentation := S.presentation, pos := C.coyoneda a, neg := C.yoneda a }

/-- The original object labels index the test category (X l.2025–2028). -/
noncomputable def testIndex (S : MarkedInitialSewing Y P) (a : S.localized.Obj) :
    S.localized.Obj ≃ (testSewing S a).localized.Obj :=
  S.presentation.trans (testSewing S a).presentation.symm

/-- Every slot and cuff contributes the same width on each original tuple
(X l.2025–2028, 2223). -/
theorem testSewing_totalWidth (S : MarkedInitialSewing Y P) (a b : S.localized.Obj) :
    (testSewing S a).totalWidth (testIndex S a b) = S.totalWidth b :=
  congrArg S.totalWidth (S.presentation.symm_apply_apply b)

/-- If even one tuple is omitted, the marked sewing interface admits a model
with precisely the same widths for which the identity class has no preimage
from width zero. The support exclusion at X l.2233–2244 needs the geometric
Hom and cap relations. -/
theorem testSewing_not_quasiIso (S : MarkedInitialSewing Y P) (a : S.localized.Obj)
    (ha : ¬ S.Zero a) : ¬ (testSewing S a).zeroIncl.QuasiIso := fun h =>
  let B := testSewing S a
  let C := testCategory (k := k) S.Zero
  let ζ := (C.Hom a a).cls (C.id a) (C.id_closed a)
  let u := yonedaUnit (C.coyoneda a) a
  have hzero : B.Wzero.Acyclic :=
    barTensor_acyclic _ _ fun b => retained_acyclic S.Zero a b.val b.property
  let ⟨ξ, hξ⟩ := h.2 (u.mapH ζ)
  omitted_id S.Zero a ha ((yonedaUnit_quasiIso (C.coyoneda a) a).1
    (hξ.symm.trans ((congrArg B.zeroIncl.mapH (hzero ξ)).trans
      ((map_zero B.zeroIncl.mapH).trans (map_zero u.mapH).symm))))

/-- The cap cofiber at the omitted tuple actually has nonempty field support
(X l.2238–2244). This uses the co-Yoneda comparison with the marked map. -/
theorem testSewing_cofiber_support_nonempty (S : MarkedInitialSewing Y P) (a : S.localized.Obj)
    (ha : ¬ S.Zero a) :
    let B := testSewing S a
    let J := B.localized.fullInclusion B.Zero
    (Module.support k ((J.relativeRemainder B.neg 1).obj (testIndex S a a)).H).Nonempty := by
  let B := testSewing S a
  let J := B.localized.fullInclusion B.Zero
  let q := J.representableConeComparison B.neg a
  change (Module.support k ((J.relativeRemainder B.neg 1).obj
    (S.presentation.symm (S.presentation a))).H).Nonempty
  rw [S.presentation.symm_apply_apply]
  exact Set.ne_empty_iff_nonempty.mp fun h =>
    testSewing_not_quasiIso S a ha (B.zeroIncl.quasiIso_of_acyclic_cone fun ξ =>
      (J.representableConeComparison_quasiIso B.neg a).1
        (((Module.support_eq_empty_iff (R := k)).mp h).elim (q.mapH ξ) (q.mapH 0)))

/-- At an occupied successor tuple of the countermodel the two extended
caps have nonvanishing derived pairing in *every* geometric width quotient.
The failure at X 2238–2244 survives choosing the dg quotient. -/
theorem exists_occupied_nonacyclic_quotients (S : MarkedInitialSewing Y P) (a : S.localized.Obj)
    (ha : ¬ S.Zero a) :
    let B := testSewing S a
    ∃ n, (∃ x, B.widthIndex x = n + 1) ∧
      ∀ V : B.GeometricWidthQuotient n, ¬ (barTensor V.pos V.neg).Acyclic := by
  let B := testSewing S a
  have bad : ∃ n : ℕ, ¬ (fullBarMap B.pos B.neg (P := fun x => B.widthIndex x ≤ n)
      (Q := fun x => B.widthIndex x ≤ n+1) (fun _ h => h.trans (Nat.le_succ n))).QuasiIso := by
    by_contra! h
    exact testSewing_not_quasiIso S a ha (B.zeroIncl_quasiIso_of_tupleSteps h)
  obtain ⟨n, fails⟩ := bad
  refine ⟨n, ?_, fun V h => fails (V.step_quasiIso h)⟩
  by_contra! missing
  exact fails (fullBarMap_quasiIso_of_iff _ _ _ fun x =>
    ⟨fun h => h.trans (Nat.le_succ n), fun h => Nat.le_of_lt_succ (lt_of_le_of_ne h (missing x))⟩)

/-- No positive site at this tuple can carry all four signed readings and
the matched-prime comparison, for any collar theories or quotient model.
The quantifiers isolate the obstruction inside the marked interface (X 2233–2244). -/
theorem exists_occupied_without_signed_strings (S : MarkedInitialSewing Y P) (a : S.localized.Obj)
    (ha : ¬ S.Zero a) :
    let B := testSewing S a
    ∃ n x, B.widthIndex x = n + 1 ∧ ∀ (i : B.WidthSite), 0 < B.widthTuple x i →
      ∀ (V : B.GeometricWidthQuotient n) (E : SweepTheory k F Y)
        (pages : ∀ j, SweepTheory k (P.face j) (P.geometry j)),
        IsEmpty (MarkedInitialSewing.SignedWidthStrings V i E pages) := by
  let B := testSewing S a
  obtain ⟨n, ⟨x,hx⟩, bad⟩ := exists_occupied_nonacyclic_quotients S a ha
  exact ⟨n, x, hx, fun i pos V _ _ => ⟨fun signed => bad V (signed.acyclic (fun y hy =>
    (congrFun (B.widthTuple_eq_of_widthIndex_eq (hy.trans hx.symm)) i).symm ▸ pos))⟩⟩

end ExoticS4.Spikes.MarkedWidthObstruction
