module

public import ExoticS4.Lib.Homological.DGCat.WidthCounit
public import ExoticS4.Lib.Strict.BarUnitEquivalences
public import ExoticS4.Lib.Strict.BarCoherence

/-!
# Adjoining contractions on a nested full subcategory

In the diagonal triangle of X 2224–2228, a word with no contraction is an
original morphism. A contraction at an old object inserts its identity as
the new outermost bar factor. We use the unnormalized bar, so this also
acts on words which already contain identities.
-/

@[expose] public noncomputable section

namespace ExoticS4.DGCat.WidthWords

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxSynthPendingDepth 16

open Strict Bimodule GComplex TensorProduct

variable {k : Type} [CommRing k] {C : DGCat k} {P Q : C.Obj → Prop}
    (j : ∀ c, P c → Q c)

local notation "𝒪" => C.fullSubcategory P
local notation "𝒟" => C.fullSubcategory Q
local notation "𝒥" => fullSubcategoryMap (C := C) j
local notation "𝒲" => DGFunctor.widthCofiber 𝒥 (diagonal 𝒟)
local notation "ℒ" => fun a => DGFunctor.restrictLeft 𝒥 (DGCat.yoneda 𝒟 a)

/-- Original morphisms are the zero-contraction summand (X 2227). -/
abbrev original (a b : (𝒟).Obj) := (((𝒥).widthCounit (diagonal 𝒟)).cofiberIncl.app a b)

/-- The specified old identity insertion on the actual word complex (X 2227).
On the original summand it gives the first separator. On a nonempty word
it prepends a separator to the existing string. -/
def insert (a : (𝒟).Obj) (c : (𝒪).Obj) :
    ((𝒲).obj a ((𝒥).obj c)).V →ₗ[k] ((𝒲).obj a ((𝒥).obj c)).V :=
  Bimodule.splitConeContraction ((𝒥).relativeAugApp ((𝒟).yoneda a) ((𝒥).obj c))
    ((𝒥).relativeAugSection ((𝒟).yoneda a) c) (coyonedaK (ℒ a) c)

private theorem oldRepresentable (c : (𝒪).Obj) :
    (𝒥).restrictRight ((𝒟).coyoneda ((𝒥).obj c)) = (𝒪).coyoneda c := by
  simp only [DGFunctor.restrictRight, fullSubcategoryMap, coyoneda, GComplex.Hom.id,
    TensorProduct.map_id, LinearMap.comp_id, fullSubcategory]

private theorem oldDiff (a : (𝒟).Obj) (c : (𝒪).Obj) :
    (barTensor ((𝒥).restrictRight ((𝒟).coyoneda ((𝒥).obj c))) (ℒ a)).d =
      (barTensor ((𝒪).coyoneda c) (ℒ a)).d :=
  eq_of_heq (show HEq _ _ from
    (fun {M N : (𝒪).RightModule} (e : M = N) =>
      show HEq (barTensor M (ℒ a)).d (barTensor N (ℒ a)).d from e ▸ HEq.rfl)
      (oldRepresentable j c))

private theorem oldAug (a : (𝒟).Obj) (c : (𝒪).Obj) (z) :
    (((𝒥).widthCounit (diagonal 𝒟)).app a ((𝒥).obj c)).f z = (coyonedaAug (ℒ a) c).f z :=
  LinearMap.congr_fun (barTensor_ext (M := (𝒪).coyoneda c) (L := ℒ a) fun
    | 0, y => LinearMap.congr_fun (layerW_ext (M := (𝒪).coyoneda c) (W := (ℒ a).obj)
        (f := (((𝒥).widthCounit (diagonal 𝒟)).app a ((𝒥).obj c)).f ∘ₗ
          barLayerIncl ((𝒪).coyoneda c) (ℒ a) 0)
        (g := (coyonedaAug (ℒ a) c).f ∘ₗ barLayerIncl ((𝒪).coyoneda c) (ℒ a) 0)
        fun d f x => ((𝒥).widthCounit_diagonal_pair a ((𝒥).obj c) d f x).trans
          ((coyonedaAugV_incl (ℒ a) c 0 _).trans (coyonedaAug0_gen (ℒ a) c d f x)).symm) y
    | s+1, y => ((𝒥).relativeAugApp_succ ((𝒟).yoneda a) ((𝒥).obj c) s y).trans
        (coyonedaAug_incl_succ (ℒ a) c s y).symm) z

/-- The differential of the adjoined contraction is the identity on *all*
words ending at this old object (X 2227). -/
theorem d_insert (a : (𝒟).Obj) (c : (𝒪).Obj) (z) :
    ((𝒲).obj a ((𝒥).obj c)).d (insert j a c z) + insert j a c (((𝒲).obj a ((𝒥).obj c)).d z) = z :=
  Bimodule.splitConeContraction_spec ((𝒥).relativeAugApp ((𝒟).yoneda a) ((𝒥).obj c))
    ((𝒥).relativeAugSection ((𝒟).yoneda a) c) (coyonedaK (ℒ a) c)
    ((𝒥).relativeAug_section ((𝒟).yoneda a) c)
    (fun y => (oldAug j a c _).trans (Bimodule.coyonedaAug_K (ℒ a) c y))
    (fun y => (congrArg₂ (fun x y : (barTensor ((𝒪).coyoneda c) (ℒ a)).V => x + y)
      (LinearMap.congr_fun (oldDiff j a c) _)
      (congrArg (coyonedaK (ℒ a) c) (LinearMap.congr_fun (oldDiff j a c) y))).trans
      ((coyonedaK_spec (ℒ a) c y).trans (congrArg
        (fun t => @Sub.sub (barTensor ((𝒪).coyoneda c) (ℒ a)).V _ y ((coyonedaUnit (ℒ a) c).f t))
        (oldAug j a c y).symm))) z

end ExoticS4.DGCat.WidthWords
