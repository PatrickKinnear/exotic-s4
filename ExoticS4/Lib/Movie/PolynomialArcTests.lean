module

public import ExoticS4.Lib.Movie.FlagSourceJetTransversality
public import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod

/-!
# Projected polynomial jets along moving source arcs

At a branch or a tangency one can test the derivatives along an immersed
source curve. Its base point, tangent and higher derivatives are configuration
variables. The coefficients live on ambient space-time (F l.587–601).
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.PolynomialArc

open Function Set Filter MeasureTheory TauCeti ContinuousLinearMap
open scoped ContDiff Topology

variable {ι X Y : Type*} [Fintype ι]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {k m r d : ℕ}

local notation "E" => EuclideanSpace ℝ ι
local notation "P" => (Fin m → FlagPolynomialCoefficients ι d)
local notation "J" => Fin (k + 1)
local notation "D" => (J → Fin m → Fin (r + 1) → ℝ)

/-- The derivatives of the supported displacement along each physical arc,
with all directions and all sites evaluated at the same coefficient (F l.596–601). -/
def samples (r d : ℕ) (b : E → ℝ) (z : J → X × ℝ → E) (x : X) :
    (Fin m → FlagPolynomialCoefficients ι d) →L[ℝ] (J → Fin m → Fin (r + 1) → ℝ) :=
  pi fun i => pi fun j => pi fun n =>
    (iteratedDeriv n.val (fun t => flagPolynomialEval d b (z i (x, t))) 0).comp (proj j)

private theorem samples_apply {b : E → ℝ} (hb : ContDiff ℝ ∞ b)
    {z : J → X × ℝ → E} (hz : ∀ i, ContDiff ℝ ∞ (z i)) (x : X) (a : P)
    (i : J) (j : Fin m) (n : Fin (r + 1)) :
    samples r d b z x a i j n =
      iteratedDeriv n.val (fun t => flagPolynomialEval d b (z i (x, t)) (a j)) 0 :=
  (iteratedFDeriv_clm_apply_const_apply (((contDiff_flagPolynomialEval d hb).comp (hz i)).comp
    (contDiff_const.prodMk contDiff_id)) (by simp : (n.val : ℕ∞ω) ≤ ∞)).symm

private theorem line_jet (w : Fin (r + 1) → ℝ) :
    ∃ j : SymmetricJet ℝ ℝ ℝ r, ∀ n, SymmetricJet.toJets ℝ ℝ ℝ r j n (fun _ => 1) = w n :=
  let A (n : Fin (r + 1)) := w n • ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin n.val) ℝ
  have sym : A ∈ symmetricJets ℝ ℝ ℝ r := mem_symmetricJets.mpr fun n v σ => by
    simp [A, ContinuousMultilinearMap.mkPiAlgebra_apply, Equiv.prod_comp]
  ⟨SymmetricJet.mk A sym, fun n => by simp [A, SymmetricJet.toJets_mk,
    ContinuousMultilinearMap.mkPiAlgebra_apply]⟩

/-- Even when the arcs vary with their configuration, the common ambient
coefficients prescribe their full scalar jets at each tuple of distinct active
centres. The cutoff may be in its transition region (F l.596–601). -/
theorem surjective_samples {b : E → ℝ} (hb : ContDiff ℝ ∞ b)
    {z : J → X × ℝ → E} (hz : ∀ i, ContDiff ℝ ∞ (z i)) (x : X)
    (budget : r + (r + 1) * k ≤ d) (sep : Injective (fun i => z i (x, 0)))
    (active : ∀ i, b (z i (x, 0)) ≠ 0)
    (imm : ∀ i, Injective (fderiv ℝ (fun t => z i (x, t)) 0)) :
    Surjective (samples (m := m) r d b z x) := fun w =>
  let e (i : J) (t : ℝ) := z i (x, t)
  have he (i : J) : ContDiff ℝ ∞ (e i) := (hz i).comp (contDiff_const.prodMk contDiff_id)
  let T i j := (line_jet (w i j)).choose
  let lifts i j := surjective_immersedFlagJetPullback r (he i).contDiffAt (imm i) (T i j)
  let ⟨a, ha⟩ := surjective_flagConfigurationJets (m := m) budget hb (fun i => e i 0)
    sep active (fun i j => (lifts i j).choose)
  ⟨a, funext fun i => funext fun j => funext fun n =>
    have hj := flagSourcePullback_derivatives (r := r) e (fun _ => 0) hb a i j (he i).contDiffAt
    have eqn := congrArg (fun f : (n : Fin (r + 1)) → ℝ [×n.val]→L[ℝ] ℝ => f n (fun _ => 1)) hj
    have pull : flagSourcePullback r e (fun _ => 0)
        (flagConfigurationJets r d b (fun i => e i 0) a) i j = T i j :=
      by rw [ha]; exact (lifts i j).choose_spec
    (samples_apply hb hz x a i j n).trans (eqn.symm.trans
      ((congrArg (fun h => SymmetricJet.toJets ℝ ℝ ℝ r h n (fun _ => 1)) pull).trans
        ((line_jet (w i j)).choose_spec n)))⟩

/-- Derivatives along the arc vary smoothly with the configuration (F l.596–601). -/
theorem smooth_arc_derivative {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {g : X × ℝ → B} (hg : ContDiff ℝ ∞ g) (n : ℕ) :
    ContDiff ℝ ∞ (fun x => iteratedDeriv n (fun t => g (x, t)) 0) :=
  let read := ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => X × ℝ) B (fun _ => (0, 1))
  have h : ContDiff ℝ ∞ (fun x : X => read (iteratedFDeriv ℝ n g (x, 0))) :=
    read.contDiff.comp ((hg.iteratedFDeriv_right (by simp)).comp
      (contDiff_id.prodMk contDiff_const))
  (show (fun x : X => read (iteratedFDeriv ℝ n g (x, 0))) = _ from funext fun x =>
    (congrArg (fun f : ℝ [×n]→L[ℝ] B => f (fun _ => 1))
    (hg.contDiffAt.iteratedFDeriv_prod_right (p := x) (x := 0) n (by simp))).symm) ▸ h

/-- The projected derivatives include the original sheet and all three physical
displacement components when `m = 3` (F l.596–601). -/
def displacedJets (r d : ℕ) (b : E → ℝ) (z : J → X × ℝ → E)
    (f : J → Fin m → X × ℝ → ℝ) (a : Fin m → FlagPolynomialCoefficients ι d) (x : X) :
    J → Fin m → Fin (r + 1) → ℝ := fun i j n =>
  iteratedDeriv n.val (fun t => f i j (x, t) + flagPolynomialEval d b (z i (x, t)) (a j)) 0

/-- Parametric Sard for affine tests of the actual derivatives on immersed
source arcs. Frozen companion data can enter as the moving target. The source
arc itself may depend on all the configuration variables (F l.596–601). -/
theorem ae_regular_arcRows [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    {b : E → ℝ} (hb : ContDiff ℝ ∞ b) {z : J → X × ℝ → E}
    (hz : ∀ i, ContDiff ℝ ∞ (z i)) {f : J → Fin m → X × ℝ → ℝ}
    (hf : ∀ i j, ContDiff ℝ ∞ (f i j)) (U : Set X) (budget : r + (r + 1) * k ≤ d)
    (sep : ∀ x ∈ U, Injective (fun i => z i (x, 0))) (active : ∀ x ∈ U, ∀ i, b (z i (x, 0)) ≠ 0)
    (imm : ∀ x ∈ U, ∀ i, Injective (fderiv ℝ (fun t => z i (x, t)) 0))
    (L : X → D →L[ℝ] Y) (smooth : ContDiff ℝ ∞ (fun q : X × D => L q.1 q.2))
    (onto : ∀ x ∈ U, Surjective (L x)) {target : X → Y} (ht : ContDiff ℝ ∞ target) :
    ∀ᵐ a : P ∂Measure.addHaar, ∀ x ∈ U,
      let row := fun y => L y (displacedJets r d b z f a y) - target y
      row x = 0 → Surjective (fderiv ℝ row x) := by
  let base (x : X) : D := fun i j n => iteratedDeriv n.val (fun t => f i j (x, t)) 0
  let F (q : X × P) := L q.1 (base q.1 + samples r d b z q.1 q.2) - target q.1
  have phys (a : P) (x : X) : displacedJets r d b z f a x = base x + samples r d b z x a :=
    funext fun i => funext fun j => funext fun n => (iteratedDeriv_add
      (((hf i j).comp (contDiff_const.prodMk contDiff_id)).contDiffAt.of_le (by simp))
      (((((contDiff_flagPolynomialEval d hb).comp (hz i)).comp
        (contDiff_const.prodMk contDiff_id)).clm_apply contDiff_const).contDiffAt.of_le
          (by simp))).trans (congrArg (_ + ·) (samples_apply hb hz x a i j n).symm)
  have sb : ContDiff ℝ ∞ base := contDiff_pi.mpr fun i => contDiff_pi.mpr fun j =>
    contDiff_pi.mpr fun n => smooth_arc_derivative (hf i j) n.val
  have ss : ContDiff ℝ ∞ (fun q : X × P => samples r d b z q.1 q.2) :=
    contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => contDiff_pi.mpr fun n =>
      ((smooth_arc_derivative ((contDiff_flagPolynomialEval d hb).comp (hz i)) n.val).comp
        contDiff_fst).clm_apply ((contDiff_apply ℝ _ j).comp contDiff_snd)
  have sF : ContDiff ℝ ∞ F :=
    (smooth.comp (contDiff_fst.prodMk ((sb.comp contDiff_fst).add ss))).sub
    (ht.comp contDiff_fst)
  have subm (q : X × P) (hq : q.1 ∈ U) : Surjective (fderiv ℝ F q) :=
    let T := (L q.1).comp (samples r d b z q.1)
    have eqn : (fun a => F (q.1, a)) = fun a => L q.1 (base q.1) + T a - target q.1 :=
      funext fun _ => congrArg (· - _) (map_add _ _ _)
    have ds : fderiv ℝ (fun a => F (q.1, a)) q.2 = T :=
      eqn ▸ (((T.hasFDerivAt.const_add _).sub_const _).fderiv)
    Surjective.of_comp (g := inr ℝ X P) (show Surjective ((fderiv ℝ F q).comp (inr ℝ X P)) from
      (fderiv_slice_right (sF.differentiable (by simp) q)) ▸ ds.symm ▸
        (onto _ hq).comp (surjective_samples hb hz _ budget (sep _ hq) (active _ hq) (imm _ hq)))
  have reg := ae_isRegularParameterOn Measure.addHaar (f := F) (U := U ×ˢ univ) (c := 0)
    (fun _ _ _ => sF.contDiffAt) (fun q hq _ => subm q hq.1) (by simp)
  exact reg.mono fun a ha x hx => by
    simp only [phys]
    exact fun h => (fderiv_slice_left (sF.differentiable (by simp) (x, a))).symm ▸
      (isRegularParameterOn_iff.mp ha) x ⟨hx, trivial⟩ h

end ExoticS4.Movie.PolynomialArc
