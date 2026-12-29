(** * Completeness fails on contexts that leave entries open (Section 9.10)

    The context [<x|x> = 1, <y|y> = 1] says that [x] and [y] are units and
    nothing about the angle between them. Every model satisfies
    [[x] =_{1/2} [y]] ([units_half]), but no quantitative equation between
    [[x]] and [[y]] is derivable ([units_not_derivable]), whatever its
    index. So the rules in context are not complete on contexts that leave
    entries open ([ctx_incomplete]), as the end of Section 9.10 says: a
    derivation names one coupling, built from ket terms, for all models at
    once.

    The proof is an invariant of derivations. Read ket terms in the model
    [x ↦ e_0, y ↦ e_1] of [ℂ^2], where a ket term is its coefficient
    vector ([ufree]). Then every derivable [s =_ε t] has [⟦s⟧ = ⟦t⟧]
    there ([qeq_free]). The only rule that can break this is DIRAC, from
    [<[a], [a]> = <[b], [b]> = 1] and [<[a], [b]> = c]. These are
    derivable, so they hold in every model, in particular in
    [x, y ↦ e_0] ([ugen]), where [a] and [b] are multiples of [e_0]; so
    [c = 1], and [|<a|b>|^2 = 1] in the first model makes
    [a a^* = b b^*] there ([proj_dirac]). *)

From QOT Require Import Prelude Tensor QuantumStates PSD SymAsym Cost.
From QOT Require Import QuantumOptimalTransport LayeredGraphs GraphOperations.
From QOT Require Import GraphCost GraphOptimality.
From mathcomp Require Import boolp classical_sets.
From mathcomp.algebra_tactics Require Import ring lra.
From Stdlib Require Import Logic.FunctionalExtensionality.
From Template Require Import Signature QuantitativeTheory.
From Template Require Import DensityVectors DensityGraphs.
From Template Require Import DensityContext DensityContextDerived.
From Template Require Import DensityContextCompleteness.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Local Open Scope ring_scope.

(** ** Models of [<x|x> = 1, <y|y> = 1] in [ℂ^2] *)

Definition e0 : 'cV[C]_2 := delta_mx (ord0 : 'I_2) ord0.
Definition e1 : 'cV[C]_2 := delta_mx (ord_max : 'I_2) ord0.

(** [x ↦ e_0, y ↦ e_1]: a ket term is its coefficient vector. *)
Definition ufree (z : xy) : 'cV[C]_2 := if z is vx then e0 else e1.

(** [x ↦ e_0, y ↦ g e_0]. *)
Definition ugen (g : C) (z : xy) : 'cV[C]_2 := if z is vx then e0 else g *: e0.

Lemma cdot2 (u v : 'cV[C]_2) :
  cdot u v = conjC (u ord0 ord0) * v ord0 ord0 + conjC (u ord_max ord0) * v ord_max ord0.
Proof.
rewrite /cdot !mxE !big_ord_recr big_ord0 /= add0r !mxE.
by have -> : widen_ord (leqnSn 1) ord_max = ord0 :> 'I_2 by apply: val_inj.
Qed.

Local Notation a0 a := (kev ufree a ord0 ord0).
Local Notation a1 a := (kev ufree a ord_max ord0).

Lemma kev_ugen g (a : kterm xy) : kev (ugen g) a = (a0 a + g * a1 a) *: e0.
Proof.
elim/kterm_ind: a => [[] | | c a IH | a b IHa IHb].
- by rewrite !kev_var /= !mxE /= mulr0 addr0 scale1r.
- by rewrite !kev_var /= !mxE /= mulr1 add0r.
- by rewrite !kev_zero !mxE mulr0 addr0 scale0r.
- by rewrite !kev_scale IH !mxE scalerA; congr (_ *: _); ring.
- rewrite !kev_add IHa IHb !mxE -scalerDl; congr (_ *: _); ring.
Qed.

Lemma cdot_ugen g (a b : kterm xy) :
  cdot (kev (ugen g) a) (kev (ugen g) b) =
  conjC (a0 a + g * a1 a) * (a0 b + g * a1 b).
Proof. by rewrite !kev_ugen cdot2 !mxE /= !mulr1 !mulr0 addr0. Qed.

Lemma ufree_preserves : preserves (G := ctx_units) (M := dmodel 2) ufree.
Proof.
by move=> [] [] c [//= _ ->]; rewrite cdot2 !mxE /= !mulr0 ?addr0 ?add0r mulr1 rmorph1.
Qed.

Lemma ugen_preserves g : conjC g * g = 1 ->
  preserves (G := ctx_units) (M := dmodel 2) (ugen g).
Proof.
move=> Hg [] [] c [//= _ ->]; rewrite cdot2 !mxE /=.
  by rewrite !mulr0 addr0 mulr1 rmorph1.
by rewrite !mulr1 !mulr0 addr0.
Qed.

Definition ifree := Interpretation ufree_preserves.

Lemma conj1_1 : conjC (1 : C) * 1 = 1.
Proof. by rewrite mulr1 rmorph1. Qed.

Definition ione := Interpretation (ugen_preserves conj1_1).

(** Two units with [|<u|v>|^2 = 1] have the same projector: [v - <u|v> u]
    has norm [1 - |<u|v>|^2 = 0], so [v = <u|v> u]. *)
Lemma proj_overlap n (u v : 'cV[C]_n) :
  cdot u u = 1 -> cdot v v = 1 -> cdot u v * conjC (cdot u v) = 1 ->
  proj u = proj v.
Proof.
move=> Hu Hv Huv; set l := cdot u v in Huv.
have Hw : cdot (v - l *: u) (v - l *: u) = 0.
  rewrite -scaleNr cdotDl !cdotDr !cdotZl !cdotZr Hu Hv (cdot_conj u v) -/l rmorphN /=.
  by transitivity (1 - l * conjC l); [ring | rewrite Huv subrr].
move/eqP: (cdot_eq0 Hw); rewrite subr_eq0 => /eqP ->.
by rewrite projZ Huv scale1r.
Qed.

(** The two kets of a derivable DIRAC have the same projector in [ufree].
    In [x, y ↦ e_0] every ket is a multiple of [e_0], so the premises
    force [c = 1], and then [|<a|b>|^2 = 1] in [ufree]. *)
Lemma proj_dirac (a b : kterm xy) (c : R) :
  dconsequence ctx_units (HsJ (sket a) (sket a) 1) ->
  dconsequence ctx_units (HsJ (sket b) (sket b) 1) ->
  dconsequence ctx_units (HsJ (sket a) (sket b) c%:C) ->
  proj (kev ufree a) = proj (kev ufree b).
Proof.
move=> Ha Hb Hab.
have unit (s : kterm xy) n (iota : interpretation ctx_units (dmodel n)) :
    dconsequence ctx_units (HsJ (sket s) (sket s) 1) ->
    cdot (kev iota s) (kev iota s) = 1.
  by move=> H; apply: unit_of_hsl; exact: H n iota.
have Hc : c%:C = 1.
  have Ua := unit a 2 ione Ha; have Ub := unit b 2 ione Hb.
  rewrite cdot_ugen in Ua; rewrite cdot_ugen in Ub.
  have /= <- := Hab 2 ione; rewrite hsl_proj cdot_ugen rmorphM /= conjCK.
  move: (a0 a + 1 * a1 a) (a0 b + 1 * a1 b) Ua Ub => A B Ua Ub.
  by transitivity ((conjC A * A) * (conjC B * B)); [ring | rewrite Ua Ub mulr1].
apply: proj_overlap; [exact: unit a 2 ifree Ha | exact: unit b 2 ifree Hb |].
by rewrite -hsl_proj -Hc; exact: Hab 2 ifree.
Qed.

(** ** The invariant *)

Definition qinv (phi : judg xy) : Prop :=
  if phi is SQEqJ _ s t then sev ufree s = sev ufree t else True.

Lemma qeq_free (phi : judg xy) : cderives ctx_units phi -> qinv phi.
Proof.
elim=> {phi} [x0 y0 l _ | k a | k a b _ _ | k a b c _ _ _ _ | f args args' _ _
  | k l a a' b b' _ _ _ _ _ _ | e e' s t _ _ IH | e s s' t t' Hs _ _ IH Ht _
  | P psi0 HR Hder IH] //.
- (* LA *)
  have {}Hs := ctx_sound Hs; have {}Ht := ctx_sound Ht.
  have /= -> := Hs 2 ifree.
  have /= <- := Ht 2 ifree.
  exact IH.
have Hc psi : P psi -> dconsequence ctx_units psi.
  by move=> /Hder; exact: ctx_sound.
case: HR Hder IH Hc => //=; try by case.
- (* DIRAC *)
  move=> a b c _ _ Hc; rewrite !sev_ket.
  exact: proj_dirac (Hc _ (Or31 _ _ erefl)) (Hc _ (Or32 _ _ erefl)) (Hc _ (Or33 _ _ erefl)).
- (* MIX *)
  move=> p e e' s t s' t' p01 _ IH _.
  rewrite !sev_mix //.
  by rewrite (IH _ (or_introl erefl)) (IH _ (or_intror erefl)).
- (* COH *)
  move=> m f g w e c _ _ _ IH _; rewrite !sev_sum; apply: eq_bigr => k _.
  have /= := IH _ (Or41 _ _ _ (ex_intro _ k erefl)); rewrite !sev_ket => Hk.
  by rewrite !kev_scale !projZ Hk.
Qed.

(** ** No coupling of [[x]] and [[y]] is derivable *)

Theorem units_not_derivable (e : R) :
  ~ cderives ctx_units (SQEqJ e (sket x) (sket y)).
Proof.
move=> /qeq_free /=; rewrite !sev_ket !kev_var /= => /matrixP /(_ ord0 ord0).
by rewrite /proj !mxE !big_ord1 !mxE /= mul0r mul1r rmorph1 => /eqP; rewrite oner_eq0.
Qed.

(** The rules in context are sound, but not complete on contexts that
    leave entries open. *)
Corollary ctx_incomplete :
  ~ (forall (G : ctx) (phi : judg (cvar G)), dconsequence G phi -> cderives G phi).
Proof. by move=> H; exact: units_not_derivable (H ctx_units _ units_half). Qed.
