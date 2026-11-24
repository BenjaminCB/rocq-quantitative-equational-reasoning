(** * Completeness fails on contexts that leave entries open (Section 9.10)

    The context [<x|x> = 1, <y|y> = 1] says that [x] and [y] are units and
    nothing about the angle between them. Every model satisfies
    [[x] =_{1/2} [y]] ([units_half]), but no quantitative equation between
    [[x]] and [[y]] is derivable ([units_not_derivable]), whatever its
    index. So the rules in context are not complete on contexts that leave
    entries open ([ctx_incomplete]), as the end of Section 9.10 says: a
    derivation names one coupling, built from ket terms, for all models at
    once. [DensityContextSplit.v] adds reasoning by cases on inner
    products, which restores completeness.

    The proof is an invariant of derivations. Read ket terms in the model
    [x ↦ e_0, y ↦ e_1] of [ℂ^2], where a ket term is its coefficient
    vector ([ufree]). Then every derivable [s =_ε t] has [⟦s⟧ = ⟦t⟧]
    there ([qeq_free]). The only rule that can break this is DIRAC, from
    [<a|a> = <b|b> = 1] and [<a|b> = c]. These are derivable, so they hold
    in every model, in particular in [x, y ↦ e_0] and in
    [x ↦ e_0, y ↦ i e_0] ([ugen]). Comparing the three models gives
    [conj a_0 a_1 = conj b_0 b_1 = conj a_0 b_1 = conj a_1 b_0 = 0] for
    the coefficients, and then [a a^* = b b^*] ([proj_dirac]). *)

From QOT Require Import Prelude Tensor QuantumStates PSD SymAsym Cost.
From QOT Require Import QuantumOptimalTransport LayeredGraphs GraphOperations.
From QOT Require Import GraphCost GraphOptimality.
From mathcomp Require Import boolp classical_sets.
From mathcomp.algebra_tactics Require Import ring lra.
From Stdlib Require Import Logic.FunctionalExtensionality.
From Template Require Import Signature QuantitativeTheory.
From Template Require Import DensityTerms DensitySoundness.
From Template Require Import DensityContext DensityContextBasis.
From Template Require Import DensityContextCompleteness.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Local Open Scope ring_scope.

(** ** Three models of [<x|x> = 1, <y|y> = 1] in [ℂ^2] *)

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
elim: a => [[] | [|c|] args IH].
- by rewrite !kev_var /= !mxE /= mulr0 addr0 scale1r.
- by rewrite !kev_var /= !mxE /= mulr1 add0r.
- by rewrite kapp_zero !kev_zero !mxE mulr0 addr0 scale0r.
- by rewrite kapp_scale !kev_scale IH !mxE scalerA; congr (_ *: _); ring.
- rewrite kapp_add !kev_add IH IH !mxE -scalerDl; congr (_ *: _); ring.
Qed.

Lemma cdot_ugen g (a b : kterm xy) :
  cdot (kev (ugen g) a) (kev (ugen g) b) =
  conjC (a0 a + g * a1 a) * (a0 b + g * a1 b).
Proof. by rewrite !kev_ugen cdot2 !mxE /= !mulr1 !mulr0 addr0. Qed.

Lemma cdot_ufree (a b : kterm xy) :
  cdot (kev ufree a) (kev ufree b) = conjC (a0 a) * a0 b + conjC (a1 a) * a1 b.
Proof. exact: cdot2. Qed.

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

Lemma conji_i : conjC ('i : C) * 'i = 1.
Proof. by rewrite /= -[RHS]/(Complex 1 0); congr Complex; simpc. Qed.

Lemma conj1_1 : conjC (1 : C) * 1 = 1.
Proof. by rewrite mulr1 rmorph1. Qed.

Definition ione := Interpretation (ugen_preserves conj1_1).
Definition ii := Interpretation (ugen_preserves conji_i).

(** An inner product that is the same in the three models is the same
    for the mixed coefficients: [conj a_0 b_1 = conj a_1 b_0 = 0]. *)
Lemma ip_three (a b : kterm xy) c :
  dconsequence ctx_units (IpJ a b c) ->
  conjC (a0 a) * a1 b = 0 /\ conjC (a1 a) * a0 b = 0.
Proof.
move=> H.
have /= H0 := H 2 ifree; have /= H1 := H 2 ione; have /= Hi := H 2 ii.
rewrite cdot_ufree in H0; rewrite cdot_ugen in H1; rewrite cdot_ugen in Hi.
have ci : conjC ('i : C) = - 'i by apply/eqP; rewrite eq_complex /=; simpc.
rewrite -H0 !rmorphD !rmorphM /= rmorph1 in H1.
rewrite -H0 !rmorphD !rmorphM /= ci in Hi.
move: (a0 a) (a1 a) (a0 b) (a1 b) H1 Hi => A0 A1 B0 B1 H1 Hi.
(* the model [y ↦ e_0] gives [p + q = 0], the model [y ↦ i e_0] gives
   [i (p - q) = 0] *)
have E1 : conjC A0 * B1 + conjC A1 * B0 = 0.
  by rewrite -(subrr (conjC A0 * B0 + conjC A1 * B1)) -{1}H1; ring.
have Ei : 'i * (conjC A0 * B1 - conjC A1 * B0) = 0.
  rewrite -(subrr (conjC A0 * B0 + conjC A1 * B1)) -{1}Hi.
  have ii1 : ('i : C) * 'i = -1 by apply/eqP; rewrite eq_complex /=; simpc.
  have -> : forall z : C,
      (conjC A0 + - z * conjC A1) * (B0 + z * B1) - (conjC A0 * B0 + conjC A1 * B1) =
      z * (conjC A0 * B1 - conjC A1 * B0) - (z * z + 1) * (conjC A1 * B1).
    by move=> z; ring.
  by rewrite ii1 addNr mul0r subr0.
have i0 : ('i : C) != 0 by rewrite eq_complex /= negb_and oner_eq0 orbT.
move: Ei => /eqP; rewrite mulf_eq0 (negPf i0) /= subr_eq0 => /eqP Epq.
rewrite Epq in E1 *.
have E2 : 2%:R * (conjC A1 * B0) = 0 by rewrite mulr2n mulrDl !mul1r.
by move: E2 => /eqP; rewrite mulf_eq0 pnatr_eq0 /= => /eqP ->.
Qed.

(** Two units [a, b] of [ℂ^2] with [conj a_0 a_1 = conj b_0 b_1 = 0] and
    [conj a_0 b_1 = conj a_1 b_0 = 0] have the same projector: from
    [|a_0|^2 |b_1|^2 = |a_1|^2 |b_0|^2 = 0] follows
    [|a_0|^2 = |a_0|^2 |b_0|^2 = |b_0|^2], and so [|a_1|^2 = |b_1|^2]. *)
Lemma coeff_proj (A0 A1 B0 B1 : C) :
  conjC A0 * A1 = 0 -> conjC B0 * B1 = 0 ->
  conjC A0 * B1 = 0 -> conjC A1 * B0 = 0 ->
  conjC A0 * A0 + conjC A1 * A1 = 1 -> conjC B0 * B0 + conjC B1 * B1 = 1 ->
  [/\ A0 * conjC A0 = B0 * conjC B0, A0 * conjC A1 = B0 * conjC B1,
      A1 * conjC A0 = B1 * conjC B0 & A1 * conjC A1 = B1 * conjC B1].
Proof.
move=> Ha01 Hb01 Hab01 Hab10 Na Nb.
have Z1 : conjC A0 * A0 * (conjC B1 * B1) = 0.
  have := congr1 (fun z => z * conjC z) Hab01.
  by rewrite /= mul0r rmorphM /= conjCK => <-; ring.
have Z2 : conjC A1 * A1 * (conjC B0 * B0) = 0.
  have := congr1 (fun z => z * conjC z) Hab10.
  by rewrite /= mul0r rmorphM /= conjCK => <-; ring.
have E : conjC A0 * A0 = conjC B0 * B0.
  transitivity (conjC A0 * A0 * (conjC B0 * B0 + conjC B1 * B1)).
    by rewrite Nb mulr1.
  transitivity (conjC B0 * B0 * (conjC A0 * A0 + conjC A1 * A1)); last first.
    by rewrite Na mulr1.
  by rewrite mulrDr Z1 mulrDr [_ * (conjC A1 * A1)]mulrC Z2 !addr0 mulrC.
have E' : conjC A1 * A1 = conjC B1 * B1.
  by apply: (@addrI _ (conjC A0 * A0)); rewrite Na E Nb.
have Ha01' : A0 * conjC A1 = 0 by rewrite -[A0]conjCK -rmorphM /= Ha01 rmorph0.
have Hb01' : B0 * conjC B1 = 0 by rewrite -[B0]conjCK -rmorphM /= Hb01 rmorph0.
split.
- by rewrite mulrC E mulrC.
- by rewrite Ha01' Hb01'.
- by rewrite mulrC Ha01 mulrC Hb01.
- by rewrite mulrC E' mulrC.
Qed.

(** The coefficient matrices of the two kets of a derivable DIRAC agree. *)
Lemma proj_dirac (a b : kterm xy) c :
  dconsequence ctx_units (IpJ a a 1) -> dconsequence ctx_units (IpJ b b 1) ->
  dconsequence ctx_units (IpJ a b c) ->
  proj (kev ufree a) = proj (kev ufree b).
Proof.
move=> Ha Hb Hab.
have [Ha01 _] := ip_three Ha; have [Hb01 _] := ip_three Hb.
have [Hab01 Hab10] := ip_three Hab.
have /= Na := Ha 2 ifree; have /= Nb := Hb 2 ifree.
rewrite cdot_ufree in Na; rewrite cdot_ufree in Nb.
have [E00 E01 E10 E11] := coeff_proj Ha01 Hb01 Hab01 Hab10 Na Nb.
have I2 (i : 'I_2) : i = ord0 \/ i = ord_max.
  by case: i => -[|[|//]] Hi; [left | right]; apply: val_inj.
apply/matrixP => i j; rewrite /proj !mxE !big_ord1 !mxE.
by case: (I2 i) => ->; case: (I2 j) => ->.
Qed.

(** ** The invariant *)

Definition qinv (phi : judg xy) : Prop :=
  if phi is SQEqJ _ s t then sev ufree s = sev ufree t else True.

Lemma qeq_free (phi : judg xy) : cderives ctx_units phi -> qinv phi.
Proof.
elim=> [x0 y0 l _ | P psi0 HR Hder IH] //.
have Hc psi : P psi -> dconsequence ctx_units psi.
  by move=> /Hder; exact: ctx_sound.
case: HR Hder IH Hc => //=.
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
- (* LA *)
  move=> e s s' t t' _ IH Hc.
  have /= -> := Hc _ (Or31 _ _ erefl) 2 ifree.
  have /= <- := Hc _ (Or33 _ _ erefl) 2 ifree.
  exact: IH _ (Or32 _ _ erefl).
- (* MAX *)
  by move=> e e' s t _ _ IH _; exact: IH _ erefl.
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
