(* ============================================================
   Compact quantitative theories (paper section 3)

   Definition 3.1: a theory [E] is compact when every semantic
   consequence of [E] admits a *finite* proof (one that never uses
   the infinitary order-completeness rule).  Semantic consequence
   itself ([semantic_consequence]) is quantification over all
   models of [E], exactly as in the paper's Definition 2.10.

   This file also proves Proposition 3.3: over the empty signature,
   the empty theory is compact.
   ============================================================ *)

From mathcomp Require Import ssreflect ssrfun ssrbool ssralg ssrnum reals fintype preorder.
From mathcomp Require Import boolp.

From Template Require Import Signature FuzzyRelation FRelDeduction.

Import preorder.Order.PreorderTheory.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Local Open Scope ring_scope.

(** [E |= phi]: every model of [E] satisfies [phi] (at the context [X]).
    Pointwise in [X]/[phi], this is itself a [fuzzy_theory]: the
    deductive closure's semantic counterpart. *)
Definition semantic_consequence {R : realType} {sig : signature}
    (E : fuzzy_theory R sig) (X : fuzzy_space R)
    (phi : @judgement R sig (fcarrier X)) : Prop :=
  forall A : FuzzyAlgebra R sig, fuzzy_models A E -> satisfies A X phi.

(** Definition 3.1: [E] is compact when semantic consequence implies
    *finite* derivability, for every quantitative equation. *)
Definition is_compact_theory {R : realType} {sig : signature}
    (E : fuzzy_theory R sig) : Prop :=
  forall (X : fuzzy_space R) (phi : @judgement R sig (fcarrier X)),
    semantic_consequence E phi -> @derives_fin R sig E X phi.

(** The axioms of [E] are semantic consequences of [E]. *)
Lemma theory_consequence {R : realType} {sig : signature}
    (E : fuzzy_theory R sig) (X : fuzzy_space R)
    (phi : @judgement R sig (fcarrier X)) :
  E X phi -> semantic_consequence E phi.
Proof. move => Hphi A Hmod; exact: Hmod Hphi. Qed.

(** Soundness, restated against [semantic_consequence]: anything
    derivable -- even using the infinitary rule -- is a semantic
    consequence.  Together with compactness this closes the circle
    [derives_fin <-> derives_full <-> semantic_consequence] for a
    compact theory. *)
Lemma derives_full_consequence {R : realType} {sig : signature}
    (E : fuzzy_theory R sig) (X : fuzzy_space R)
    (phi : @judgement R sig (fcarrier X)) :
  @derives_full R sig E X phi -> semantic_consequence E phi.
Proof. move => Hder A Hmod; exact: derives_full_sound Hmod Hder. Qed.

Lemma derives_fin_consequence {R : realType} {sig : signature}
    (E : fuzzy_theory R sig) (X : fuzzy_space R)
    (phi : @judgement R sig (fcarrier X)) :
  @derives_fin R sig E X phi -> semantic_consequence E phi.
Proof. move => Hder A Hmod; exact: derives_fin_sound Hmod Hder. Qed.

(** For a compact theory, every (possibly infinitary) derivation can
    be replaced by a finite one. *)
Lemma compact_full_to_fin {R : realType} {sig : signature}
    (E : fuzzy_theory R sig) (X : fuzzy_space R)
    (phi : @judgement R sig (fcarrier X)) :
  is_compact_theory E ->
  @derives_full R sig E X phi -> @derives_fin R sig E X phi.
Proof. move => Hcompact Hder; exact/Hcompact/derives_full_consequence. Qed.

(* ============================================================
   Relational soundness: a finite derivation is sound not only at
   genuine fuzzy *algebras* but at any "relational structure" -- a
   carrier with operations and an upward-closed, reflexively-top
   family of relations [{R_eps}] interpreting [=_eps], closed under
   exactly the finitary rules.  This is the shape of countermodel
   the paper uses to *refute* finite provability (Prop 3.5): exhibit
   a relational structure modelling every finitary rule and every
   axiom of [E] but not the target judgement, and finite soundness
   forbids a finite proof.  The infinitary [FD_OrderComplete] rule is
   deliberately *not* required of the structure -- that is the whole
   point of a non-compactness witness.
   ============================================================ *)

Section RelStructure.
Context {R : realType} {sig : signature}.

Record frel_structure := {
  fs_carrier : Type;
  fs_ops : algebra_ops sig fs_carrier;
  fs_rel : R -> fs_carrier -> fs_carrier -> Prop;
  fs_up : forall (e1 e2 : R) (x y : fs_carrier),
    (e1 <= e2)%R -> fs_rel e1 x y -> fs_rel e2 x y;
  fs_top : forall x y : fs_carrier, fs_rel 1 x y
}.

Variable C : frel_structure.
Arguments fs_ops : clear implicits.
Arguments fs_rel : clear implicits.

Fixpoint fs_eval {X : Type} (rho : X -> fs_carrier C) (t : term sig X) :
    fs_carrier C :=
  match t with
  | Var x => rho x
  | App f args => fs_ops C f (fun i => fs_eval rho (args i))
  end.

Lemma fs_eval_subst {X Y : Type} (rho : Y -> fs_carrier C)
    (sigma : X -> term sig Y) (t : term sig X) :
  fs_eval rho (subst_term sigma t) =
  fs_eval (fun x => fs_eval rho (sigma x)) t.
Proof.
elim: t => [x | f args IH] //=.
congr (fs_ops C f).
apply: boolp.funext => i /=.
exact: IH.
Qed.

Definition rel_interp (X : fuzzy_space R)
    (rho : fcarrier X -> fs_carrier C) : Prop :=
  forall x y, fs_rel C (frel X x y) (rho x) (rho y).

Definition satisfies_rel (X : fuzzy_space R)
    (phi : @judgement R sig (fcarrier X)) : Prop :=
  forall rho : fcarrier X -> fs_carrier C, rel_interp rho ->
    match phi with
    | EqJ s t => fs_eval rho s = fs_eval rho t
    | QEqJ eps s t => fs_rel C eps (fs_eval rho s) (fs_eval rho t)
    end.

Definition rel_models (E : fuzzy_theory R sig) : Prop :=
  forall X phi, E X phi -> satisfies_rel phi.

Theorem derives_fin_sound_rel
    (E : fuzzy_theory R sig)
    (X : fuzzy_space R)
    (phi : @judgement R sig (fcarrier X)) :
  rel_models E ->
  @derives_fin R sig E X phi ->
  satisfies_rel phi.
Proof.
rewrite /derives_fin.
move => Hmodel Hderive.
remember FRelFinite as mode eqn:Hmode in Hderive.
revert Hmode.
induction Hderive; intros Hmode; move => rho Hrho.
- exact: Hmodel X phi H rho Hrho.
- by [].
- symmetry.
  exact: IHHderive Hmode rho Hrho.
- by rewrite (IHHderive1 Hmode rho Hrho) (IHHderive2 Hmode rho Hrho).
- move => /=.
  congr (fs_ops C f).
  apply: boolp.funext => i.
  exact: H0 i Hmode rho Hrho.
- exact: Hrho.
- rewrite /subst_judgement.
  have Hrho' : rel_interp (fun x => fs_eval rho (sigma x)).
    move => x y.
    exact: H0 x y Hmode rho Hrho.
  case: phi Hderive IHHderive => [s t | eps s t] Hderive IHHderive /=;
    rewrite !fs_eval_subst.
  + exact: IHHderive Hmode _ Hrho'.
  + exact: IHHderive Hmode _ Hrho'.
- rewrite (IHHderive1 Hmode rho Hrho).
  exact: IHHderive2 Hmode rho Hrho.
- rewrite -(IHHderive2 Hmode rho Hrho).
  exact: IHHderive1 Hmode rho Hrho.
- apply: fs_up H _.
  exact: IHHderive Hmode rho Hrho.
- exact: fs_top.
- discriminate Hmode.
Qed.

End RelStructure.

Arguments fs_ops {R sig}.
Arguments fs_rel {R sig}.
Arguments fs_eval {R sig} C {X}.
Arguments rel_interp {R sig} C X.
Arguments satisfies_rel {R sig} C X.
Arguments rel_models {R sig} C.

(* ============================================================
   Proposition 3.3: the empty theory over the empty signature is
   compact.
   ============================================================ *)

Definition empty_signature : signature :=
  {| sym := Empty_set; arity := fun f => match f with end |}.

Definition empty_theory (R : realType) (sig : signature) : fuzzy_theory R sig :=
  fun _ _ => False.
Arguments empty_theory R sig : clear implicits.

Section Prop33.
Context {R : realType}.

(** Over the empty signature every fuzzy relation is an algebra --
    there are no operations to interpret. *)
Definition trivial_algebra (X : fuzzy_space R) :
    FuzzyAlgebra R empty_signature :=
  {| fa_space := X;
     fa_ops := (fun f => match f with end)
       : algebra_ops empty_signature (fcarrier X) |}.

Lemma trivial_algebra_models (X : fuzzy_space R) :
  fuzzy_models (trivial_algebra X) (empty_theory R empty_signature).
Proof. by move => Y phi []. Qed.

(** The identity is always a 1-Lipschitz interpretation of a context
    into itself -- the key witness in the paper's proof. *)
Definition id_interpretation (X : fuzzy_space R) :
    interpretation X (trivial_algebra X) :=
  @Build_interpretation R empty_signature X (trivial_algebra X)
    (fun x => x) (fun x y => lexx (frel X x y)).

Theorem empty_theory_compact :
  is_compact_theory (empty_theory R empty_signature).
Proof.
  move => X phi Hsem.
  have {Hsem} Hsat := Hsem (trivial_algebra X) (trivial_algebra_models (X:=X)).
  case: phi Hsat => [s t | eps s t] Hsat;
    have {Hsat} Hid := Hsat (id_interpretation X);
    case: s Hid => [x | []]; case: t => [y | []] /= Hid.
  - by rewrite Hid; apply: FD_EqRefl.
  - exact: FD_Up Hid (FD_UseVariables _ _ _ _).
Qed.

End Prop33.
