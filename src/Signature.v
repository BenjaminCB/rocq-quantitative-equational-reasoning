(* ============================================================
   Many-sorted signatures, terms, and substitution
   ============================================================ *)

(** A symbol [f] has [arity f] arguments, the [i]-th of sort [dom f i],
    and a result of sort [cod f]. Variables have the single sort
    [vsort]: in [DensityContext.v] they are ket variables, and terms of
    the other sort are built from kets by outer products. *)

From Stdlib Require Import Logic.FunctionalExtensionality.
From mathcomp Require Import ssreflect ssrfun fintype.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Record signature := Signature {
  sorts : Type;
  sym : Type;
  arity : sym -> nat;
  dom : forall f : sym, 'I_(arity f) -> sorts;
  cod : sym -> sorts;
  vsort : sorts;
}.

Arguments sorts : clear implicits.
Arguments sym : clear implicits.
Arguments vsort : clear implicits.
Arguments dom {s} f i.

Unset Implicit Arguments.
Inductive term (sig : signature) (X : Type) : sorts sig -> Type :=
  | Var : X -> term sig X (vsort sig)
  | App : forall f : sym sig,
      (forall i : 'I_(arity f), term sig X (dom f i)) -> term sig X (cod f).
Set Implicit Arguments.

Arguments Var {sig X} _.
Arguments App {sig X} _ _.

Definition algebra_ops (sig : signature) (A : sorts sig -> Type) : Type :=
  forall f : sym sig, (forall i : 'I_(arity f), A (dom f i)) -> A (cod f).

Arguments algebra_ops : clear implicits.

Fixpoint subst_term {sig X Y} (sigma : X -> term sig Y (vsort sig)) {k}
    (t : term sig X k) : term sig Y k :=
  match t in term _ _ k0 return term sig Y k0 with
  | Var x => sigma x
  | App f args => App f (fun i => subst_term sigma (args i))
  end.

Definition subst_comp {sig X Y Z}
    (sigma : Y -> term sig Z (vsort sig)) (tau : X -> term sig Y (vsort sig)) :
    X -> term sig Z (vsort sig) :=
  fun x => subst_term sigma (tau x).

Lemma subst_term_comp {sig X Y Z}
    (sigma : Y -> term sig Z (vsort sig)) (tau : X -> term sig Y (vsort sig))
    k (t : term sig X k) :
  subst_term sigma (subst_term tau t) = subst_term (subst_comp sigma tau) t.
Proof.
elim: t => [x | f args IH] //=.
congr App.
apply functional_extensionality_dep => i.
exact: IH.
Qed.

Lemma subst_term_var {sig X} k (t : term sig X k) :
  subst_term Var t = t.
Proof.
elim: t => [x | f args IH] //=.
congr App.
apply functional_extensionality_dep => i.
exact: IH.
Qed.

(** Evaluation of terms in a sorted carrier with operations, and its
    interaction with substitution. *)
Fixpoint eval_term {sig X} {A : sorts sig -> Type} (ops : algebra_ops sig A)
    (rho : X -> A (vsort sig)) {k} (t : term sig X k) : A k :=
  match t in term _ _ k0 return A k0 with
  | Var x => rho x
  | App f args => ops f (fun i => eval_term ops rho (args i))
  end.

Lemma eval_term_subst {sig X Y} {A : sorts sig -> Type} (ops : algebra_ops sig A)
    (rho : Y -> A (vsort sig)) (sigma : X -> term sig Y (vsort sig))
    k (t : term sig X k) :
  eval_term ops rho (subst_term sigma t) =
  eval_term ops (fun x => eval_term ops rho (sigma x)) t.
Proof.
elim: t => [x | f args IH] //=.
congr (ops f); apply functional_extensionality_dep => i.
exact: IH.
Qed.

Lemma eq_eval_term {sig X} {A : sorts sig -> Type} (ops : algebra_ops sig A)
    (rho rho' : X -> A (vsort sig)) k (t : term sig X k) :
  (forall x, rho x = rho' x) -> eval_term ops rho t = eval_term ops rho' t.
Proof.
move=> eq_rho; elim: t => [x | f args IH] //=.
congr (ops f); apply functional_extensionality_dep => i.
exact: IH.
Qed.

Lemma eq_subst_term {sig X Y} (sigma sigma' : X -> term sig Y (vsort sig))
    k (t : term sig X k) :
  (forall x, sigma x = sigma' x) -> subst_term sigma t = subst_term sigma' t.
Proof.
move=> eq_sigma; elim: t => [x | f args IH] //=.
congr App; apply functional_extensionality_dep => i.
exact: IH.
Qed.
