(* ============================================================
   Free quantitative algebras: homomorphisms and the universal
   property.

   A homomorphism of fuzzy algebras is a map that is both
   1-Lipschitz and compatible with every operation (the paper's
   notion after Definition 2.8).  [is_free_algebra E eta] states the
   universal property of the free [E]-algebra on a context [X]:
   [eta : X -> M] is an interpretation into a model [M] of [E]
   through which every interpretation of [X] into any model of [E]
   factors by a unique homomorphism.  Corollary 4.11 instantiates
   this at [M = (D(A), {+_p}, K(d_A))] with [eta] the Dirac
   embedding (ICAFreeAlgebra.v).
   ============================================================ *)

From mathcomp Require Import ssreflect ssrfun ssrbool ssralg ssrnum reals fintype.
From mathcomp Require Import boolp.

From Template Require Import Signature FuzzyRelation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Local Open Scope ring_scope.

Definition fuzzy_hom {R : realType} {sig : signature}
    (M N : FuzzyAlgebra R sig)
    (h : fcarrier (fa_space M) -> fcarrier (fa_space N)) : Prop :=
  frel_nonexpansive (fa_space M) (fa_space N) h /\
  (forall (f : sym sig) (args : 'I_(arity f) -> fcarrier (fa_space M)),
    h (fa_ops M f args) = fa_ops N f (h \o args)).

(** An operation-compatible map commutes with term evaluation --
    only the algebraic half of [fuzzy_hom] is needed. *)
Lemma fuzzy_hom_eval {R : realType} {sig : signature}
    (M N : FuzzyAlgebra R sig)
    (h : fcarrier (fa_space M) -> fcarrier (fa_space N))
    (Hop : forall (f : sym sig) (args : 'I_(arity f) -> fcarrier (fa_space M)),
      h (fa_ops M f args) = fa_ops N f (h \o args))
    (X : Type) (rho : X -> fcarrier (fa_space M)) (u : term sig X) :
  h (fuzzy_eval M rho u) = fuzzy_eval N (h \o rho) u.
Proof.
elim: u => [x | f args IH] //=.
rewrite Hop.
congr (fa_ops N f).
apply: funext => i /=.
exact: IH.
Qed.

(** The universal property: [M] (with unit [eta]) is the free
    [E]-algebra on [X].  Uniqueness is stated pointwise ([=1]). *)
Definition is_free_algebra {R : realType} {sig : signature}
    (E : fuzzy_theory R sig) (X : fuzzy_space R)
    (M : FuzzyAlgebra R sig) (eta : interpretation X M) : Prop :=
  fuzzy_models M E /\
  forall (N : FuzzyAlgebra R sig), fuzzy_models N E ->
  forall f : interpretation X N,
    exists h : fcarrier (fa_space M) -> fcarrier (fa_space N),
      [/\ fuzzy_hom h, (forall x, h (eta x) = f x) &
          forall h', fuzzy_hom h' -> (forall x, h' (eta x) = f x) ->
            h' =1 h].
