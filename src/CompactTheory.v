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
