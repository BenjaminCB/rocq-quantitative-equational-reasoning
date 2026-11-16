(* ============================================================
   Theorem 4.14: the quantitative equational theory ICA is compact.

   This file assembles the two already-proved halves -- arbitrary-
   carrier soundness (ICAGeneralSoundness.v, via the Kantorovich
   model on [gdist R A]) and arbitrary-carrier completeness
   (BarycentricNormalization.v, via the finite witness set
   [gen_vars s t]) -- into the paper's single statement
   [is_compact_theory ica_theory] (CompactTheory.v, Definition 3.1).

   The glue is a pair of bridge lemmas identifying the two sides'
   semantic objects: restricting a term's denoted distribution in
   [D(A)] to the term's own variable set recovers the finType
   denotation of the reindexed term ([gdist_restrict_gterm]), hence
   [gkantorovich] of two terms' denotations equals the finType
   Kantorovich lifting the completeness theorems expect
   ([gkantorovich_term]).

   Contexts in Definition 3.1 carry an arbitrary [Type] carrier,
   while the Kantorovich model needs a [choiceType]; classically
   (mathcomp-analysis's [boolp]) every type carries a choice
   structure, which [classic_choice] packages.
   ============================================================ *)

From mathcomp Require Import all_boot all_order all_algebra.
From mathcomp Require Import all_classical reals.
From mathcomp Require Import finmap interval_inference convex.
From HB Require Import structures.

From Template Require Import Signature FuzzyRelation FRelDeduction CompactTheory.
From Template Require Import ProbabilityDistribution GeneralDistribution.
From Template Require Import KantorovichProperties ICA ICAKantorovichSoundness.
From Template Require Import ICAGeneralSoundness BarycentricNormalization.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.

Local Open Scope ring_scope.
Local Open Scope fset_scope.

(** Classically, every type is a [choiceType]: [boolp]'s generic
    mixins package decidable equality and a choice operator for an
    arbitrary [T].  The sort of the packed structure is literally
    [T], so judgements and relations over [T] transport to it by
    conversion, with no reindexing. *)
Definition classic_choice (T : Type) : choiceType :=
  HB.pack T (boolp.gen_eqMixin T) (boolp.gen_choiceMixin T).

Section Bridge.
Context {R : realType} {A : choiceType}.
Variable d : A -> A -> R.
Hypothesis Hd : forall x y : A, (0 <= d x y <= 1)%R.

(** A term's denoted distribution in [D(A)] is supported inside the
    term's own variable set -- the [gdist] analogue of
    [term_distribution_support]. *)
Lemma gterm_distribution_supp (s : term (@ica_signature R) A) :
  (finsupp (gterm_distribution Hd s) `<=` term_vars s)%fset.
Proof.
elim: s => [x | f args IH] /=.
- by rewrite finsupp_gdirac fsubset_refl.
- case: f args IH => p args IH /=.
  apply: (fsubset_trans (finsupp_gconv_sub _ _ _)).
  exact: fsetUSS (IH (inord 0)) (IH (inord 1)).
Qed.

(** The master bridge: restricting a term's [D(A)]-denotation to any
    finite [B] containing its variables is the finType denotation of
    the term reindexed into [B].  [gdist_restrict_gdirac] and
    [gdist_restrict_gconv] (ICAGeneralSoundness.v) supply exactly the
    two commutation facts the induction needs. *)
Lemma gdist_restrict_gterm (B : {fset A}) (b0 : B)
    (u : term (@ica_signature R) A)
    (Hvars : (term_vars u `<=` B)%fset)
    (H : (finsupp (gterm_distribution Hd u) `<=` B)%fset) :
  gdist_restrict B (gterm_distribution Hd u) H =
  term_distribution (subst_term (Var \o insubd b0) u).
Proof.
elim: u Hvars H => [x | f args IH] Hvars H /=.
- have Hx : x \in B by apply: (fsubsetP Hvars); rewrite in_fset1.
  rewrite (gdist_restrict_gdirac H Hx).
  congr dirac_fdist.
  by apply: val_inj; rewrite /= insubdK.
- case: f args IH Hvars H => p args IH Hvars H /=.
  have Hv0 : (term_vars (args (inord 0)) `<=` B)%fset.
    by apply: fsubset_trans Hvars; rewrite /= fsubsetUl.
  have Hv1 : (term_vars (args (inord 1)) `<=` B)%fset.
    by apply: fsubset_trans Hvars; rewrite /= fsubsetUr.
  have Hs0 : (finsupp (gterm_distribution Hd (args (inord 0))) `<=` B)%fset.
    exact: fsubset_trans (gterm_distribution_supp _) Hv0.
  have Hs1 : (finsupp (gterm_distribution Hd (args (inord 1))) `<=` B)%fset.
    exact: fsubset_trans (gterm_distribution_supp _) Hv1.
  rewrite (gdist_restrict_gconv Hs0 Hs1).
  by rewrite (IH (inord 0) Hv0 Hs0) (IH (inord 1) Hv1 Hs1).
Qed.

(** [gkantorovich] of two terms' [D(A)]-denotations is literally the
    finType Kantorovich lifting over [gen_vars s t] that
    [ica_completeness_gen]/[ica_finite_completeness_gen] take as
    hypothesis -- soundness and completeness speak about the same
    number. *)
Lemma gkantorovich_term (s t : term (@ica_signature R) A) :
  gkantorovich d (gterm_distribution Hd s) (gterm_distribution Hd t) =
  kantorovich_lifting (fun x y : gen_vars s t => d (fsval x) (fsval y))
    (term_distribution (s_B s t)) (term_distribution (t_B s t)).
Proof.
have Hs : (finsupp (gterm_distribution Hd s) `<=` gen_vars s t)%fset.
  exact: fsubset_trans (gterm_distribution_supp s) (fsubsetUl _ _).
have Ht : (finsupp (gterm_distribution Hd t) `<=` gen_vars s t)%fset.
  exact: fsubset_trans (gterm_distribution_supp t) (fsubsetUr _ _).
rewrite (gkantorovich_restrict (Hd_le1 Hd) Hs Ht).
by rewrite (gdist_restrict_gterm (gen_default s t) (fsubsetUl _ _) Hs)
           (gdist_restrict_gterm (gen_default s t) (fsubsetUr _ _) Ht).
Qed.

(** The [EqJ] half of completeness, over an arbitrary [choiceType]
    carrier: equal denotations in [D(A)] yield a finite derivation at
    the full context [(A, d)].  Restrict both denotations to
    [gen_vars s t], run the finType [term_distribution_complete]
    there, and transport the derivation up along [fsval] -- the
    source context [ica_finite_space _] is discrete, so
    [frel_derives_embed_discrete] applies. *)
Theorem ica_eq_completeness_gen (s t : term (@ica_signature R) A) :
  gterm_distribution Hd s = gterm_distribution Hd t ->
  @frel_derives R ica_signature (@ica_theory R) FRelFinite
    (g_fuzzy_space Hd) (EqJ s t).
Proof.
move => Heq.
have Hs : (finsupp (gterm_distribution Hd s) `<=` gen_vars s t)%fset.
  exact: fsubset_trans (gterm_distribution_supp s) (fsubsetUl _ _).
have Ht : (finsupp (gterm_distribution Hd t) `<=` gen_vars s t)%fset.
  exact: fsubset_trans (gterm_distribution_supp t) (fsubsetUr _ _).
have HB : term_distribution (s_B s t) = term_distribution (t_B s t).
  rewrite -(gdist_restrict_gterm (gen_default s t) (fsubsetUl _ _) Hs)
          -(gdist_restrict_gterm (gen_default s t) (fsubsetUr _ _) Ht).
  apply: fdist_ext => x.
  by rewrite !gdist_restrictE Heq.
have Hfin := term_distribution_complete HB.
have Hemb := frel_derives_embed_discrete (E := @ica_theory R) (mode := FRelFinite)
  (X := ica_finite_space (gen_vars s t)) (Y := g_fuzzy_space Hd)
  (@fsval A (gen_vars s t)) (fun x y => erefl) Hfin.
rewrite /subst_judgement /= (s_B_transport s t) (t_B_transport s t) in Hemb.
exact: Hemb.
Qed.

(** Theorem 4.14 at a fixed [choiceType]-carried context: a semantic
    consequence of ICA is finitely derivable.  The [EqJ] case goes
    through [ica_eq_completeness_gen]; the [QEqJ] case instantiates
    the semantic hypothesis at the Kantorovich model on [D(A)] and
    hands the resulting bound to [ica_finite_completeness_gen] via
    [gkantorovich_term]. *)
Theorem ica_compactness_carrier (phi : @judgement R (@ica_signature R) A) :
  semantic_consequence (@ica_theory R) (X := g_fuzzy_space Hd) phi ->
  @derives_fin R (@ica_signature R) (@ica_theory R) (g_fuzzy_space Hd) phi.
Proof.
case: phi => [s t | eps s t] Hsem;
  have Hsat := Hsem (g_kantorovich_algebra Hd) (@gkantorovich_models_ica R A d Hd)
    (@gdirac_interpretation R A d Hd).
- exact: ica_eq_completeness_gen Hsat.
- rewrite /= (gkantorovich_term s t) in Hsat.
  exact: ica_finite_completeness_gen Hsat.
Qed.

End Bridge.

(** Theorem 4.14: ICA is a compact quantitative theory, over every
    context whatsoever -- the carrier is an arbitrary [Type], made a
    [choiceType] classically via [classic_choice] (definitionally the
    same sort, so the judgement transports by conversion). *)
Theorem ica_compactness {R : realType} : is_compact_theory (@ica_theory R).
Proof.
move => X phi Hsem.
case: X phi Hsem => T dT HrangeT phi Hsem.
exact: (@ica_compactness_carrier R (classic_choice T) dT HrangeT phi Hsem).
Qed.

Set Silent.
Print Assumptions ica_compactness.
Unset Silent.
