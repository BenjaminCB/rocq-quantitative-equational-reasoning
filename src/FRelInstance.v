(* ============================================================
   Fuzzy theories as quantitative theories over contexts
   ============================================================ *)

(** The framework of [FuzzyRelation.v] and [FRelDeduction.v] is the
    instance of [QuantitativeTheory.v] whose hypotheses are distances.

    - A fuzzy space [X] is the context with the hypotheses
      [d(x, y) = frel X x y].
    - A fuzzy algebra [A] is the model in which a hypothesis [d(u, v) = ε]
      holds when [frel A u v <= ε], so that an assignment preserves the
      hypotheses of [X] exactly when it is non-expansive
      ([preserves_nonexpansive]).
    - [FD_UseVariables] is [D_Hyp], [FD_Subst] is admissible
      ([derives_subst]), and the remaining rules of [frel_derives] are the
      structural rules [fuzzy_struct].

    Satisfaction ([fuzzy_satisfiesP]) and derivability ([fuzzy_derivesP])
    agree with the generic ones, and the soundness of [frel_derives]
    follows from the generic soundness theorem ([derives_full_sound']). *)

From mathcomp Require Import ssreflect ssrfun ssrbool ssralg ssrnum reals.
From mathcomp Require Import fintype preorder.
From Stdlib Require Import Logic.FunctionalExtensionality.

From Template Require Import Signature QuantitativeTheory.
From Template Require Import FuzzyRelation FRelDeduction.

Import preorder.Order.PreorderTheory.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Local Open Scope ring_scope.

Section FuzzyInstance.

Variables (R : realType) (sig : signature).

Local Notation judg := (@judgement R sig).

Lemma subst_judgement_var X (phi : judg X) : subst_judgement Var phi = phi.
Proof. by case: phi => [s t | e s t] /=; rewrite !subst_term_var. Qed.

Lemma subst_judgement_comp X Y Z (theta : Y -> term sig Z)
    (sigma : X -> term sig Y) (phi : judg X) :
  subst_judgement theta (subst_judgement sigma phi) =
  subst_judgement (fun x => subst_term theta (sigma x)) phi.
Proof. by case: phi => [s t | e s t] /=; rewrite !subst_term_comp. Qed.

(** ** The language: terms of [sig], and hypotheses [x =_ε y] *)

Definition fuzzy_language : language :=
  {| label := R;
     lterm := term sig;
     lvar := fun X => @Var sig X;
     lsubst := fun X Y => @subst_term sig X Y;
     ljudg := judg;
     ljsubst := fun X Y => @subst_judgement R sig X Y;
     lhyp := fun X e s t => QEqJ e s t;
     lsubst_var := fun X Y theta x => erefl;
     ljsubst_var := subst_judgement_var;
     ljsubst_comp := subst_judgement_comp;
     ljsubst_hyp := fun X Y theta e s t => erefl |}.

(** A fuzzy space is a context: it states the distance of every pair of
    its points. *)
Definition fuzzy_ctx (X : fuzzy_space R) : context fuzzy_language :=
  @Context fuzzy_language (fcarrier X) (fun x y e => e = frel X x y).

(** ** The models: fuzzy algebras *)

Definition fuzzy_msat (A : FuzzyAlgebra R sig) X
    (rho : X -> fcarrier (fa_space A)) (phi : judg X) : Prop :=
  match phi with
  | EqJ s t => fuzzy_eval A rho s = fuzzy_eval A rho t
  | QEqJ e s t => frel (fa_space A) (fuzzy_eval A rho s) (fuzzy_eval A rho t) <= e
  end.

Lemma fuzzy_msat_subst (A : FuzzyAlgebra R sig) X Y
    (rho : Y -> fcarrier (fa_space A)) (theta : X -> term sig Y) (phi : judg X) :
  fuzzy_msat rho (subst_judgement theta phi) <->
  fuzzy_msat (fun x => fuzzy_eval A rho (theta x)) phi.
Proof. by case: phi => [s t | e s t] /=; rewrite !fuzzy_eval_subst. Qed.

Definition fuzzy_model (A : FuzzyAlgebra R sig) : model fuzzy_language :=
  @Model fuzzy_language (fcarrier (fa_space A))
    (fun u v e => frel (fa_space A) u v <= e)
    (fun X => @fuzzy_eval R sig X A)
    (fun X => @fuzzy_msat A X)
    (fun X rho x => erefl)
    (@fuzzy_msat_subst A)
    (fun X rho e s t => iff_refl _).

Lemma preserves_nonexpansive (X : fuzzy_space R) (A : FuzzyAlgebra R sig)
    (f : fcarrier X -> fcarrier (fa_space A)) :
  preserves (G := fuzzy_ctx X) (M := fuzzy_model A) f <->
  frel_nonexpansive X (fa_space A) f.
Proof.
split=> [Hf x y | Hf x y _ ->]; last exact: Hf.
exact: Hf.
Qed.

Theorem fuzzy_satisfiesP (A : FuzzyAlgebra R sig) (X : fuzzy_space R)
    (phi : judg (fcarrier X)) :
  FuzzyRelation.satisfies A X phi <->
  QuantitativeTheory.satisfies (fuzzy_model A) (fuzzy_ctx X) phi.
Proof.
split=> H rho.
  have Hrho : frel_nonexpansive X (fa_space A) rho.
    by apply/preserves_nonexpansive; exact: interp_preserves.
  exact: H (@Build_interpretation R sig X A rho Hrho).
have Hrho : preserves (G := fuzzy_ctx X) (M := fuzzy_model A) rho.
  by apply/preserves_nonexpansive; exact: interpretation_nexp.
exact: H (Interpretation Hrho).
Qed.

(** ** The rules *)

(** The axioms of a fuzzy theory, as a set of judgments in contexts. *)
Unset Implicit Arguments.
Inductive fuzzy_axioms (E : fuzzy_theory R sig) : axioms fuzzy_language :=
  | FA_Axiom (X : fuzzy_space R) (phi : judg (fcarrier X)) :
      E X phi -> fuzzy_axioms E (fuzzy_ctx X) phi.
Set Implicit Arguments.

(** The rules of [frel_derives] other than [FD_Init], [FD_UseVariables] and
    [FD_Subst]. *)
Inductive fuzzy_struct (mode : frel_derivation_mode) (X : Type) :
    (judg X -> Prop) -> judg X -> Prop :=
  | FS_EqRefl s :
      fuzzy_struct mode (fun _ => False) (EqJ s s)
  | FS_EqSym s t :
      fuzzy_struct mode (eq (EqJ s t)) (EqJ t s)
  | FS_EqTrans s t u :
      fuzzy_struct mode (fun psi => psi = EqJ s t \/ psi = EqJ t u) (EqJ s u)
  | FS_EqCong f (s t : 'I_(arity f) -> term sig X) :
      fuzzy_struct mode (fun psi => exists i, psi = EqJ (s i) (t i))
        (EqJ (App f s) (App f t))
  | FS_QEqReplaceL e s t u :
      fuzzy_struct mode (fun psi => psi = EqJ s t \/ psi = QEqJ e t u)
        (QEqJ e s u)
  | FS_QEqReplaceR e s t u :
      fuzzy_struct mode (fun psi => psi = QEqJ e s t \/ psi = EqJ t u)
        (QEqJ e s u)
  | FS_Up e e' s t :
      e <= e' -> fuzzy_struct mode (eq (QEqJ e s t)) (QEqJ e' s t)
  | FS_Max s t :
      fuzzy_struct mode (fun _ => False) (QEqJ 1 s t)
  | FS_OrderComplete e s t :
      mode = FRelFull ->
      fuzzy_struct mode (fun psi => exists2 e', e < e' & psi = QEqJ e' s t)
        (QEqJ e s t).

Definition fuzzy_struct_rules mode : theory fuzzy_language :=
  fun X => @fuzzy_struct mode X.

Definition fuzzy_rules (E : fuzzy_theory R sig) (mode : frel_derivation_mode) :
    theory fuzzy_language :=
  theory_union (axiom_rules (fuzzy_axioms E)) (fuzzy_struct_rules mode).

Lemma fuzzy_struct_closed mode : subst_closed (fuzzy_struct_rules mode).
Proof.
rewrite /fuzzy_struct_rules => X Y theta P phi; case=> {P phi} /=.
- by move=> s; exists (fun _ => False) => //; exact: FS_EqRefl.
- move=> s t; eexists; first exact: FS_EqSym.
  by move=> _ <-; exists (EqJ s t).
- move=> s t u.
  exists (fun psi => psi = EqJ (subst_term theta s) (subst_term theta t) \/
                     psi = EqJ (subst_term theta t) (subst_term theta u)).
    exact: FS_EqTrans.
  by move=> _ [-> | ->]; [exists (EqJ s t); first left | exists (EqJ t u); first right].
- move=> f s t.
  exists (fun psi => exists i,
            psi = EqJ ((subst_term theta \o s) i) ((subst_term theta \o t) i)).
    exact: FS_EqCong.
  by move=> _ [i ->]; exists (EqJ (s i) (t i)); first exists i.
- move=> e s t u.
  exists (fun psi => psi = EqJ (subst_term theta s) (subst_term theta t) \/
                     psi = QEqJ e (subst_term theta t) (subst_term theta u)).
    exact: FS_QEqReplaceL.
  by move=> _ [-> | ->]; [exists (EqJ s t); first left | exists (QEqJ e t u); first right].
- move=> e s t u.
  exists (fun psi => psi = QEqJ e (subst_term theta s) (subst_term theta t) \/
                     psi = EqJ (subst_term theta t) (subst_term theta u)).
    exact: FS_QEqReplaceR.
  by move=> _ [-> | ->]; [exists (QEqJ e s t); first left | exists (EqJ t u); first right].
- move=> e e' s t le_e; eexists; first exact: FS_Up le_e.
  by move=> _ <-; exists (QEqJ e s t).
- by move=> s t; exists (fun _ => False) => //; exact: FS_Max.
- move=> e s t Hmode; eexists; first exact: FS_OrderComplete.
  by move=> _ [e' lt_e ->]; exists (QEqJ e' s t) => //; exists e'.
Qed.

Lemma fuzzy_rules_closed E mode : subst_closed (fuzzy_rules E mode).
Proof.
apply: subst_closed_union; first exact: axiom_rules_closed.
exact: fuzzy_struct_closed.
Qed.

(** ** Derivability agrees *)

Lemma derives_fuzzy_struct (E : fuzzy_theory R sig) mode
    (G : context fuzzy_language) (P : judg (cvar G) -> Prop) phi :
  fuzzy_struct mode P phi ->
  (forall psi, P psi -> derives (fuzzy_rules E mode) G psi) ->
  derives (fuzzy_rules E mode) G phi.
Proof. by move=> H HP; exact: (@D_Rule _ _ G P phi (or_intror H) HP). Qed.

Lemma frel_derives_generic (E : fuzzy_theory R sig) mode (X : fuzzy_space R)
    (phi : judg (fcarrier X)) :
  frel_derives E mode phi -> derives (fuzzy_rules E mode) (fuzzy_ctx X) phi.
Proof.
elim=> {mode X phi}.
- move=> mode X phi HE.
  refine (derives_axiom (A := fuzzy_axioms E) (G := fuzzy_ctx X) _
            (FA_Axiom E X phi HE)).
  by move=> ? ? ? H; left.
- move=> mode X s; apply: (derives_fuzzy_struct (G := fuzzy_ctx X)).
    exact: FS_EqRefl.
  by [].
- move=> mode X s t _ IH; apply: (derives_fuzzy_struct (G := fuzzy_ctx X)).
    exact: FS_EqSym.
  by move=> _ <-.
- move=> mode X s t u _ IH1 _ IH2.
  apply: (derives_fuzzy_struct (G := fuzzy_ctx X)); first exact: (FS_EqTrans mode s t u).
  by move=> _ [-> | ->].
- move=> mode X f s t _ IH.
  apply: (derives_fuzzy_struct (G := fuzzy_ctx X)); first exact: FS_EqCong.
  by move=> _ [i ->].
- by move=> mode X x y; exact: (@D_Hyp _ _ (fuzzy_ctx X) x y (frel X x y) erefl).
- move=> mode X Y phi sigma _ IH _ IHsigma.
  apply: (derives_subst (G := fuzzy_ctx X)) IH; first exact: fuzzy_rules_closed.
  by move=> x y _ ->; exact: IHsigma.
- move=> mode X e s t u _ IH1 _ IH2.
  apply: (derives_fuzzy_struct (G := fuzzy_ctx X)); first exact: (FS_QEqReplaceL mode e s t u).
  by move=> _ [-> | ->].
- move=> mode X e s t u _ IH1 _ IH2.
  apply: (derives_fuzzy_struct (G := fuzzy_ctx X)); first exact: (FS_QEqReplaceR mode e s t u).
  by move=> _ [-> | ->].
- move=> mode X e e' s t le_e _ IH.
  apply: (derives_fuzzy_struct (G := fuzzy_ctx X)); first exact: FS_Up le_e.
  by move=> _ <-.
- move=> mode X s t; apply: (derives_fuzzy_struct (G := fuzzy_ctx X)).
    exact: FS_Max.
  by [].
- move=> X e s t _ IH.
  apply: (derives_fuzzy_struct (G := fuzzy_ctx X)).
    exact: FS_OrderComplete.
  by move=> _ [e' lt_e ->]; exact: IH.
Qed.

Lemma generic_frel_derives (E : fuzzy_theory R sig) mode (X : fuzzy_space R)
    (phi : judg (fcarrier X)) :
  derives (fuzzy_rules E mode) (fuzzy_ctx X) phi -> frel_derives E mode phi.
Proof.
elim=> {phi} [x y e /= -> | P phi [HA | HS] _ IH].
- exact: FD_UseVariables.
- case: HA IH => G phi' theta HA.
  case: HA theta => {G phi'} Y phi' HE theta IH.
  apply: FD_Subst (FD_Init mode HE) _ => x y.
  by apply: IH; exists x, y, (frel Y x y).
- case: HS IH => {P phi}.
  + by move=> s _; exact: FD_EqRefl.
  + by move=> s t IH; apply: FD_EqSym; exact: IH.
  + by move=> s t u IH; apply: FD_EqTrans (IH _ (or_introl erefl)) (IH _ (or_intror erefl)).
  + by move=> f s t IH; apply: FD_EqCong => i; apply: IH; exists i.
  + by move=> e s t u IH; apply: FD_QEqReplaceL (IH _ (or_introl erefl)) (IH _ (or_intror erefl)).
  + by move=> e s t u IH; apply: FD_QEqReplaceR (IH _ (or_introl erefl)) (IH _ (or_intror erefl)).
  + by move=> e e' s t le_e IH; apply: FD_Up le_e (IH _ erefl).
  + by move=> s t _; exact: FD_Max.
  + move=> e s t -> IH; apply: FD_OrderComplete => e' lt_e.
    by apply: IH; exists e'.
Qed.

Theorem fuzzy_derivesP (E : fuzzy_theory R sig) mode (X : fuzzy_space R)
    (phi : judg (fcarrier X)) :
  frel_derives E mode phi <-> derives (fuzzy_rules E mode) (fuzzy_ctx X) phi.
Proof. by split; [exact: frel_derives_generic | exact: generic_frel_derives]. Qed.

(** ** Soundness, from the generic theorem *)

Lemma fuzzy_struct_sound (A : FuzzyAlgebra R sig) mode :
  models (fuzzy_model A) (fuzzy_struct_rules mode).
Proof.
move=> G P phi; case=> {P phi} /=.
- by move=> s _ rho.
- by move=> s t H rho; symmetry; exact: H _ erefl rho.
- move=> s t u H rho.
  by rewrite /= (H _ (or_introl erefl) rho) (H _ (or_intror erefl) rho).
- move=> f s t H rho /=; congr fa_ops; apply: functional_extensionality => i.
  exact: (H _ (ex_intro _ i erefl) rho).
- move=> e s t u H rho /=.
  by rewrite (H _ (or_introl erefl) rho); exact: H _ (or_intror erefl) rho.
- move=> e s t u H rho /=.
  by rewrite -(H _ (or_intror erefl) rho); exact: H _ (or_introl erefl) rho.
- by move=> e e' s t le_e H rho; exact: le_trans (H _ erefl rho) le_e.
- by move=> s t _ rho; exact: (andP (frel_range _ _ _)).2.
- move=> e s t _ H rho /=; apply: le_of_all_strict_upper_bounds => e' lt_e.
  exact: (H _ (ex_intro2 _ _ e' lt_e erefl) rho).
Qed.

Lemma fuzzy_rules_sound (A : FuzzyAlgebra R sig) (E : fuzzy_theory R sig) mode :
  fuzzy_models A E -> models (fuzzy_model A) (fuzzy_rules E mode).
Proof.
move=> HAE; apply: models_union; last exact: fuzzy_struct_sound.
apply: models_axiom_rules => _ _ [X phi HE].
by apply/fuzzy_satisfiesP; exact: HAE.
Qed.

Corollary derives_full_sound' (A : FuzzyAlgebra R sig) (E : fuzzy_theory R sig)
    (X : fuzzy_space R) (phi : judg (fcarrier X)) :
  fuzzy_models A E -> derives_full E phi -> FuzzyRelation.satisfies A X phi.
Proof.
move=> HAE /fuzzy_derivesP Hd; apply/fuzzy_satisfiesP.
apply: (derives_sound (G := fuzzy_ctx X)) Hd.
exact: fuzzy_rules_sound.
Qed.

End FuzzyInstance.
