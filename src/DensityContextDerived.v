(** * Derived rules and examples (Section 9.10)

    Derived rules for inner products and ket equations, and the examples
    of the section: an orthonormal pair of variables, two variables that
    the context forces to be equal, and two units at an open angle. *)

From QOT Require Import Prelude Tensor QuantumStates PSD SymAsym Cost.
From QOT Require Import QuantumOptimalTransport LayeredGraphs GraphOperations.
From QOT Require Import GraphCost GraphOptimality.
From mathcomp.algebra_tactics Require Import ring lra.
From Stdlib Require Import Logic.FunctionalExtensionality.
From Template Require Import Signature QuantitativeTheory.
From Template Require Import DensityVectors DensityGraphs DensityContext.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Local Open Scope ring_scope.

(** ** Derived rules for inner products *)

Section Derived.

Variable G : ctx.

Local Notation X := (cvar G).

Implicit Types (a b : kterm X) (s t : sterm X).

Lemma cd_rule (P : judg X -> Prop) (phi : judg X) :
  crule P phi -> (forall psi, P psi -> cderives G psi) -> cderives G phi.
Proof. by move=> HR HP; exact: (@D_Rule _ crules G P phi HR HP). Qed.

Lemma cd_hyp (x y : X) c : chyp G x y c -> cderives G (IpJ (kvar x) (kvar y) c).
Proof. exact: (@D_Hyp _ crules G x y c). Qed.

Lemma cd_ip_eq a b c c' :
  cderives G (IpJ a b c) -> c = c' -> cderives G (IpJ a b c').
Proof. by move=> H <-. Qed.

Lemma cd_conj a b c : cderives G (IpJ a b c) -> cderives G (IpJ b a (conjC c)).
Proof. by move=> H; apply: cd_rule (CR_Conj a b c) _ => _ <-. Qed.

Lemma cd_noprem (phi : judg X) :
  crule (fun _ => False) phi -> cderives G phi.
Proof. by move=> HR; apply: cd_rule HR _. Qed.

(** Equational logic for ket equations. *)
Lemma cd_krefl a : cderives G (KEqJ a a).
Proof. exact: cd_noprem (CR_KRefl a). Qed.

Lemma cd_ksym a b : cderives G (KEqJ a b) -> cderives G (KEqJ b a).
Proof. by move=> H; apply: cd_rule (CR_KSym a b) _ => _ <-. Qed.

Lemma cd_ktrans a b c :
  cderives G (KEqJ a b) -> cderives G (KEqJ b c) -> cderives G (KEqJ a c).
Proof. by move=> H H'; apply: cd_rule (CR_KTrans a b c) _ => _ [-> | ->]. Qed.

Lemma cd_kcongD a a' b b' :
  cderives G (KEqJ a a') -> cderives G (KEqJ b b') ->
  cderives G (KEqJ (kadd a b) (kadd a' b')).
Proof. by move=> H H'; apply: cd_rule (CR_KCongD a a' b b') _ => _ [-> | ->]. Qed.

Lemma cd_kcongZ c a a' :
  cderives G (KEqJ a a') -> cderives G (KEqJ (kscale c a) (kscale c a')).
Proof. by move=> H; apply: cd_rule (CR_KCongZ c a a') _ => _ <-. Qed.

(** A derived ket equation rewrites inside an inner product and a
    bracket. *)
Lemma cd_ip_keq a b b' c :
  cderives G (KEqJ b b') -> cderives G (IpJ a b c) -> cderives G (IpJ a b' c).
Proof. by move=> Hb H; apply: cd_rule (CR_IpKeq a b b' c) _ => _ [-> | ->]. Qed.

Lemma cd_ket_keq a b :
  cderives G (KEqJ a b) -> cderives G (SEqJ (sket a) (sket b)).
Proof. by move=> H; apply: cd_rule (CR_KetKeq a b) _ => _ <-. Qed.

(** KET: a vanishing norm gives [[a] = [b]], by KNULL and KET_KEQ. *)
Lemma cd_ket a b :
  cderives G (IpJ (ksub a b) (ksub a b) 0) -> cderives G (SEqJ (sket a) (sket b)).
Proof. by move=> H; apply: cd_ket_keq; apply: cd_rule (CR_KNull a b) _ => _ <-. Qed.

Lemma cd_lin a b b' c c' (beta gamma : C) :
  cderives G (IpJ a b c) -> cderives G (IpJ a b' c') ->
  cderives G (IpJ a (kadd (kscale beta b) (kscale gamma b'))
                    (beta * c + gamma * c')).
Proof.
by move=> H H'; apply: cd_rule (CR_Lin a b b' c c' beta gamma) _ => _ [-> | ->].
Qed.

Lemma cd_lin0 a : cderives G (IpJ a kzero 0).
Proof. by apply: cd_rule (CR_Lin0 a) _. Qed.

Lemma cd_scale a b c (beta : C) :
  cderives G (IpJ a b c) -> cderives G (IpJ a (kscale beta b) (beta * c)).
Proof.
move=> H; have := cd_lin beta 0 H (cd_lin0 a).
rewrite mul0r addr0; apply: cd_ip_keq.
apply: cd_ktrans (cd_kcongD (cd_krefl _) (cd_noprem (CR_KScale0 _)))
                 (cd_noprem (CR_KAdd0 _)).
Qed.

Lemma cd_add a b b' c c' :
  cderives G (IpJ a b c) -> cderives G (IpJ a b' c') ->
  cderives G (IpJ a (kadd b b') (c + c')).
Proof.
move=> H H'; have := cd_lin 1 1 H H'.
rewrite !mul1r; apply: cd_ip_keq.
exact: cd_kcongD (cd_noprem (CR_KScale1 _)) (cd_noprem (CR_KScale1 _)).
Qed.

Lemma cd_sub a b b' c c' :
  cderives G (IpJ a b c) -> cderives G (IpJ a b' c') ->
  cderives G (IpJ a (ksub b b') (c - c')).
Proof.
by move=> H H'; apply: cd_ip_eq (cd_add H (cd_scale (-1) H')) _; rewrite mulN1r.
Qed.

End Derived.

Arguments cd_rule G {P phi}.

(** ** Examples *)

Inductive xy := vx | vy.

Definition x : kterm xy := kvar vx.
Definition y : kterm xy := kvar vy.

(** [<x|x> = 1, <y|y> = 1, <x|y> = 0 ⊢ [x] =_{1/2} [y]]: [x] and [y] are
    an orthonormal basis of [ℂ^2] under other names. *)
Definition ctx_orth : ctx :=
  @Context dlang xy (fun a b c =>
    [\/ [/\ a = vx, b = vx & c = 1], [/\ a = vy, b = vy & c = 1]
      | [/\ a = vx, b = vy & c = 0]]).

Example orth_half : cderives ctx_orth (SQEqJ (2^-1)%R (sket x) (sket y)).
Proof.
have -> : (2^-1 : R)%R = dirac_idx 0 by rewrite dirac_idxE nsq0 subr0 mulr1.
apply: (cd_rule ctx_orth (CR_Dirac x y 0)) => _ [-> | -> | ->]; apply: cd_hyp.
- exact: Or31.
- exact: Or32.
- exact: Or33.
Qed.

(** [<x|x> = 1, <y|y> = 1, <x|y> = 1 ⊢ x ≡ y] and [⊢ [x] = [y]]: the
    hypotheses force [ιx = ιy], which KNULL and KET read off
    [<x - y|x - y> = 0]. *)
Definition ctx_same : ctx :=
  @Context dlang xy (fun _ _ c => c = 1).

Example same_keq : cderives ctx_same (KEqJ x y).
Proof.
have Hh a b : cderives ctx_same (IpJ (kvar a) (kvar b) 1) by apply: cd_hyp.
have Hx : cderives ctx_same (IpJ (ksub x y) x 0).
  apply: cd_ip_eq (cd_conj (cd_sub (Hh vx vx) (Hh vx vy))) _.
  by rewrite subrr conjC0.
have Hy : cderives ctx_same (IpJ (ksub x y) y 0).
  apply: cd_ip_eq (cd_conj (cd_sub (Hh vy vx) (Hh vy vy))) _.
  by rewrite subrr conjC0.
apply: (cd_rule ctx_same (CR_KNull x y)) => _ <-.
by apply: cd_ip_eq (cd_sub Hx Hy) _; rewrite subrr.
Qed.

Example same_ket : cderives ctx_same (SEqJ (sket x) (sket y)).
Proof.
have Hh a b : cderives ctx_same (IpJ (kvar a) (kvar b) 1) by apply: cd_hyp.
have Hx : cderives ctx_same (IpJ (ksub x y) x 0).
  apply: cd_ip_eq (cd_conj (cd_sub (Hh vx vx) (Hh vx vy))) _.
  by rewrite subrr conjC0.
have Hy : cderives ctx_same (IpJ (ksub x y) y 0).
  apply: cd_ip_eq (cd_conj (cd_sub (Hh vy vx) (Hh vy vy))) _.
  by rewrite subrr conjC0.
by apply: cd_ket; apply: cd_ip_eq (cd_sub Hx Hy) _; rewrite subrr.
Qed.

(** [<x|x> = 1, <y|y> = 1 ⊨ [x] =_{1/2} [y]]: with the angle between [x]
    and [y] left open, each model has its own coupling, of cost
    [1/2 (1 - |<ιx|ιy>|^2) <= 1/2]. The derivation of each model names its
    coupling through the extra hypothesis [<x|y> = <ιx|ιy>]. *)
Definition ctx_units : ctx :=
  @Context dlang xy (fun a b c => a = b /\ c = 1).

Example units_half : dconsequence ctx_units (SQEqJ (2^-1)%R (sket x) (sket y)).
Proof.
move=> n iota /=.
pose c := cdot (iota vx) (iota vy).
pose G' : ctx := @Context dlang xy (fun a b c' =>
  (a = b /\ c' = 1) \/ [/\ a = vx, b = vy & c' = c]).
have Hpres : preserves (G := G') (M := dmodel n) iota.
  move=> a b c' [[-> ->] | [-> -> ->]] //=.
  exact: (@interp_preserves _ ctx_units (dmodel n) iota b b 1 (conj erefl erefl)).
have HD : cderives G' (SQEqJ (dirac_idx c) (sket x) (sket y)).
  apply: (cd_rule G' (CR_Dirac x y c)) => _ [-> | -> | ->]; apply: cd_hyp.
  - by left.
  - by left.
  - by right.
have /= HT := ctx_sound HD (Interpretation Hpres).
apply: le_trans HT _; rewrite lee_fin dirac_idxE.
rewrite -[X in (_ <= X)%R]mulr1 ler_wpM2l ?invr_ge0 ?ler0n //.
by rewrite lerBlDr lerDl nsq_ge0.
Qed.
