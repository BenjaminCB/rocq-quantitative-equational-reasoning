(** * Derived rules and examples (Section 9.10)

    Derived rules for inner products, the Hilbert–Schmidt product and ket
    equations, and the examples of the section: an orthonormal pair of
    variables, two variables that the context forces to be equal, and two
    units at an open angle. *)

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
Proof. by move=> HR HP; exact: (@D_Rule _ _ ctheory G P phi (or_intror HR) HP). Qed.

Lemma cd_hyp (x y : X) c : chyp G x y c -> cderives G (KIpJ (kvar x) (kvar y) c).
Proof. exact: (@D_Hyp _ _ ctheory G x y c). Qed.

Lemma cd_ip_eq a b c c' :
  cderives G (KIpJ a b c) -> c = c' -> cderives G (KIpJ a b c').
Proof. by move=> H <-. Qed.

Lemma cd_conj a b c : cderives G (KIpJ a b c) -> cderives G (KIpJ b a (conjC c)).
Proof. by move=> H; apply: cd_rule (CR_Conj sKet a b c) _ => _ <-. Qed.

Lemma cd_noprem (phi : judg X) :
  crule (fun _ => False) phi -> cderives G phi.
Proof. by move=> HR; apply: cd_rule HR _. Qed.

(** Equational logic for ket equations, by the structural rules. *)
Lemma cd_krefl a : cderives G (KEqJ a a).
Proof. exact: derives_refl. Qed.

Lemma cd_ksym a b : cderives G (KEqJ a b) -> cderives G (KEqJ b a).
Proof. exact: derives_sym. Qed.

Lemma cd_ktrans a b c :
  cderives G (KEqJ a b) -> cderives G (KEqJ b c) -> cderives G (KEqJ a c).
Proof. exact: derives_trans. Qed.

Lemma cd_kcongD a a' b b' :
  cderives G (KEqJ a a') -> cderives G (KEqJ b b') ->
  cderives G (KEqJ (kadd a b) (kadd a' b')).
Proof.
move=> Ha Hb; apply: (@derives_cong _ _ crules G ks_add (two_args a b) (two_args a' b')).
by move=> i; rewrite /two_args; case: ifP.
Qed.

Lemma cd_kcongZ c a a' :
  cderives G (KEqJ a a') -> cderives G (KEqJ (kscale c a) (kscale c a')).
Proof.
by move=> H; apply: (@derives_cong _ _ crules G (ks_scale c) (fun _ => a) (fun _ => a')).
Qed.

(** A derived ket equation rewrites inside an inner product and an
    outer product. *)
Lemma cd_ip_keq a b b' c :
  cderives G (KEqJ b b') -> cderives G (KIpJ a b c) -> cderives G (KIpJ a b' c).
Proof. exact: derives_hyp_eqr. Qed.

Lemma cd_out_keq a a' b b' :
  cderives G (KEqJ a a') -> cderives G (KEqJ b b') ->
  cderives G (SEqJ (sout a b) (sout a' b')).
Proof.
move=> Ha Hb; apply: (@derives_cong _ _ crules G ss_out (two_args a b) (two_args a' b')).
by move=> i; rewrite /two_args; case: ifP.
Qed.

Lemma cd_ket_keq a b :
  cderives G (KEqJ a b) -> cderives G (SEqJ (sket a) (sket b)).
Proof. by move=> H; exact: cd_out_keq. Qed.

(** KET: a vanishing norm gives [[a] = [b]], by KNULL and OUT_KEQ. *)
Lemma cd_ket a b :
  cderives G (KIpJ (ksub a b) (ksub a b) 0) -> cderives G (SEqJ (sket a) (sket b)).
Proof. by move=> H; apply: cd_ket_keq; apply: cd_rule (CR_KNull sKet a b) _ => _ <-. Qed.

Lemma cd_lin a b b' c c' (beta gamma : C) :
  cderives G (KIpJ a b c) -> cderives G (KIpJ a b' c') ->
  cderives G (KIpJ a (kadd (kscale beta b) (kscale gamma b'))
                    (beta * c + gamma * c')).
Proof.
by move=> H H'; apply: cd_rule (CR_Lin sKet a b b' c c' beta gamma) _ => _ [-> | ->].
Qed.

Lemma cd_lin0 a : cderives G (KIpJ a kzero 0).
Proof. by apply: cd_rule (CR_Lin0 sKet a) _. Qed.

Lemma cd_scale a b c (beta : C) :
  cderives G (KIpJ a b c) -> cderives G (KIpJ a (kscale beta b) (beta * c)).
Proof.
move=> H; have := cd_lin beta 0 H (cd_lin0 a).
rewrite mul0r addr0; apply: cd_ip_keq.
apply: cd_ktrans (cd_kcongD (cd_krefl _) (cd_noprem (CR_KScale0 _)))
                 (cd_noprem (CR_KAdd0 _)).
Qed.

Lemma cd_add a b b' c c' :
  cderives G (KIpJ a b c) -> cderives G (KIpJ a b' c') ->
  cderives G (KIpJ a (kadd b b') (c + c')).
Proof.
move=> H H'; have := cd_lin 1 1 H H'.
rewrite !mul1r; apply: cd_ip_keq.
exact: cd_kcongD (cd_noprem (CR_KScale1 _)) (cd_noprem (CR_KScale1 _)).
Qed.

Lemma cd_sub a b b' c c' :
  cderives G (KIpJ a b c) -> cderives G (KIpJ a b' c') ->
  cderives G (KIpJ a (ksub b b') (c - c')).
Proof.
by move=> H H'; apply: cd_ip_eq (cd_add H (cd_scale (-1) H')) _; rewrite mulN1r.
Qed.

(** The same rules for the Hilbert–Schmidt product, and LIFT. *)
Lemma cd_hs_eq s t c c' :
  cderives G (HsJ s t c) -> c = c' -> cderives G (HsJ s t c').
Proof. by move=> H <-. Qed.

Lemma cd_hconj s t c : cderives G (HsJ s t c) -> cderives G (HsJ t s (conjC c)).
Proof. by move=> H; apply: cd_rule (CR_Conj sOp s t c) _ => _ <-. Qed.

Lemma cd_hip_seq r s s' c :
  cderives G (SEqJ s s') -> cderives G (HsJ r s c) -> cderives G (HsJ r s' c).
Proof. exact: derives_hyp_eqr. Qed.

Lemma cd_sadd s s' t t' :
  cderives G (SEqJ s s') -> cderives G (SEqJ t t') ->
  cderives G (SEqJ (sadd s t) (sadd s' t')).
Proof.
move=> Hs Ht; apply: (@derives_cong _ _ crules G ss_add (two_args s t) (two_args s' t')).
by move=> i; rewrite /two_args; case: ifP.
Qed.

Lemma cd_lift a a' b b' c c' :
  cderives G (KIpJ a b c) -> cderives G (KIpJ a' b' c') ->
  cderives G (HsJ (sout a a') (sout b b') (c * conjC c')).
Proof. by move=> H H'; apply: cd_rule (CR_Lift a a' b b' c c') _ => _ [-> | ->]. Qed.

(** [1 s = s], factor by factor. *)
Lemma cd_scalec1 s : cderives G (SEqJ (sscalec 1 s) s).
Proof.
elim/sterm_ind: s => [a b | s t IHs IHt].
  by rewrite sscalec_out; exact: cd_out_keq (cd_noprem (CR_KScale1 a)) (cd_krefl b).
by rewrite sscalec_add; exact: cd_sadd.
Qed.

Lemma cd_hadd r s s' c c' :
  cderives G (HsJ r s c) -> cderives G (HsJ r s' c') ->
  cderives G (HsJ r (sadd s s') (c + c')).
Proof.
move=> H H'.
have Hl : cderives G (HsJ r (sadd (sscalec 1 s) (sscalec 1 s')) (1 * c + 1 * c')).
  by apply: cd_rule (CR_Lin sOp r s s' c c' 1 1) _ => _ [-> | ->].
rewrite -[c]mul1r -[c']mul1r; apply: cd_hip_seq Hl.
exact: cd_sadd (cd_scalec1 s) (cd_scalec1 s').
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
  @Context _ dlang xy (fun a b c =>
    [\/ [/\ a = vx, b = vx & c = 1], [/\ a = vy, b = vy & c = 1]
      | [/\ a = vx, b = vy & c = 0]]).

Example orth_half : cderives ctx_orth (SQEqJ (2^-1)%R (sket x) (sket y)).
Proof.
have -> : (2^-1 : R)%R = dirac_idx 0 by rewrite dirac_idxE subr0 mulr1.
have Hxx : cderives ctx_orth (KIpJ x x 1) by apply: cd_hyp; exact: Or31.
have Hyy : cderives ctx_orth (KIpJ y y 1) by apply: cd_hyp; exact: Or32.
have Hxy : cderives ctx_orth (KIpJ x y 0) by apply: cd_hyp; exact: Or33.
apply: (cd_rule ctx_orth (CR_Dirac x y 0)) => _ [-> | -> | ->].
- by apply: cd_hs_eq (cd_lift Hxx Hxx) _; rewrite conjC1 mulr1.
- by apply: cd_hs_eq (cd_lift Hyy Hyy) _; rewrite conjC1 mulr1.
- by apply: cd_hs_eq (cd_lift Hxy Hxy) _; rewrite mul0r.
Qed.

(** [<x|x> = 1, <y|y> = 1, <x|y> = 1 ⊢ x ≡ y] and [⊢ [x] = [y]]: the
    hypotheses force [ιx = ιy], which KNULL and KET read off
    [<x - y|x - y> = 0]. *)
Definition ctx_same : ctx :=
  @Context _ dlang xy (fun _ _ c => c = 1).

Example same_keq : cderives ctx_same (KEqJ x y).
Proof.
have Hh a b : cderives ctx_same (KIpJ (kvar a) (kvar b) 1) by apply: cd_hyp.
have Hx : cderives ctx_same (KIpJ (ksub x y) x 0).
  apply: cd_ip_eq (cd_conj (cd_sub (Hh vx vx) (Hh vx vy))) _.
  by rewrite subrr conjC0.
have Hy : cderives ctx_same (KIpJ (ksub x y) y 0).
  apply: cd_ip_eq (cd_conj (cd_sub (Hh vy vx) (Hh vy vy))) _.
  by rewrite subrr conjC0.
apply: (cd_rule ctx_same (CR_KNull sKet x y)) => _ <-.
by apply: cd_ip_eq (cd_sub Hx Hy) _; rewrite subrr.
Qed.

Example same_ket : cderives ctx_same (SEqJ (sket x) (sket y)).
Proof.
have Hh a b : cderives ctx_same (KIpJ (kvar a) (kvar b) 1) by apply: cd_hyp.
have Hx : cderives ctx_same (KIpJ (ksub x y) x 0).
  apply: cd_ip_eq (cd_conj (cd_sub (Hh vx vx) (Hh vx vy))) _.
  by rewrite subrr conjC0.
have Hy : cderives ctx_same (KIpJ (ksub x y) y 0).
  apply: cd_ip_eq (cd_conj (cd_sub (Hh vy vx) (Hh vy vy))) _.
  by rewrite subrr conjC0.
by apply: cd_ket; apply: cd_ip_eq (cd_sub Hx Hy) _; rewrite subrr.
Qed.

(** [<x|x> = 1, <y|y> = 1 ⊨ [x] =_{1/2} [y]]: with the angle between [x]
    and [y] left open, each model has its own coupling, of cost
    [1/2 (1 - |<ιx|ιy>|^2) <= 1/2]. The derivation of each model names its
    coupling through the extra hypothesis [<x|y> = <ιx|ιy>]. *)
Definition ctx_units : ctx :=
  @Context _ dlang xy (fun a b c => a = b /\ c = 1).

Example units_half : dconsequence ctx_units (SQEqJ (2^-1)%R (sket x) (sket y)).
Proof.
move=> n iota /=.
pose c := cdot (iota vx) (iota vy).
pose G' : ctx := @Context _ dlang xy (fun a b c' =>
  (a = b /\ c' = 1) \/ [/\ a = vx, b = vy & c' = c]).
have Hpres : preserves (G := G') (M := dmodel n) iota.
  move=> a b c' [[-> ->] | [-> -> ->]] //=.
  exact: (@interp_preserves _ _ ctx_units (dmodel n) iota b b 1 (conj erefl erefl)).
have HD : cderives G' (SQEqJ (dirac_idx (nsq c)) (sket x) (sket y)).
  have Hxx : cderives G' (KIpJ x x 1) by apply: cd_hyp; left.
  have Hyy : cderives G' (KIpJ y y 1) by apply: cd_hyp; left.
  have Hxy : cderives G' (KIpJ x y c) by apply: cd_hyp; right.
  apply: (cd_rule G' (CR_Dirac x y (nsq c))) => _ [-> | -> | ->].
  - by apply: cd_hs_eq (cd_lift Hxx Hxx) _; rewrite conjC1 mulr1.
  - by apply: cd_hs_eq (cd_lift Hyy Hyy) _; rewrite conjC1 mulr1.
  - by apply: cd_hs_eq (cd_lift Hxy Hxy) _; rewrite nsqE.
have /= HT := ctx_sound HD (Interpretation Hpres).
apply: le_trans HT _; rewrite lee_fin dirac_idxE.
rewrite -[X in (_ <= X)%R]mulr1 ler_wpM2l ?invr_ge0 ?ler0n //.
by rewrite lerBlDr lerDl nsq_ge0.
Qed.
