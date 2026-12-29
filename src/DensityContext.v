(** * Ket variables in place of a basis (Section 9.10)

    The quantitative equational theory of density matrices over ket
    variables and a context of inner products, as an instance of the
    quantitative theories of [QuantitativeTheory.v].

    - Terms have two sorts ([dsig]). Ket terms [x | 0 | αa | a + a] have
      sort [sKet], and the variables are kets. Terms [a b^† | s + s] have
      sort [sOp]: the outer product [a b^†] takes two kets to a term. The
      bracket [[a]] is the abbreviation [a a^†] ([sket]).
    - A context [Γ] is a set of hypotheses [<x|y> = c] (Definition 13): a
      [context] of [dlang], whose labels are complex numbers.
    - A model of [Γ] in dimension [n] (Definition 14) is an assignment
      [ι : X -> ℂ^n] that preserves the hypotheses of [Γ]: an
      [interpretation] of [Γ] in [dmodel n]. It extends to terms linearly,
      [⟦a⟧ = V_ι a] and [⟦Σ_k a_k b_k^†⟧ = Σ_k ⟦a_k⟧ ⟦b_k⟧^*]. [Γ ⊨ φ]
      when [φ] holds in every model of [Γ] in every dimension
      ([dconsequence]).
    - There are three judgments: an equation [EqJ] and an inner product
      [IpJ] of each sort, and the quantitative equation [s =_ε t], which
      holds when [T(⟦s⟧, ⟦t⟧) <= ε]. On kets they are [a ≡ b] and
      [<a|b> = c]; on terms they are [s = t] and the Hilbert–Schmidt
      inner product [<s, t> = c], which is interpreted by the lift of
      [<a|b>] ([HilbertSchmidt.v]). Both inner products are hypotheses
      ([lhyp]) of [dlang]; a context states inner products of ket
      variables.
    - The theory is [ctheory], the structural rules [struct_rules] of
      [QuantitativeTheory.v] together with the rules [crules] of this
      file. The structural rules give equational logic at both sorts,
      congruence for every operation, IP_KEQ (an equation replaces a term
      inside an inner product, of either sort), OUT_KEQ (congruence for
      the outer product), LA and MAX. The axioms (43) of a vector space
      are rules of [crules] that derive [a ≡ b], so ket terms are read
      modulo (43) inside the theory. The rules for inner products (CONJ,
      LIN, LIN_0, KNULL) are stated once for both inner products, LIFT
      derives [<a a'^†, b b'^†> = c conj c'] from [<a|b> = c] and
      [<a'|b'> = c'], and the premises of DIRAC and COH are
      Hilbert–Schmidt products. KNULL derives [a ≡ b] from
      [<a - b|a - b> = 0] and [s = t] from [<s - t, s - t> = 0], so that
      a context which forces two kets to be equal makes them derivably
      equal. [HYP] is the generic rule [D_Hyp], the only rule that reads
      [Γ].

    Theorem 7 (soundness in context) is [ctx_sound] and [ctx_sound_graph],
    and Proposition 4 (substitution) is [ctx_subst]. Each quantitative
    rule is sound because it describes a layered graph
    ([DensityGraphs.v]). Derived rules and examples are in
    [DensityContextDerived.v], Theorem 8 (completeness for contexts that
    give every inner product) is in [DensityContextCompleteness.v], and
    the failure of completeness on contexts that leave entries open is in
    [DensityContextIncompleteness.v]. *)

From QOT Require Import Prelude Tensor QuantumStates PSD SymAsym Cost.
From QOT Require Import QuantumOptimalTransport LayeredGraphs GraphOperations.
From QOT Require Import GraphCost GraphOptimality.
From mathcomp Require Import boolp classical_sets.
From mathcomp.algebra_tactics Require Import ring lra.
From Stdlib Require Import Logic.FunctionalExtensionality.
From Template Require Import Signature QuantitativeTheory.
From Template Require Import DensityVectors DensityGraphs.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Local Open Scope ring_scope.

(** ** Terms over variables *)

(** Kets have the operations [0], [α·] and [+]; terms have [+] and the
    outer product of two kets. *)
Inductive sort := sKet | sOp.

Inductive dsym := ks_zero | ks_scale of C | ks_add | ss_add | ss_out.

Definition darity (f : dsym) : nat :=
  match f with ks_zero => 0 | ks_scale _ => 1 | _ => 2 end.

Definition dsig : signature := {|
  sorts := sort;
  sym := dsym;
  arity := darity;
  dom := fun f _ => if f is ss_add then sOp else sKet;
  cod := fun f => match f with ss_add | ss_out => sOp | _ => sKet end;
  vsort := sKet;
|}.

(** Terms of sort [k] over the ket variables [X]. *)
Definition tm (k : sort) (X : Type) : Type := Signature.term dsig X k.
Definition kterm (X : Type) := tm sKet X.
Definition sterm (X : Type) := tm sOp X.

Definition no_args (T : Type) : 'I_0 -> T.
Proof. by case. Defined.

Definition two_args (T : Type) (a b : T) (i : 'I_2) : T :=
  if i == ord0 then a else b.

Section Terms.

Variable X : Type.

Implicit Types (a b : kterm X) (s t : sterm X).

Definition kvar (x : X) : kterm X := Var x.
Definition kzero : kterm X := App (sig := dsig) ks_zero (no_args (kterm X)).
Definition kscale (c : C) a : kterm X :=
  App (sig := dsig) (ks_scale c) (fun _ => a).
Definition kadd a b : kterm X := App (sig := dsig) ks_add (two_args a b).
Definition ksub a b : kterm X := kadd a (kscale (-1) b).

(** [a b^†], and the bracket [[a] = a a^†]. *)
Definition sout a b : sterm X := App (sig := dsig) ss_out (two_args a b).
Definition sket a : sterm X := sout a a.
Definition sadd s t : sterm X := App (sig := dsig) ss_add (two_args s t).
Definition szero : sterm X := sket kzero.

(** [smap h s] replaces each outer product [a b^†] of [s] by [h a b]. *)
Fixpoint smap (h : kterm X -> kterm X -> sterm X) k (t : tm k X) : tm k X :=
  match t in Signature.term _ _ k0 return tm k0 X with
  | Var x => Var x
  | App f args =>
      match f as f0 return (forall i, tm (@dom dsig f0 i) X) -> tm (@cod dsig f0) X with
      | ss_out => fun args => h (args ord0) (args ord_max)
      | ss_add => fun args => sadd (smap h (args ord0)) (smap h (args ord_max))
      | ks_zero => fun args => App (sig := dsig) ks_zero args
      | ks_scale c => fun args => App (sig := dsig) (ks_scale c) args
      | ks_add => fun args => App (sig := dsig) ks_add args
      end args
  end.

(** [c s] scales the left factor of each outer product,
    [c (a b^†) = (c a) b^†]. *)
Definition sscalec (c : C) s : sterm X := smap (fun a b => sout (kscale c a) b) s.

Definition ssub s t : sterm X := sadd s (sscalec (-1) t).

(** The linear combination [Σ_k c_k a_k], and sums of brackets. *)
Definition ksum (l : seq (kterm X)) : kterm X := foldr kadd kzero l.

Definition klin (m : nat) (c : 'I_m -> C) (a : 'I_m -> kterm X) : kterm X :=
  ksum [seq kscale (c k) (a k) | k <- enum 'I_m].

Fixpoint sbig a (l : seq (kterm X)) : sterm X :=
  if l is b :: l' then sadd (sket a) (sbig b l') else sket a.

Definition ssum_seq (l : seq (kterm X)) : sterm X :=
  if l is a :: l' then sbig a l' else szero.

Definition ssum (m : nat) (a : 'I_m -> kterm X) : sterm X :=
  ssum_seq [seq a k | k <- enum 'I_m].

(** Scalings, equation (45): [p (a b^†) = (√p a) (√p b)^†], so that
    [p [a] = [√p a]], and [s +_p t]. *)
Definition sscale (p : R) s : sterm X :=
  smap (fun a b => sout (kscale (amp p) a) (kscale (amp p) b)) s.

Definition smix (p : R) s t : sterm X := sadd (sscale p s) (sscale (1 - p) t).

End Terms.

Arguments kzero {X}.
Arguments szero {X}.

Lemma two_argsE (T : Type) (args : 'I_2 -> T) :
  two_args (args ord0) (args ord_max) = args.
Proof.
apply: functional_extensionality => -[[|[|k]] Hi] //=; rewrite /two_args /=.
- by congr args; apply: val_inj.
- by congr args; apply: val_inj.
Qed.

(** *** Terms are built by the smart constructors *)

Lemma kapp_zero X (args : forall i, tm (@dom dsig ks_zero i) X) :
  App (sig := dsig) ks_zero args = kzero.
Proof. by rewrite /kzero; congr App; apply: functional_extensionality_dep; case. Qed.

Lemma kapp_scale X c (args : forall i, tm (@dom dsig (ks_scale c) i) X) :
  App (sig := dsig) (ks_scale c) args = kscale c (args ord0).
Proof.
rewrite /kscale; congr App; apply: functional_extensionality_dep => i.
by rewrite (ord1 i).
Qed.

Lemma kapp_add X (args : forall i, tm (@dom dsig ks_add i) X) :
  App (sig := dsig) ks_add args = kadd (args ord0) (args ord_max).
Proof. by rewrite /kadd (two_argsE (args : 'I_2 -> kterm X)). Qed.

Lemma sapp_add X (args : forall i, tm (@dom dsig ss_add i) X) :
  App (sig := dsig) ss_add args = sadd (args ord0) (args ord_max).
Proof. by rewrite /sadd (two_argsE (args : 'I_2 -> sterm X)). Qed.

Lemma sapp_out X (args : forall i, tm (@dom dsig ss_out i) X) :
  App (sig := dsig) ss_out args = sout (args ord0) (args ord_max).
Proof. by rewrite /sout (two_argsE (args : 'I_2 -> kterm X)). Qed.

(** Induction on ket terms and on terms. *)
Lemma kterm_ind X (P : kterm X -> Prop) :
  (forall x, P (kvar x)) -> P kzero ->
  (forall c a, P a -> P (kscale c a)) ->
  (forall a b, P a -> P b -> P (kadd a b)) ->
  forall a, P a.
Proof.
move=> Hv H0 HZ HD a.
pose Q k : tm k X -> Prop :=
  match k as k0 return tm k0 X -> Prop with sKet => P | sOp => fun _ => True end.
suff /(_ sKet a) : forall k (t : tm k X), Q k t by [].
move=> k t; elim: t => [x | [|c|||] args IH]; rewrite /Q /= //.
- by rewrite kapp_zero.
- by rewrite kapp_scale; exact: HZ (IH ord0).
- by rewrite kapp_add; exact: HD (IH ord0) (IH ord_max).
Qed.

Lemma sterm_ind X (P : sterm X -> Prop) :
  (forall a b, P (sout a b)) ->
  (forall s t, P s -> P t -> P (sadd s t)) ->
  forall s, P s.
Proof.
move=> Hout Hadd s.
pose Q k : tm k X -> Prop :=
  match k as k0 return tm k0 X -> Prop with sKet => fun _ => True | sOp => P end.
suff /(_ sOp s) : forall k (t : tm k X), Q k t by [].
move=> k t; elim: t => [x | [|c|||] args IH]; rewrite /Q /= //.
- by rewrite sapp_add; exact: Hadd (IH ord0) (IH ord_max).
- by rewrite sapp_out.
Qed.

Section Scale.

Variable X : Type.

Implicit Types (a b : kterm X) (s t : sterm X).

Lemma sscalec_out c a b : sscalec c (sout a b) = sout (kscale c a) b.
Proof. by []. Qed.

Lemma sscalec_add c s t : sscalec c (sadd s t) = sadd (sscalec c s) (sscalec c t).
Proof. by []. Qed.

Lemma sscale_out p a b :
  sscale p (sout a b) = sout (kscale (amp p) a) (kscale (amp p) b).
Proof. by []. Qed.

Lemma sscale_add p s t : sscale p (sadd s t) = sadd (sscale p s) (sscale p t).
Proof. by []. Qed.

End Scale.

(** *** Substitution of ket terms for ket variables *)

(** Substitution acts on terms of both sorts; on terms it acts on both
    factors of each outer product. *)
Notation ssubst := subst_term (only parsing).
Notation tsubst := subst_term (only parsing).

Section Subst.

Variables (X Y : Type) (theta : X -> kterm Y).

Local Notation ks := (subst_term theta).

Lemma ksubst_zero : ks kzero = kzero.
Proof. exact: kapp_zero. Qed.

Lemma ksubst_scale c (a : kterm X) : ks (kscale c a) = kscale c (ks a).
Proof. by []. Qed.

Lemma ksubst_add (a b : kterm X) : ks (kadd a b) = kadd (ks a) (ks b).
Proof. exact: kapp_add. Qed.

Lemma ksubst_sub (a b : kterm X) : ks (ksub a b) = ksub (ks a) (ks b).
Proof. by rewrite /ksub ksubst_add. Qed.

Lemma ksubst_sum l : ks (ksum l) = ksum (map ks l).
Proof.
elim: l => [|a l IH]; first exact: ksubst_zero.
by rewrite [ksum _]/= ksubst_add IH.
Qed.

Lemma ksubst_lin m (c : 'I_m -> C) a : ks (klin c a) = klin c (ks \o a).
Proof. by rewrite /klin ksubst_sum; congr ksum; elim: (enum _) => //= ? ? ->. Qed.

Lemma ssubst_out (a b : kterm X) : ssubst theta (sout a b) = sout (ks a) (ks b).
Proof. exact: sapp_out. Qed.

Lemma ssubst_ket (a : kterm X) : ssubst theta (sket a) = sket (ks a).
Proof. exact: ssubst_out. Qed.

Lemma ssubst_zero : ssubst theta (@szero X) = szero.
Proof. by rewrite ssubst_ket ksubst_zero. Qed.

Lemma ssubst_add (s t : sterm X) :
  ssubst theta (sadd s t) = sadd (ssubst theta s) (ssubst theta t).
Proof. exact: sapp_add. Qed.

Lemma ssubst_scalec c (s : sterm X) :
  ssubst theta (sscalec c s) = sscalec c (ssubst theta s).
Proof.
elim/sterm_ind: s => [a b | s t IHs IHt].
  by rewrite sscalec_out !ssubst_out sscalec_out ksubst_scale.
by rewrite sscalec_add !ssubst_add sscalec_add IHs IHt.
Qed.

Lemma ssubst_big a l : ssubst theta (sbig a l) = sbig (ks a) (map ks l).
Proof.
elim: l a => [|b l IH] a; first exact: ssubst_ket.
by rewrite (_ : sbig a (b :: l) = sadd (sket a) (sbig b l)) // ssubst_add IH ssubst_ket.
Qed.

Lemma ssubst_sum m (a : 'I_m -> kterm X) :
  ssubst theta (ssum a) = ssum (ks \o a).
Proof.
rewrite /ssum.
have -> : [seq (ks \o a) k | k <- enum 'I_m] = map ks [seq a k | k <- enum 'I_m].
  by elim: (enum _) => //= ? ? ->.
case: [seq a k | k <- enum 'I_m] => [|b l].
  by rewrite [ssum_seq _]/= ssubst_zero.
exact: ssubst_big.
Qed.

Lemma ssubst_scale p (s : sterm X) :
  ssubst theta (sscale p s) = sscale p (ssubst theta s).
Proof.
elim/sterm_ind: s => [a b | s t IHs IHt].
  by rewrite sscale_out !ssubst_out sscale_out !ksubst_scale.
by rewrite sscale_add !ssubst_add sscale_add IHs IHt.
Qed.

Lemma ssubst_mix p (s t : sterm X) :
  ssubst theta (smix p s t) = smix p (ssubst theta s) (ssubst theta t).
Proof. by rewrite /smix ssubst_add !ssubst_scale. Qed.

Lemma ssubst_sub (s t : sterm X) :
  ssubst theta (ssub s t) = ssub (ssubst theta s) (ssubst theta t).
Proof. by rewrite /ssub ssubst_add ssubst_scalec. Qed.

End Subst.

(** ** Two sorts with an inner product

    Ket terms carry the inner product [<a|b>] of [ℂ^n], and terms carry
    its lift [hsl] to finite-rank maps (see [HilbertSchmidt.v]), which is
    the Hilbert–Schmidt inner product [<s, t> = Tr(s^† t)] ([hsl_hs]) and
    on outer products is [<a a'^†, b b'^†> = <a|b> conj <a'|b'>]. The
    judgments and the rules for equations and inner products are stated
    once for both sorts. *)

Section Sorts.

Variable X : Type.

Definition tzero k : tm k X :=
  match k as k0 return tm k0 X with sKet => kzero | sOp => szero end.

Definition tadd k : tm k X -> tm k X -> tm k X :=
  match k as k0 return tm k0 X -> tm k0 X -> tm k0 X with
  | sKet => @kadd X
  | sOp => @sadd X
  end.

Definition tscale k (c : C) : tm k X -> tm k X :=
  match k as k0 return tm k0 X -> tm k0 X with
  | sKet => kscale c
  | sOp => sscalec c
  end.

Definition tsub k (a b : tm k X) : tm k X := tadd a (tscale (-1) b).

End Sorts.

Arguments tzero {X}.
Arguments tadd {X k}.
Arguments tscale {X k}.
Arguments tsub {X k}.

Section SortSubst.

Variables (X Y : Type) (theta : X -> kterm Y) (k : sort).

Lemma tsubst_zero : tsubst theta (tzero k) = tzero k.
Proof. by case: k; [exact: ksubst_zero | exact: ssubst_zero]. Qed.

Lemma tsubst_add (a b : tm k X) :
  tsubst theta (tadd a b) = tadd (tsubst theta a) (tsubst theta b).
Proof. by case: k a b; [exact: ksubst_add | exact: ssubst_add]. Qed.

Lemma tsubst_scale c (a : tm k X) :
  tsubst theta (tscale c a) = tscale c (tsubst theta a).
Proof. by case: k a; [exact: ksubst_scale | exact: ssubst_scalec]. Qed.

Lemma tsubst_sub (a b : tm k X) :
  tsubst theta (tsub a b) = tsub (tsubst theta a) (tsubst theta b).
Proof. by rewrite /tsub tsubst_add tsubst_scale. Qed.

End SortSubst.

(** ** Judgments (Definition 13) *)

Inductive judg (X : Type) :=
| EqJ (k : sort) of tm k X & tm k X       (** [a = b] of sort [k] *)
| IpJ (k : sort) of tm k X & tm k X & C   (** [<a, b> = c] of sort [k] *)
| SQEqJ of R & sterm X & sterm X.         (** [s =_ε t] *)

Arguments EqJ {X k}.
Arguments IpJ {X k}.

(** The judgments of each sort: [a ≡ b] and [<a|b> = c] on kets, [s = t]
    and the Hilbert–Schmidt product [<s, t> = c] on terms. *)
Notation KEqJ := (@EqJ _ sKet).
Notation KIpJ := (@IpJ _ sKet).
Notation SEqJ := (@EqJ _ sOp).
Notation HsJ := (@IpJ _ sOp).

Definition jsubst (X Y : Type) (theta : X -> kterm Y) (phi : judg X) : judg Y :=
  match phi with
  | @EqJ _ k a b => EqJ (tsubst theta a) (tsubst theta b)
  | @IpJ _ k a b c => IpJ (tsubst theta a) (tsubst theta b) c
  | SQEqJ e s t => SQEqJ e (ssubst theta s) (ssubst theta t)
  end.

Lemma jsubst_eqJ X Y (theta : X -> kterm Y) k (a b : tm k X) :
  jsubst theta (EqJ a b) = EqJ (tsubst theta a) (tsubst theta b).
Proof. by []. Qed.

Lemma jsubst_ipJ X Y (theta : X -> kterm Y) k (a b : tm k X) c :
  jsubst theta (IpJ a b c) = IpJ (tsubst theta a) (tsubst theta b) c.
Proof. by []. Qed.

Lemma jsubst_keq X Y (theta : X -> kterm Y) (a b : kterm X) :
  jsubst theta (KEqJ a b) = KEqJ (subst_term theta a) (subst_term theta b).
Proof. by []. Qed.

Lemma jsubst_ip X Y (theta : X -> kterm Y) (a b : kterm X) c :
  jsubst theta (KIpJ a b c) = KIpJ (subst_term theta a) (subst_term theta b) c.
Proof. by []. Qed.

Lemma jsubst_eq X Y (theta : X -> kterm Y) (s t : sterm X) :
  jsubst theta (SEqJ s t) = SEqJ (ssubst theta s) (ssubst theta t).
Proof. by []. Qed.

Lemma jsubst_qeq X Y (theta : X -> kterm Y) e (s t : sterm X) :
  jsubst theta (SQEqJ e s t) = SQEqJ e (ssubst theta s) (ssubst theta t).
Proof. by []. Qed.

Lemma jsubst_var X (phi : judg X) : jsubst Var phi = phi.
Proof. by case: phi => [k a b | k a b c | e s t] /=; rewrite !subst_term_var. Qed.

Lemma jsubst_comp X Y Z (theta : Y -> kterm Z) (sigma : X -> kterm Y)
    (phi : judg X) :
  jsubst theta (jsubst sigma phi) =
  jsubst (fun x => subst_term theta (sigma x)) phi.
Proof. by case: phi => [k a b | k a b c | e s t] /=; rewrite !subst_term_comp. Qed.

(** The language: equations of both sorts, quantitative equations
    between terms, and hypotheses that are inner products of either
    sort. *)
Definition dlang : language R :=
  @Language R C dsig sOp judg jsubst (fun X k => @EqJ X k) (fun X => @SQEqJ X)
    (fun X k c a b => IpJ a b c) jsubst_var jsubst_comp
    (fun X Y theta k a b => erefl) (fun X Y theta e s t => erefl)
    (fun X Y theta k c a b => erefl).

(** A context [Γ] over the variables [X]: the hypotheses [<x|y> = c]. *)
Notation ctx := (context dlang).

(** ** Models (Definition 14) *)

Section Semantics.

Variable n : nat.

(** Kets are vectors of [ℂ^n] and terms are matrices. *)
Definition dval (k : sort) : Type := if k is sKet then 'cV[C]_n else 'M[C]_n.

Definition dops : algebra_ops dsig dval :=
  fun f => match f return (forall i, dval (@dom dsig f i)) -> dval (@cod dsig f) with
  | ks_zero => fun _ => 0 : 'cV[C]_n
  | ks_scale c => fun v => c *: (v ord0 : 'cV[C]_n)
  | ks_add => fun v => (v ord0 : 'cV[C]_n) + v ord_max
  | ss_add => fun v => (v ord0 : 'M[C]_n) + v ord_max
  | ss_out => fun v => (v ord0 : 'cV[C]_n) *m (v ord_max : 'cV[C]_n)^t*
  end.

Variable X : Type.
Implicit Types (rho : X -> 'cV[C]_n) (a b : kterm X) (s t : sterm X).

(** [⟦a⟧_ι = V_ι a] and [⟦Σ_k a_k b_k^†⟧_ι = Σ_k ⟦a_k⟧ ⟦b_k⟧^*]. *)
Definition kev rho a : 'cV[C]_n := eval_term dops rho a.
Definition sev rho s : 'M[C]_n := eval_term dops rho s.

Lemma kev_var rho x : kev rho (kvar x) = rho x. Proof. by []. Qed.
Lemma kev_zero rho : kev rho kzero = 0. Proof. by []. Qed.
Lemma kev_scale rho c a : kev rho (kscale c a) = c *: kev rho a. Proof. by []. Qed.
Lemma kev_add rho a b : kev rho (kadd a b) = kev rho a + kev rho b. Proof. by []. Qed.

Lemma kev_sub rho a b : kev rho (ksub a b) = kev rho a - kev rho b.
Proof. by rewrite kev_add kev_scale scaleN1r. Qed.

Lemma kev_sum rho l : kev rho (ksum l) = \sum_(a <- l) kev rho a.
Proof.
by elim: l => [|a l IH]; rewrite ?big_nil ?big_cons //= kev_add IH.
Qed.

Lemma kev_lin rho m (c : 'I_m -> C) (a : 'I_m -> kterm X) :
  kev rho (klin c a) = \sum_k c k *: kev rho (a k).
Proof. by rewrite /klin kev_sum big_map big_enum. Qed.

Lemma sev_out rho a b : sev rho (sout a b) = kev rho a *m (kev rho b)^t*.
Proof. by []. Qed.
Lemma sev_ket rho a : sev rho (sket a) = proj (kev rho a). Proof. by []. Qed.
Lemma sev_add rho s t : sev rho (sadd s t) = sev rho s + sev rho t. Proof. by []. Qed.

Lemma sev_zero rho : sev rho szero = 0.
Proof. by rewrite sev_ket kev_zero proj0. Qed.

Lemma sev_scalec rho c s : sev rho (sscalec c s) = c *: sev rho s.
Proof.
elim/sterm_ind: s => [a b | s t IHs IHt].
  by rewrite sscalec_out !sev_out kev_scale -scalemxAl.
by rewrite sscalec_add !sev_add IHs IHt scalerDr.
Qed.

Lemma sev_sub rho s t : sev rho (ssub s t) = sev rho s - sev rho t.
Proof. by rewrite sev_add sev_scalec scaleN1r. Qed.

Lemma sev_big rho a l :
  sev rho (sbig a l) = \sum_(b <- a :: l) proj (kev rho b).
Proof.
elim: l a => [|b l IH] a /=; first by rewrite big_seq1.
by rewrite sev_add IH [RHS]big_cons.
Qed.

Lemma sev_sum rho m (a : 'I_m -> kterm X) :
  sev rho (ssum a) = \sum_k proj (kev rho (a k)).
Proof.
have -> : \sum_k proj (kev rho (a k)) =
          \sum_(b <- [seq a k | k <- enum 'I_m]) proj (kev rho b).
  by rewrite big_map big_enum.
rewrite /ssum; case: [seq a k | k <- enum 'I_m] => [|b l].
  by rewrite big_nil [ssum_seq _]/= sev_zero.
exact: sev_big.
Qed.

Lemma sev_scale rho p s : 0 <= p -> sev rho (sscale p s) = p%:C *: sev rho s.
Proof.
move=> p_ge0; elim/sterm_ind: s => [a b | s t IHs IHt].
  rewrite sscale_out !sev_out !kev_scale trmxC_scale -scalemxAl -scalemxAr scalerA.
  by rewrite amp_conj amp_sq.
by rewrite sscale_add !sev_add IHs IHt scalerDr.
Qed.

Lemma sev_mix rho p s t : 0 <= p <= 1 ->
  sev rho (smix p s t) = p%:C *: sev rho s + (1 - p%:C) *: sev rho t.
Proof.
case/andP=> p_ge0 p_le1.
by rewrite sev_add !sev_scale ?subr_ge0 // rmorphB rmorph1.
Qed.

(** The values of each sort, and their inner products: [<u|v>] on
    vectors, and on matrices its lift [hsl] (see [HilbertSchmidt.v]),
    which is [<A, B> = Tr(A^† B)] ([hsl_hs]). Both are inner products, so
    the rules for inner products are sound for both sorts at once. *)
Definition val k : lmodType C :=
  if k is sKet then GRing.Lmodule.clone C 'cV[C]_n _
  else GRing.Lmodule.clone C 'M[C]_n _.

Definition gev rho k : tm k X -> val k :=
  match k as k0 return tm k0 X -> val k0 with
  | sKet => kev rho
  | sOp => sev rho
  end.

Definition gip k : HilbertSchmidt.inner_product (val k) :=
  match k as k0 return HilbertSchmidt.inner_product (val k0) with
  | sKet => @cdot_ip n
  | sOp => @hsl_ip n
  end.

Lemma gev_zero rho k : gev rho (tzero k) = 0.
Proof. by case: k; [exact: kev_zero | exact: sev_zero]. Qed.

Lemma gev_add rho k (a b : tm k X) : gev rho (tadd a b) = gev rho a + gev rho b.
Proof. by case: k a b. Qed.

Lemma gev_scale rho k c (a : tm k X) : gev rho (tscale c a) = c *: gev rho a.
Proof. by case: k a => a; [exact: kev_scale | exact: sev_scalec]. Qed.

Lemma gev_sub rho k (a b : tm k X) : gev rho (tsub a b) = gev rho a - gev rho b.
Proof. by rewrite /tsub gev_add gev_scale scaleN1r. Qed.

(** The judgments under an assignment. A quantitative equation asks for
    [T(⟦s⟧, ⟦t⟧) <= ε], which fails when [⟦s⟧] or [⟦t⟧] is not a
    density matrix. *)
Definition dsat rho (phi : judg X) : Prop :=
  match phi with
  | @EqJ _ k a b => gev rho a = gev rho b
  | @IpJ _ k a b c => HilbertSchmidt.ip (gip k) (gev rho a) (gev rho b) = c
  | SQEqJ e s t => (T (sev rho s) (sev rho t) <= e%:E)%E
  end.

End Semantics.

Arguments dops : clear implicits.
Arguments gev {n X} rho {k}.
Arguments gip {n} k.

Lemma kev_subst n X Y (rho : Y -> 'cV[C]_n) (theta : X -> kterm Y)
    (a : kterm X) :
  kev rho (subst_term theta a) = kev (fun x => kev rho (theta x)) a.
Proof. exact: eval_term_subst. Qed.

Lemma sev_subst n X Y (rho : Y -> 'cV[C]_n) (theta : X -> kterm Y)
    (s : sterm X) :
  sev rho (ssubst theta s) = sev (fun x => kev rho (theta x)) s.
Proof. exact: eval_term_subst. Qed.

Lemma dsat_subst n X Y (rho : Y -> 'cV[C]_n) (theta : X -> kterm Y)
    (phi : judg X) :
  dsat rho (jsubst theta phi) <-> dsat (fun x => kev rho (theta x)) phi.
Proof.
by case: phi => [[] a b | [] a b c | e s t] /=; rewrite ?kev_subst ?sev_subst.
Qed.

(** A hypothesis [<u, v> = c] holds when the inner product of [u] and
    [v], of either sort, is [c]. *)
Definition dhyp n k : dval n k -> dval n k -> C -> Prop :=
  match k as k0 return dval n k0 -> dval n k0 -> C -> Prop with
  | sKet => fun u v c => cdot u v = c
  | sOp => fun A B c => hsl A B = c
  end.

Lemma dsat_eq n X (rho : X -> 'cV[C]_n) k (a b : tm k X) :
  dsat rho (EqJ a b) <-> eval_term (dops n) rho a = eval_term (dops n) rho b.
Proof. by case: k a b => a b; exact: iff_refl. Qed.

Lemma dsat_qeq n X (rho : X -> 'cV[C]_n) e (s t : sterm X) :
  dsat rho (SQEqJ e s t) <->
  (T (eval_term (dops n) rho s) (eval_term (dops n) rho t) <= e%:E)%E.
Proof. exact: iff_refl. Qed.

Lemma dsat_hyp n X (rho : X -> 'cV[C]_n) k c (a b : tm k X) :
  dsat rho (IpJ a b c) <->
  dhyp (eval_term (dops n) rho a) (eval_term (dops n) rho b) c.
Proof. by case: k a b => a b; exact: iff_refl. Qed.

(** The model in dimension [n]: ket variables go to [ℂ^n], terms to
    matrices, and quantitative equations are bounds on [T]. *)
Definition dmodel (n : nat) : model dlang :=
  @Model _ dlang (dval n) (dops n) (@dhyp n) (fun A B : 'M[C]_n => T A B)
    (fun X => @dsat n X) (@dsat_subst n) (@dsat_eq n) (@dsat_qeq n)
    (@dsat_hyp n).

(** [Γ ⊨ φ]: every model of [Γ], in every dimension, satisfies [φ]. *)
Definition dconsequence (G : ctx) (phi : judg (cvar G)) : Prop :=
  consequence dmodel G phi.

Arguments dconsequence : clear implicits.

(** ** The rules in context *)

(** The indices [dirac_idx] and [coh_idx] of DIRAC and COH are in
    [DensityGraphs.v]: DIRAC has index [1/2 (1 - c)] for
    [<[a], [b]> = |<a|b>|^2 = c], and COH is computed from the
    Hilbert–Schmidt products [c_kl = <f_k f_l^†, g_l g_k^†>], [k != l],
    which are the mirror overlaps [ω_kl]. *)

(** The premises of COH. [<[f_k], [f_l]> = δ_kl] says that the [f_k] are
    orthonormal. *)
Definition coh_prem X (m : nat) (f g : 'I_m -> kterm X) (e : 'I_m -> R)
    (c : 'I_m -> 'I_m -> C) (psi : judg X) : Prop :=
  [\/ exists k, psi = SQEqJ (e k) (sket (f k)) (sket (g k)),
      exists k l, psi = HsJ (sket (f k)) (sket (f l)) (k == l)%:R,
      exists k l, psi = HsJ (sket (g k)) (sket (g l)) (k == l)%:R
    | exists k l, k != l /\ psi = HsJ (sout (f k) (f l)) (sout (g l) (g k)) (c k l)].

(** The rules of the theory beyond the structural ones. The axioms (43)
    of a vector space derive the ket equations [a ≡ b]. CONJ, LIN, LIN_0
    and KNULL hold for both sorts: they compute inner products by
    sesquilinearity and derive an equation from a vanishing norm. LIFT
    computes the Hilbert–Schmidt product of two outer products from inner
    products of kets; ZERO, ENS and ASSOC are the exact rules, and KET,
    from [<a - b|a - b> = 0] to [[a] = [b]], is KNULL followed by OUT_KEQ
    ([cd_ket]); DIRAC, MIX and COH are the quantitative rules of Figure 4
    beyond LA and MAX, with the premises of DIRAC and COH stated by
    Hilbert–Schmidt products. Every rule has the same context on every
    line. *)
Inductive crule (X : Type) : (judg X -> Prop) -> judg X -> Prop :=
(* the axioms (43) of a vector space *)
| CR_KAddC a b : crule (fun _ => False) (KEqJ (kadd a b) (kadd b a))
| CR_KAddA a b c :
    crule (fun _ => False) (KEqJ (kadd (kadd a b) c) (kadd a (kadd b c)))
| CR_KAdd0 a : crule (fun _ => False) (KEqJ (kadd a kzero) a)
| CR_KScale0 a : crule (fun _ => False) (KEqJ (kscale 0 a) kzero)
| CR_KScaleDr c a b :
    crule (fun _ => False)
      (KEqJ (kscale c (kadd a b)) (kadd (kscale c a) (kscale c b)))
| CR_KScaleDl c e a :
    crule (fun _ => False)
      (KEqJ (kscale (c + e) a) (kadd (kscale c a) (kscale e a)))
| CR_KScaleA c e a :
    crule (fun _ => False) (KEqJ (kscale c (kscale e a)) (kscale (c * e) a))
| CR_KScale1 a : crule (fun _ => False) (KEqJ (kscale 1 a) a)
(* a term of norm zero is zero, so the context can force an equation *)
| CR_KNull k (a b : tm k X) : crule (eq (IpJ (tsub a b) (tsub a b) 0)) (EqJ a b)
(* inner products, of either sort *)
| CR_Conj k (a b : tm k X) c : crule (eq (IpJ a b c)) (IpJ b a (conjC c))
| CR_Lin k (a b b' : tm k X) c c' (beta gamma : C) :
    crule (fun psi => psi = IpJ a b c \/ psi = IpJ a b' c')
      (IpJ a (tadd (tscale beta b) (tscale gamma b')) (beta * c + gamma * c'))
| CR_Lin0 k (a : tm k X) : crule (fun _ => False) (IpJ a (tzero k) 0)
(* the lifted inner product of outer products *)
| CR_Lift a a' b b' c c' :
    crule (fun psi => psi = KIpJ a b c \/ psi = KIpJ a' b' c')
      (HsJ (sout a a') (sout b b') (c * conjC c'))
(* exact rules *)
| CR_Zero s : crule (fun _ => False) (SEqJ (sadd s (sket kzero)) s)
| CR_Ens m (U : 'M[C]_m) (a : 'I_m -> kterm X) :
    U \is unitarymx ->
    crule (fun _ => False) (SEqJ (ssum a) (ssum (fun l => klin (U l) a)))
| CR_Assoc s t u :
    crule (fun _ => False) (SEqJ (sadd (sadd s t) u) (sadd s (sadd t u)))
(* quantitative rules *)
| CR_Dirac a b (c : R) :
    crule (fun psi => [\/ psi = HsJ (sket a) (sket a) 1,
                          psi = HsJ (sket b) (sket b) 1
                        | psi = HsJ (sket a) (sket b) c%:C])
      (SQEqJ (dirac_idx c) (sket a) (sket b))
| CR_Mix p e e' s t s' t' :
    0 <= p <= 1 ->
    crule (fun psi => psi = SQEqJ e s t \/ psi = SQEqJ e' s' t')
      (SQEqJ (p * e + (1 - p) * e') (smix p s s') (smix p t t'))
| CR_Coh m (f g : 'I_m -> kterm X) (w e : 'I_m -> R) (c : 'I_m -> 'I_m -> C) :
    (forall k, 0 <= w k) -> \sum_k w k = 1 ->
    crule (coh_prem f g e c)
      (SQEqJ (coh_idx w e c)
        (ssum (fun k => kscale (amp (w k)) (f k)))
        (ssum (fun k => kscale (amp (w k)) (g k)))).

Arguments CR_KNull {X} k a b.
Arguments CR_Conj {X} k a b c.
Arguments CR_Lin {X} k a b b' c c' beta gamma.
Arguments CR_Lin0 {X} k a.
Definition crules : theory dlang := fun X => @crule X.

(** The theory: the structural rules and [crules]. *)
Definition ctheory : theory dlang := theory_union struct_rules crules.

(** [Γ ⊢ φ]. *)
Notation cderives G phi := (derives ctheory G phi).

(** *** The rules are closed under substitution *)

Lemma crule_subst X Y (theta : X -> kterm Y) P phi :
  crule P phi ->
  exists2 P' : judg Y -> Prop, crule P' (jsubst theta phi) &
    forall psi', P' psi' -> exists2 psi, P psi & psi' = jsubst theta psi.
Proof.
have noprem (Q : judg X -> Prop) :
    forall psi' : judg Y, False -> exists2 psi, Q psi & psi' = jsubst theta psi by [].
case=> {P phi}; rewrite ?jsubst_keq ?jsubst_ip ?jsubst_eq ?jsubst_qeq.
- by move=> a b; rewrite jsubst_keq !ksubst_add; eexists; [exact: CR_KAddC | exact: noprem].
- move=> a b c; rewrite jsubst_keq !ksubst_add.
  by eexists; [exact: CR_KAddA | exact: noprem].
- move=> a; rewrite jsubst_keq ksubst_add ksubst_zero.
  by eexists; [exact: CR_KAdd0 | exact: noprem].
- move=> a; rewrite jsubst_keq ksubst_scale ksubst_zero.
  by eexists; [exact: CR_KScale0 | exact: noprem].
- move=> c a b; rewrite jsubst_keq !ksubst_scale !ksubst_add.
  by eexists; [exact: CR_KScaleDr | exact: noprem].
- move=> c e a; rewrite jsubst_keq ksubst_add !ksubst_scale.
  by eexists; [exact: CR_KScaleDl | exact: noprem].
- move=> c e a; rewrite jsubst_keq !ksubst_scale.
  by eexists; [exact: CR_KScaleA | exact: noprem].
- move=> a; rewrite jsubst_keq ksubst_scale.
  by eexists; [exact: CR_KScale1 | exact: noprem].
- move=> k a b; eexists.
    by rewrite jsubst_eqJ; exact: (CR_KNull k (tsubst theta a) (tsubst theta b)).
  by move=> _ <-; exists (IpJ (tsub a b) (tsub a b) 0) => //; rewrite jsubst_ipJ tsubst_sub.
- move=> k a b c; eexists; first by rewrite jsubst_ipJ; exact: CR_Conj.
  by move=> _ <-; exists (IpJ a b c); last rewrite jsubst_ipJ.
- move=> k a b b' c c' beta gamma.
  exists (fun psi => psi = IpJ (tsubst theta a) (tsubst theta b) c \/
                     psi = IpJ (tsubst theta a) (tsubst theta b') c').
    by rewrite jsubst_ipJ tsubst_add !tsubst_scale; exact: CR_Lin.
  move=> _ [-> | ->]; [exists (IpJ a b c); first by left | exists (IpJ a b' c'); first by right].
  + by rewrite jsubst_ipJ.
  + by rewrite jsubst_ipJ.
- move=> k a; exists (fun _ => False) => //.
  by rewrite jsubst_ipJ tsubst_zero; exact: CR_Lin0.
- move=> a a' b b' c c'.
  exists (fun psi => psi = KIpJ (subst_term theta a) (subst_term theta b) c \/
                     psi = KIpJ (subst_term theta a') (subst_term theta b') c').
    by rewrite jsubst_ipJ !ssubst_out; exact: CR_Lift.
  by move=> _ [-> | ->]; [exists (KIpJ a b c); first left | exists (KIpJ a' b' c'); first right].
- move=> s; exists (fun _ => False) => //.
  by rewrite jsubst_eq ssubst_add ssubst_ket ksubst_zero; exact: CR_Zero.
- move=> m U a HU; exists (fun _ => False) => //.
  rewrite jsubst_eq !ssubst_sum.
  have -> : subst_term theta \o (fun l => klin (U l) a) =
            fun l => klin (U l) (subst_term theta \o a).
    by apply: functional_extensionality => l /=; rewrite ksubst_lin.
  exact: CR_Ens.
- move=> s t u; exists (fun _ => False) => //.
  by rewrite jsubst_eq !ssubst_add; exact: CR_Assoc.
- move=> a b c.
  exists (fun psi =>
    [\/ psi = HsJ (sket (subst_term theta a)) (sket (subst_term theta a)) 1,
        psi = HsJ (sket (subst_term theta b)) (sket (subst_term theta b)) 1
      | psi = HsJ (sket (subst_term theta a)) (sket (subst_term theta b)) c%:C]).
    by rewrite jsubst_qeq !ssubst_ket; exact: CR_Dirac.
  move=> _ [-> | -> | ->];
    [exists (HsJ (sket a) (sket a) 1) | exists (HsJ (sket b) (sket b) 1)
    | exists (HsJ (sket a) (sket b) c%:C)]; rewrite ?jsubst_ipJ ?ssubst_ket //.
  + exact: Or31.
  + exact: Or32.
  + exact: Or33.
- move=> p e e' s t s' t' p01.
  exists (fun psi => psi = SQEqJ e (ssubst theta s) (ssubst theta t) \/
                     psi = SQEqJ e' (ssubst theta s') (ssubst theta t')).
    by rewrite jsubst_qeq !ssubst_mix; exact: CR_Mix.
  by move=> _ [-> | ->]; [exists (SQEqJ e s t); first left | exists (SQEqJ e' s' t'); first right].
- move=> m f g w e c w_ge0 w_sum.
  exists (coh_prem (subst_term theta \o f) (subst_term theta \o g) e c).
    by rewrite jsubst_qeq !ssubst_sum; exact: CR_Coh.
  move=> _ [[k ->] | [k [l ->]] | [k [l ->]] | [k [l [kl ->]]]].
  + exists (SQEqJ (e k) (sket (f k)) (sket (g k))); first by apply: Or41; exists k.
    by rewrite jsubst_qeq !ssubst_ket.
  + exists (HsJ (sket (f k)) (sket (f l)) (k == l)%:R); first by apply: Or42; exists k, l.
    by rewrite jsubst_ipJ !ssubst_ket.
  + exists (HsJ (sket (g k)) (sket (g l)) (k == l)%:R); first by apply: Or43; exists k, l.
    by rewrite jsubst_ipJ !ssubst_ket.
  + exists (HsJ (sout (f k) (f l)) (sout (g l) (g k)) (c k l)).
      by apply: Or44; exists k, l.
    by rewrite jsubst_ipJ !ssubst_out.
Qed.

Lemma crules_closed : subst_closed crules.
Proof. exact: crule_subst. Qed.

Lemma ctheory_closed : subst_closed ctheory.
Proof. exact: subst_closed_union (@struct_rules_closed _ dlang) crules_closed. Qed.

(** ** Proposition 4 (Substitution)

    If [θ] maps the variables of [Γ] to ket terms with
    [Δ ⊢ <θx|θy> = c] for every hypothesis [<x|y> = c] of [Γ], then
    [Γ ⊢ J] gives [Δ ⊢ Jθ]. With [θ] the identity it is the cut rule. *)
Theorem ctx_subst (G D : ctx) (theta : cvar G -> kterm (cvar D))
    (phi : judg (cvar G)) :
  (forall x y c, chyp G x y c -> cderives D (KIpJ (theta x) (theta y) c)) ->
  cderives G phi -> cderives D (jsubst theta phi).
Proof. by move=> Htheta; apply: derives_subst ctheory_closed Htheta. Qed.

(** ** Soundness *)

(** ENS: a unitary combination of an ensemble mixes to the same matrix.
    The ensemble of [m] vectors is the matrix with these rows. *)
Definition ensv n m (v : 'I_m -> 'cV[C]_n) : 'M[C]_(m, n) :=
  \matrix_(k, j) v k j ord0.

Lemma sum_proj_ens n m (v : 'I_m -> 'cV[C]_n) :
  \sum_k proj (v k) = ((ensv v)^t* *m ensv v)^T.
Proof.
apply/matrixP => i j; rewrite summxE !mxE.
by apply: eq_bigr => k _; rewrite !mxE big_ord1 !mxE mulrC.
Qed.

Lemma ensv_lin n m (U : 'M[C]_m) (v : 'I_m -> 'cV[C]_n) :
  ensv (fun l => \sum_k U l k *: v k) = U *m ensv v.
Proof.
apply/matrixP => l j; rewrite !mxE summxE.
by apply: eq_bigr => k _; rewrite !mxE.
Qed.

Lemma sum_proj_unitary n m (U : 'M[C]_m) (v : 'I_m -> 'cV[C]_n) :
  U \is unitarymx -> \sum_l proj (\sum_k U l k *: v k) = \sum_k proj (v k).
Proof.
move=> HU; rewrite (sum_proj_ens (fun l => \sum_k U l k *: v k)) sum_proj_ens.
rewrite ensv_lin trmxC_mul mulmxA -[_ *m U^t* *m U]mulmxA.
by rewrite unitary_trmxCV ?mulmx1.
Qed.

(** Each rule is sound under every assignment, in every dimension. A
    quantitative rule builds a layered graph from the graphs of its
    premises ([graph_of_T]) whose cost is at most its index, and the
    graph bounds [T] ([T_le_graph]). *)
Lemma crule_sound_at n X (rho : X -> 'cV[C]_n) P phi :
  crule P phi -> (forall psi, P psi -> dsat rho psi) -> dsat rho phi.
Proof.
case=> {P phi} /=.
- by move=> a b _; rewrite !kev_add addrC.
- by move=> a b c _; rewrite !kev_add addrA.
- by move=> a _; rewrite kev_add kev_zero addr0.
- by move=> a _; rewrite kev_scale kev_zero scale0r.
- by move=> c a b _; rewrite kev_scale !kev_add !kev_scale scalerDr.
- by move=> c e a _; rewrite kev_add !kev_scale scalerDl.
- by move=> c e a _; rewrite !kev_scale scalerA.
- by move=> a _; rewrite kev_scale scale1r.
- move=> k a b /(_ _ erefl) /=; rewrite gev_sub => /HilbertSchmidt.ip_eq0 /eqP.
  by rewrite subr_eq0 => /eqP.
- by move=> k a b c /(_ _ erefl) /= <-; exact: HilbertSchmidt.ip_conj.
- move=> k a b b' c c' beta gamma H.
  have /= <- := H _ (or_introl erefl); have /= <- := H _ (or_intror erefl).
  by rewrite gev_add !gev_scale HilbertSchmidt.ip_linear.
- by move=> k a _ /=; rewrite gev_zero HilbertSchmidt.ip0r.
- move=> a a' b b' c c' H.
  have /= <- := H _ (or_introl erefl); have /= <- := H _ (or_intror erefl).
  by rewrite !sev_out hsl_outer.
- by move=> s _; rewrite sev_add sev_zero addr0.
- move=> m U a HU _; rewrite !sev_sum.
  have -> : \sum_l proj (kev rho (klin (U l) a)) =
            \sum_l proj (\sum_k U l k *: kev rho (a k)).
    by apply: eq_bigr => l _; rewrite kev_lin.
  by rewrite sum_proj_unitary.
- by move=> s t u _; rewrite !sev_add addrA.
- (* DIRAC: the atom of the edge from the vector of [a] to that of [b] *)
  move=> a b c H.
  have Ha : cdot (kev rho a) (kev rho a) = 1.
    by apply: unit_of_hsl; exact: H _ (Or31 _ _ erefl).
  have Hb : cdot (kev rho b) (kev rho b) = 1.
    by apply: unit_of_hsl; exact: H _ (Or32 _ _ erefl).
  have Hab : nsq (cdot (kev rho a) (kev rho b)) = c.
    by apply: complexI; rewrite nsqE -hsl_proj; exact: H _ (Or33 _ _ erefl).
  have HG := edge_transports Ha Hb.
  by apply: le_trans (T_le_graph HG) _; rewrite lee_fin (gcost_pure Ha HG) Hab.
- (* MIX: the layered graphs of the premises side by side *)
  move=> p e e' s t s' t' p01 H.
  have /= /graph_of_T [G HG leG] := H _ (or_introl erefl).
  have /= /graph_of_T [G' HG' leG'] := H _ (or_intror erefl).
  have /andP[p_ge0 p_le1] := p01.
  have pC_ge0 : 0 <= p%:C :> C by rewrite ler0c.
  have pC_le1 : p%:C <= 1 :> C by rewrite -(rmorph1 (real_complex R)) lecR.
  have Htr : transports (csum p%:C G G') (sev rho (smix p s s')) (sev rho (smix p t t')).
    by rewrite !sev_mix //; exact: transports_csum.
  apply: le_trans (T_le_graph Htr) _.
  have E := ginterp_csum G G' pC_ge0 pC_le1.
  rewrite lee_fin (gcost_convex _ (ginterp_herm G) (ginterp_herm G') _ _ E) ?subr_ge0 //.
  rewrite -(rmorph1 (real_complex R)) -rmorphB /=.
  by rewrite lerD // ler_wpM2l // subr_ge0.
- (* COH: the layer of Lemma 8 built from the vectors of [f] and [g], whose
     mirror overlaps are [ω_kl = <f_k f_l^†, g_l g_k^†> = c_kl] *)
  move=> m f g w e c w_ge0 w_sum H.
  have Fo : forall k l, cdot (kev rho (f k)) (kev rho (f l)) = (k == l)%:R.
    apply: (orthonormal_of_hsl (F := fun k => kev rho (f k))) => k l.
    by apply: (H (HsJ (sket (f k)) (sket (f l)) _)); apply: Or42; exists k, l.
  have Go : forall k l, cdot (kev rho (g k)) (kev rho (g l)) = (k == l)%:R.
    apply: (orthonormal_of_hsl (F := fun k => kev rho (g k))) => k l.
    by apply: (H (HsJ (sket (g k)) (sket (g l)) _)); apply: Or43; exists k, l.
  have He k : dirac_idx (nsq (cdot (kev rho (f k)) (kev rho (g k)))) <= e k.
    have /= /graph_of_T [Gk HGk leGk] :
        dsat rho (SQEqJ (e k) (sket (f k)) (sket (g k))).
      by apply: H; apply: Or41; exists k.
    by rewrite -(gcost_pure _ HGk) // Fo eqxx.
  have Hc : coh_idx w e c =
            coh_idx w e (fun k l => cdot (kev rho (f k)) (kev rho (g l)) *
                                    conjC (cdot (kev rho (f l)) (kev rho (g k)))).
    apply: eq_coh_idx => k l kl.
    have <- : hsl (kev rho (f k) *m (kev rho (f l))^t*)
                (kev rho (g l) *m (kev rho (g k))^t*) = c k l.
      apply: (H (HsJ (sout (f k) (f l)) (sout (g l) (g k)) _)).
      by apply: Or44; exists k, l.
    by rewrite hsl_outer.
  have Htr : transports
      (atom (coh_layer (fun k => kev rho (f k)) (fun k => kev rho (g k)) w))
      (sev rho (ssum (fun k => kscale (amp (w k)) (f k))))
      (sev rho (ssum (fun k => kscale (amp (w k)) (g k)))).
    rewrite !sev_sum; split.
    + by rewrite /is_lgraph gmass_atom coh_layer_mass.
    + by rewrite margL_mx big_seq1 coh_layer_margL.
    + by rewrite margR_mx big_seq1 coh_layer_margR.
  apply: le_trans (T_le_graph Htr) _.
  rewrite lee_fin gcostRe ginterp_atom coh_layer_cost // Hc.
  exact: coh_idx_le w_ge0 He.
Qed.

Lemma crules_sound n : models (dmodel n) crules.
Proof.
move=> G P phi HR Hprem rho.
by apply: crule_sound_at HR _ => psi /Hprem; apply.
Qed.

(** ** Theorem 7 (Soundness in context)

    Every model of [Γ], in every dimension, satisfies what is derivable
    from [Γ]: inner products, equations and quantitative equations. *)
Lemma ctheory_sound n : models (dmodel n) ctheory.
Proof. exact: models_union (struct_rules_sound _) (@crules_sound n). Qed.

Theorem ctx_sound (G : ctx) (phi : judg (cvar G)) :
  cderives G phi -> dconsequence G phi.
Proof. exact: derives_consequence ctheory_sound. Qed.

Corollary ctx_sound_ip (G : ctx) a b c :
  cderives G (KIpJ a b c) ->
  forall n (iota : interpretation G (dmodel n)),
    cdot (kev iota a) (kev iota b) = c.
Proof. by move=> /ctx_sound H n iota; exact: H n iota. Qed.

Corollary ctx_sound_eq (G : ctx) s t :
  cderives G (SEqJ s t) ->
  forall n (iota : interpretation G (dmodel n)), sev iota s = sev iota t.
Proof. by move=> /ctx_sound H n iota; exact: H n iota. Qed.

(** Item 3: a layered graph transports [⟦s⟧_ι] to [⟦t⟧_ι] at
    antisymmetric cost at most [ε], and so [T(⟦s⟧_ι, ⟦t⟧_ι) <= ε]. *)
Corollary ctx_sound_graph (G : ctx) e s t :
  cderives G (SQEqJ e s t) ->
  forall n (iota : interpretation G (dmodel n)),
    exists2 L : lgraph n, transports L (sev iota s) (sev iota t) &
      gcost Pasym L <= e.
Proof.
move=> /ctx_sound H n iota; have /= HT := H n iota.
exact: graph_of_T HT.
Qed.
