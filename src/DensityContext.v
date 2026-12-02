(** * Ket variables in place of a basis (Section 9.10)

    The quantitative equational theory of density matrices over ket
    variables and a context of inner products, as an instance of the
    quantitative theories of [QuantitativeTheory.v].

    - Ket terms [x | 0 | αa | a + a] are the terms of the signature
      [ket_sig] over the ket variables, and terms [[a] | s + s] are the
      terms of the signature [state_sig] whose leaves are ket terms.
    - A context [Γ] is a set of hypotheses [<x|y> = c] (Definition 13): a
      [context] of [dlang], whose labels are complex numbers.
    - A model of [Γ] in dimension [n] (Definition 14) is an assignment
      [ι : X -> ℂ^n] that preserves the hypotheses of [Γ]: an
      [interpretation] of [Γ] in [dmodel n]. It extends to terms linearly,
      [⟦a⟧ = V_ι a] and [⟦Σ_k [a_k]⟧ = Σ_k ⟦a_k⟧ ⟦a_k⟧^*]. [Γ ⊨ φ] when
      [φ] holds in every model of [Γ] in every dimension ([dconsequence]).
    - Besides [<a|b> = c], [s = t] and [s =_ε t] there is the judgment
      [a ≡ b] between ket terms. The axioms (43) of a vector space are
      rules that derive it, and IP_KEQ and KET_KEQ use it, so ket terms
      are read modulo (43) inside the theory. KNULL derives [a ≡ b] from
      [<a - b|a - b> = 0], so that a context which forces two kets to be
      equal makes them derivably equal.
    - The rules in context are the theory [crules]. [HYP] is the generic
      rule [D_Hyp], the only rule that reads [Γ].

    Theorem 7 (soundness in context) is [ctx_sound] and [ctx_sound_graph],
    and Proposition 4 (substitution) is [ctx_subst]. The basis as a
    context and Corollary 5 are in [DensityContextBasis.v], Theorem 8
    (completeness for contexts that give every inner product) is in
    [DensityContextCompleteness.v], and the failure of completeness on
    contexts that leave entries open is in
    [DensityContextIncompleteness.v]. *)

From QOT Require Import Prelude Tensor QuantumStates PSD SymAsym Cost.
From QOT Require Import QuantumOptimalTransport LayeredGraphs GraphOperations.
From QOT Require Import GraphCost GraphOptimality.
From mathcomp Require Import boolp classical_sets.
From mathcomp.algebra_tactics Require Import ring lra.
From Stdlib Require Import Logic.FunctionalExtensionality.
From Template Require Import Signature QuantitativeTheory.
From Template Require Import DensityTerms DensityEquality DensityDeduction.
From Template Require Import DensitySoundness DensityCompleteness.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Local Open Scope ring_scope.

(** ** Terms over variables *)

Inductive ket_sym := ks_zero | ks_scale of C | ks_add.

Definition ket_arity (f : ket_sym) : nat :=
  match f with ks_zero => 0 | ks_scale _ => 1 | ks_add => 2 end.

Definition ket_sig : signature := {| sym := ket_sym; arity := ket_arity |}.

Inductive state_sym := ss_add.

Definition state_sig : signature :=
  {| sym := state_sym; arity := fun _ => 2 |}.

(** Ket terms over the variables [X], and terms, whose leaves [Var a] are
    the brackets [[a]]. *)
Definition kterm (X : Type) := Signature.term ket_sig X.
Definition sterm (X : Type) := Signature.term state_sig (kterm X).

Definition no_args (T : Type) : 'I_0 -> T.
Proof. by case. Defined.

Definition two_args (T : Type) (a b : T) (i : 'I_2) : T :=
  if i == ord0 then a else b.

Section Terms.

Variable X : Type.

Implicit Types (a b : kterm X) (s t : sterm X).

Definition kvar (x : X) : kterm X := Var x.
Definition kzero : kterm X := App (sig := ket_sig) ks_zero (no_args _).
Definition kscale (c : C) a : kterm X :=
  App (sig := ket_sig) (ks_scale c) (fun _ => a).
Definition kadd a b : kterm X := App (sig := ket_sig) ks_add (two_args a b).
Definition ksub a b : kterm X := kadd a (kscale (-1) b).

Definition sket a : sterm X := Var a.
Definition sadd s t : sterm X := App (sig := state_sig) ss_add (two_args s t).

(** The linear combination [Σ_k c_k a_k], and sums of brackets, as in
    [DensityTerms.v] and [DensityEquality.v]. *)
Definition ksum (l : seq (kterm X)) : kterm X := foldr kadd kzero l.

Definition klin (m : nat) (c : 'I_m -> C) (a : 'I_m -> kterm X) : kterm X :=
  ksum [seq kscale (c k) (a k) | k <- enum 'I_m].

Fixpoint sbig a (l : seq (kterm X)) : sterm X :=
  if l is b :: l' then sadd (sket a) (sbig b l') else sket a.

Definition ssum_seq (l : seq (kterm X)) : sterm X :=
  if l is a :: l' then sbig a l' else sket kzero.

Definition ssum (m : nat) (a : 'I_m -> kterm X) : sterm X :=
  ssum_seq [seq a k | k <- enum 'I_m].

(** Scalings, equation (45): [p [a] = [√p a]], and [s +_p t]. *)
Definition sscale (p : R) s : sterm X :=
  subst_term (fun a => Var (kscale (amp p) a)) s.

Definition smix (p : R) s t : sterm X := sadd (sscale p s) (sscale (1 - p) t).

End Terms.

Arguments kzero {X}.

(** *** Substitution of ket terms for ket variables *)

Section Subst.

Variables (X Y : Type) (theta : X -> kterm Y).

Local Notation ks := (subst_term theta).

(** On terms, substitution acts on the leaves. *)
Definition ssubst (s : sterm X) : sterm Y :=
  subst_term (fun a => Var (ks a)) s.

Lemma two_args_comp (T T' : Type) (f : T -> T') a b :
  f \o two_args a b = two_args (f a) (f b).
Proof. by apply: functional_extensionality => i; rewrite /two_args /=; case: ifP. Qed.

Lemma no_args_comp (T T' : Type) (f : T -> T') : f \o no_args T = no_args T'.
Proof. by apply: functional_extensionality; case. Qed.

Lemma ksubst_zero : ks kzero = kzero.
Proof. by rewrite /kzero /= no_args_comp. Qed.

Lemma ksubst_scale c a : ks (kscale c a) = kscale c (ks a).
Proof. by []. Qed.

Lemma ksubst_add a b : ks (kadd a b) = kadd (ks a) (ks b).
Proof. by rewrite /kadd /= two_args_comp. Qed.

Lemma ksubst_sub a b : ks (ksub a b) = ksub (ks a) (ks b).
Proof. by rewrite /ksub ksubst_add. Qed.

Lemma ksubst_sum l : ks (ksum l) = ksum (map ks l).
Proof.
elim: l => [|a l IH]; first exact: ksubst_zero.
by rewrite [ksum _]/= ksubst_add IH.
Qed.

Lemma ksubst_lin m (c : 'I_m -> C) a : ks (klin c a) = klin c (ks \o a).
Proof. by rewrite /klin ksubst_sum; congr ksum; elim: (enum _) => //= ? ? ->. Qed.

Lemma ssubst_ket a : ssubst (sket a) = sket (ks a).
Proof. by []. Qed.

Lemma ssubst_add s t : ssubst (sadd s t) = sadd (ssubst s) (ssubst t).
Proof. by rewrite /ssubst /sadd /= two_args_comp. Qed.

Lemma ssubst_big a l : ssubst (sbig a l) = sbig (ks a) (map ks l).
Proof. by elim: l a => [|b l IH] a //=; rewrite ssubst_add IH. Qed.

Lemma ssubst_sum m (a : 'I_m -> kterm X) : ssubst (ssum a) = ssum (ks \o a).
Proof.
rewrite /ssum.
have -> : [seq (ks \o a) k | k <- enum 'I_m] = map ks [seq a k | k <- enum 'I_m].
  by elim: (enum _) => //= ? ? ->.
case: [seq a k | k <- enum 'I_m] => [|b l].
  by rewrite [ssum_seq _]/= ssubst_ket ksubst_zero.
exact: ssubst_big.
Qed.

Lemma ssubst_scale p s : ssubst (sscale p s) = sscale p (ssubst s).
Proof. by rewrite /ssubst /sscale !subst_term_comp. Qed.

Lemma ssubst_mix p s t : ssubst (smix p s t) = smix p (ssubst s) (ssubst t).
Proof. by rewrite /smix ssubst_add !ssubst_scale. Qed.

End Subst.

(** ** Judgments (Definition 13) *)

Inductive judg (X : Type) :=
| KEqJ of kterm X & kterm X             (** [a ≡ b] *)
| IpJ of kterm X & kterm X & C          (** [<a|b> = c] *)
| SEqJ of sterm X & sterm X             (** [s = t] *)
| SQEqJ of R & sterm X & sterm X.       (** [s =_ε t] *)

Definition jsubst (X Y : Type) (theta : X -> kterm Y) (phi : judg X) : judg Y :=
  match phi with
  | KEqJ a b => KEqJ (subst_term theta a) (subst_term theta b)
  | IpJ a b c => IpJ (subst_term theta a) (subst_term theta b) c
  | SEqJ s t => SEqJ (ssubst theta s) (ssubst theta t)
  | SQEqJ e s t => SQEqJ e (ssubst theta s) (ssubst theta t)
  end.

Lemma jsubst_keq X Y (theta : X -> kterm Y) a b :
  jsubst theta (KEqJ a b) = KEqJ (subst_term theta a) (subst_term theta b).
Proof. by []. Qed.

Lemma jsubst_ip X Y (theta : X -> kterm Y) a b c :
  jsubst theta (IpJ a b c) = IpJ (subst_term theta a) (subst_term theta b) c.
Proof. by []. Qed.

Lemma jsubst_eq X Y (theta : X -> kterm Y) s t :
  jsubst theta (SEqJ s t) = SEqJ (ssubst theta s) (ssubst theta t).
Proof. by []. Qed.

Lemma jsubst_qeq X Y (theta : X -> kterm Y) e s t :
  jsubst theta (SQEqJ e s t) = SQEqJ e (ssubst theta s) (ssubst theta t).
Proof. by []. Qed.

Lemma ssubst_var X (s : sterm X) : ssubst Var s = s.
Proof.
rewrite /ssubst (eq_subst_term (sigma' := Var)) ?subst_term_var // => a.
by rewrite subst_term_var.
Qed.

Lemma ssubst_comp X Y Z (theta : Y -> kterm Z) (sigma : X -> kterm Y)
    (s : sterm X) :
  ssubst theta (ssubst sigma s) =
  ssubst (fun x => subst_term theta (sigma x)) s.
Proof.
rewrite /ssubst subst_term_comp; apply: eq_subst_term => a /=.
by rewrite /subst_comp /= subst_term_comp.
Qed.

Lemma jsubst_var X (phi : judg X) : jsubst Var phi = phi.
Proof. by case: phi => * /=; rewrite ?subst_term_var ?ssubst_var. Qed.

Lemma jsubst_comp X Y Z (theta : Y -> kterm Z) (sigma : X -> kterm Y)
    (phi : judg X) :
  jsubst theta (jsubst sigma phi) =
  jsubst (fun x => subst_term theta (sigma x)) phi.
Proof. by case: phi => * /=; rewrite ?subst_term_comp ?ssubst_comp. Qed.

(** The language: hypotheses are inner products [<a|b> = c]. *)
Definition dlang : language :=
  @Language C kterm (fun X => @Var ket_sig X) (fun X Y => @subst_term ket_sig X Y)
    judg jsubst (fun X c a b => IpJ a b c)
    (fun X Y theta x => erefl) jsubst_var jsubst_comp
    (fun X Y theta c a b => erefl).

(** A context [Γ] over the variables [X]: the hypotheses [<x|y> = c]. *)
Notation ctx := (context dlang).

(** ** Models (Definition 14) *)

Section Semantics.

Variable n : nat.

Definition vec_ops : algebra_ops ket_sig 'cV[C]_n :=
  fun f => match f return ('I_(ket_arity f) -> 'cV[C]_n) -> 'cV[C]_n with
  | ks_zero => fun _ => 0
  | ks_scale c => fun v => c *: v ord0
  | ks_add => fun v => v ord0 + v ord_max
  end.

Definition mat_ops : algebra_ops state_sig 'M[C]_n :=
  fun _ v => v ord0 + v ord_max.

Variable X : Type.
Implicit Types (rho : X -> 'cV[C]_n) (a b : kterm X) (s t : sterm X).

(** [⟦a⟧_ι = V_ι a] and [⟦Σ_k [a_k]⟧_ι = Σ_k ⟦a_k⟧ ⟦a_k⟧^*]. *)
Definition kev rho a : 'cV[C]_n := eval_term vec_ops rho a.
Definition sev rho s : 'M[C]_n := eval_term mat_ops (fun a => proj (kev rho a)) s.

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

Lemma sev_ket rho a : sev rho (sket a) = proj (kev rho a). Proof. by []. Qed.
Lemma sev_add rho s t : sev rho (sadd s t) = sev rho s + sev rho t. Proof. by []. Qed.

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
  by rewrite big_nil [ssum_seq _]/= sev_ket kev_zero proj0.
exact: sev_big.
Qed.

Lemma sev_scale rho p s : 0 <= p -> sev rho (sscale p s) = p%:C *: sev rho s.
Proof.
move=> p_ge0; elim: s => [a | [] args IH].
  by rewrite /sev /= kev_scale projZ amp_conj amp_sq.
have IH0 := IH ord0; have IH1 := IH ord_max.
rewrite /sscale /sev /= in IH0 IH1 *.
by rewrite /mat_ops IH0 IH1 scalerDr.
Qed.

Lemma sev_mix rho p s t : 0 <= p <= 1 ->
  sev rho (smix p s t) = p%:C *: sev rho s + (1 - p%:C) *: sev rho t.
Proof.
case/andP=> p_ge0 p_le1.
by rewrite sev_add !sev_scale ?subr_ge0 // rmorphB rmorph1.
Qed.

(** The judgments under an assignment. A quantitative equation asks for
    [T(⟦s⟧, ⟦t⟧) <= ε], which fails when [⟦s⟧] or [⟦t⟧] is not a
    density matrix. *)
Definition dsat rho (phi : judg X) : Prop :=
  match phi with
  | KEqJ a b => kev rho a = kev rho b
  | IpJ a b c => cdot (kev rho a) (kev rho b) = c
  | SEqJ s t => sev rho s = sev rho t
  | SQEqJ e s t => (T (sev rho s) (sev rho t) <= e%:E)%E
  end.

End Semantics.

Lemma kev_subst n X Y (rho : Y -> 'cV[C]_n) (theta : X -> kterm Y)
    (a : kterm X) :
  kev rho (subst_term theta a) = kev (fun x => kev rho (theta x)) a.
Proof. exact: eval_term_subst. Qed.

Lemma sev_subst n X Y (rho : Y -> 'cV[C]_n) (theta : X -> kterm Y)
    (s : sterm X) :
  sev rho (ssubst theta s) = sev (fun x => kev rho (theta x)) s.
Proof.
rewrite /sev /ssubst eval_term_subst; apply: eq_eval_term => a /=.
by rewrite kev_subst.
Qed.

Lemma dsat_subst n X Y (rho : Y -> 'cV[C]_n) (theta : X -> kterm Y)
    (phi : judg X) :
  dsat rho (jsubst theta phi) <-> dsat (fun x => kev rho (theta x)) phi.
Proof. by case: phi => * /=; rewrite ?kev_subst ?sev_subst. Qed.

(** The model in dimension [n]: ket variables go to [ℂ^n], and a
    hypothesis [<u|v> = c] holds when the inner product of [u] and [v] is
    [c]. *)
Definition dmodel (n : nat) : model dlang :=
  @Model dlang 'cV[C]_n (fun u v c => cdot u v = c)
    (fun X => @kev n X) (fun X => @dsat n X)
    (fun X rho x => erefl) (@dsat_subst n)
    (fun X rho c a b => iff_refl _).

(** [Γ ⊨ φ]: every model of [Γ], in every dimension, satisfies [φ]. *)
Definition dconsequence (G : ctx) (phi : judg (cvar G)) : Prop :=
  consequence dmodel G phi.

Arguments dconsequence : clear implicits.

(** ** The rules in context *)

(** The index of DIRAC, [1/2 (1 - |c|^2)], and the index of COH, computed
    from the crossed overlaps [c_kl = <f_k|g_l>], [k != l], since the
    mirror overlap is [ω_kl = c_kl conj(c_lk)]. *)
Definition dirac_idx (c : C) : R := 2^-1 * (1 - nsq c).

Lemma dirac_idxE c : dirac_idx c = (2^-1 * (1 - nsq c))%R.
Proof. by []. Qed.

Definition coh_idx (m : nat) (w e : 'I_m -> R) (c : 'I_m -> 'I_m -> C) : R :=
  \sum_k w k * e k -
  2^-1 * \sum_k \sum_(l | l != k)
           Num.sqrt (w k * w l) * complex.Re (c k l * conjC (c l k)).

(** The premises of COH. *)
Definition coh_prem X (m : nat) (f g : 'I_m -> kterm X) (e : 'I_m -> R)
    (c : 'I_m -> 'I_m -> C) (psi : judg X) : Prop :=
  [\/ exists k, psi = SQEqJ (e k) (sket (f k)) (sket (g k)),
      exists k l, psi = IpJ (f k) (f l) (k == l)%:R,
      exists k l, psi = IpJ (g k) (g l) (k == l)%:R
    | exists k l, k != l /\ psi = IpJ (f k) (g l) (c k l)].

(** HYP is [D_Hyp]. The axioms (43) of a vector space and the rules of
    equational logic derive the ket equations [a ≡ b], and so does KNULL
    from a vanishing norm; CONJ, LIN and LIN_0
    compute inner products by sesquilinearity, and IP_KEQ and KET_KEQ let
    a ket equation replace a ket term inside an inner product or a
    bracket, so that ket terms are read modulo (43); ZERO, ENS and the
    closure conditions are the exact rules, and KET, from
    [<a - b|a - b> = 0] to [[a] = [b]], is KNULL followed by KET_KEQ
    ([cd_ket]); DIRAC, MIX, COH, LA and MAX are
    the quantitative rules of Figure 4. Every rule has the same context on
    every line. *)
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
(* ket equations: equational logic *)
| CR_KRefl a : crule (fun _ => False) (KEqJ a a)
| CR_KSym a b : crule (eq (KEqJ a b)) (KEqJ b a)
| CR_KTrans a b c :
    crule (fun psi => psi = KEqJ a b \/ psi = KEqJ b c) (KEqJ a c)
| CR_KCongD a a' b b' :
    crule (fun psi => psi = KEqJ a a' \/ psi = KEqJ b b')
      (KEqJ (kadd a b) (kadd a' b'))
| CR_KCongZ c a a' : crule (eq (KEqJ a a')) (KEqJ (kscale c a) (kscale c a'))
(* a ket of norm zero is zero, so the context can force a ket equation *)
| CR_KNull a b : crule (eq (IpJ (ksub a b) (ksub a b) 0)) (KEqJ a b)
(* inner products *)
| CR_Conj a b c : crule (eq (IpJ a b c)) (IpJ b a (conjC c))
| CR_Lin a b b' c c' (beta gamma : C) :
    crule (fun psi => psi = IpJ a b c \/ psi = IpJ a b' c')
      (IpJ a (kadd (kscale beta b) (kscale gamma b')) (beta * c + gamma * c'))
| CR_Lin0 a : crule (fun _ => False) (IpJ a kzero 0)
| CR_IpKeq a b b' c :
    crule (fun psi => psi = KEqJ b b' \/ psi = IpJ a b c) (IpJ a b' c)
(* exact rules *)
| CR_KetKeq a b : crule (eq (KEqJ a b)) (SEqJ (sket a) (sket b))
| CR_Zero s : crule (fun _ => False) (SEqJ (sadd s (sket kzero)) s)
| CR_Ens m (U : 'M[C]_m) (a : 'I_m -> kterm X) :
    U \is unitarymx ->
    crule (fun _ => False) (SEqJ (ssum a) (ssum (fun l => klin (U l) a)))
| CR_Assoc s t u :
    crule (fun _ => False) (SEqJ (sadd (sadd s t) u) (sadd s (sadd t u)))
| CR_Cong s s' t t' :
    crule (fun psi => psi = SEqJ s s' \/ psi = SEqJ t t')
      (SEqJ (sadd s t) (sadd s' t'))
| CR_Refl s : crule (fun _ => False) (SEqJ s s)
| CR_Sym s t : crule (eq (SEqJ s t)) (SEqJ t s)
| CR_Trans s t u :
    crule (fun psi => psi = SEqJ s t \/ psi = SEqJ t u) (SEqJ s u)
(* quantitative rules *)
| CR_Dirac a b c :
    crule (fun psi => [\/ psi = IpJ a a 1, psi = IpJ b b 1 | psi = IpJ a b c])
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
        (ssum (fun k => kscale (amp (w k)) (g k))))
| CR_LA e s s' t t' :
    crule (fun psi => [\/ psi = SEqJ s s', psi = SQEqJ e s' t' | psi = SEqJ t' t])
      (SQEqJ e s t)
| CR_Max e e' s t : e <= e' -> crule (eq (SQEqJ e s t)) (SQEqJ e' s t).

Definition crules : theory dlang := fun X => @crule X.

(** [Γ ⊢ φ]. *)
Notation cderives G phi := (derives crules G phi).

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
- move=> a; rewrite jsubst_keq ksubst_zero.
  by eexists; [exact: CR_KScale0 | exact: noprem].
- move=> c a b; rewrite jsubst_keq !ksubst_scale !ksubst_add.
  by eexists; [exact: CR_KScaleDr | exact: noprem].
- move=> c e a; rewrite jsubst_keq ksubst_add !ksubst_scale.
  by eexists; [exact: CR_KScaleDl | exact: noprem].
- by move=> c e a; eexists; [exact: CR_KScaleA | exact: noprem].
- by move=> a; eexists; [exact: CR_KScale1 | exact: noprem].
- by move=> a; eexists; [exact: CR_KRefl | exact: noprem].
- move=> a b; eexists; first exact: CR_KSym.
  by move=> _ <-; exists (KEqJ a b).
- move=> a b c.
  exists (fun psi => psi = KEqJ (subst_term theta a) (subst_term theta b) \/
                     psi = KEqJ (subst_term theta b) (subst_term theta c)).
    exact: CR_KTrans.
  by move=> _ [-> | ->]; [exists (KEqJ a b); first left | exists (KEqJ b c); first right].
- move=> a a' b b'.
  exists (fun psi => psi = KEqJ (subst_term theta a) (subst_term theta a') \/
                     psi = KEqJ (subst_term theta b) (subst_term theta b')).
    by rewrite jsubst_keq !ksubst_add; exact: CR_KCongD.
  by move=> _ [-> | ->]; [exists (KEqJ a a'); first left | exists (KEqJ b b'); first right].
- move=> c a a'; eexists; first exact: CR_KCongZ.
  by move=> _ <-; exists (KEqJ a a').
- move=> a b; eexists.
    by rewrite jsubst_keq; exact: (CR_KNull (subst_term theta a) (subst_term theta b)).
  by move=> _ <-; exists (IpJ (ksub a b) (ksub a b) 0) => //; rewrite jsubst_ip ksubst_sub.
- move=> a b c; eexists; first exact: CR_Conj.
  by move=> _ <-; exists (IpJ a b c).
- move=> a b b' c c' beta gamma.
  exists (fun psi => psi = IpJ (subst_term theta a) (subst_term theta b) c \/
                     psi = IpJ (subst_term theta a) (subst_term theta b') c').
    by rewrite jsubst_ip !ksubst_add !ksubst_scale; exact: CR_Lin.
  by move=> _ [-> | ->]; [exists (IpJ a b c); first left | exists (IpJ a b' c'); first right].
- move=> a; exists (fun _ => False) => //.
  by rewrite jsubst_ip ksubst_zero; exact: CR_Lin0.
- move=> a b b' c.
  exists (fun psi => psi = KEqJ (subst_term theta b) (subst_term theta b') \/
                     psi = IpJ (subst_term theta a) (subst_term theta b) c).
    by rewrite jsubst_ip; exact: CR_IpKeq.
  by move=> _ [-> | ->]; [exists (KEqJ b b'); first left | exists (IpJ a b c); first right].
- move=> a b; eexists; first by rewrite jsubst_eq !ssubst_ket; exact: CR_KetKeq.
  by move=> _ <-; exists (KEqJ a b).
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
- move=> s s' t t'.
  exists (fun psi => psi = SEqJ (ssubst theta s) (ssubst theta s') \/
                     psi = SEqJ (ssubst theta t) (ssubst theta t')).
    by rewrite jsubst_eq !ssubst_add; exact: CR_Cong.
  by move=> _ [-> | ->]; [exists (SEqJ s s'); first left | exists (SEqJ t t'); first right].
- by move=> s; exists (fun _ => False) => //; exact: CR_Refl.
- move=> s t; eexists; first exact: CR_Sym.
  by move=> _ <-; exists (SEqJ s t).
- move=> s t u.
  exists (fun psi => psi = SEqJ (ssubst theta s) (ssubst theta t) \/
                     psi = SEqJ (ssubst theta t) (ssubst theta u)).
    exact: CR_Trans.
  by move=> _ [-> | ->]; [exists (SEqJ s t); first left | exists (SEqJ t u); first right].
- move=> a b c.
  exists (fun psi =>
    [\/ psi = IpJ (subst_term theta a) (subst_term theta a) 1,
        psi = IpJ (subst_term theta b) (subst_term theta b) 1
      | psi = IpJ (subst_term theta a) (subst_term theta b) c]).
    by rewrite jsubst_qeq !ssubst_ket; exact: CR_Dirac.
  move=> _ [-> | -> | ->];
    [exists (IpJ a a 1) | exists (IpJ b b 1) | exists (IpJ a b c)] => //.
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
  + by exists (SQEqJ (e k) (sket (f k)) (sket (g k))) => //; apply: Or41; exists k.
  + by exists (IpJ (f k) (f l) (k == l)%:R) => //; apply: Or42; exists k, l.
  + by exists (IpJ (g k) (g l) (k == l)%:R) => //; apply: Or43; exists k, l.
  + by exists (IpJ (f k) (g l) (c k l)) => //; apply: Or44; exists k, l.
- move=> e s s' t t'.
  exists (fun psi =>
    [\/ psi = SEqJ (ssubst theta s) (ssubst theta s'),
        psi = SQEqJ e (ssubst theta s') (ssubst theta t')
      | psi = SEqJ (ssubst theta t') (ssubst theta t)]).
    exact: CR_LA.
  move=> _ [-> | -> | ->];
    [exists (SEqJ s s') | exists (SQEqJ e s' t') | exists (SEqJ t' t)] => //.
  + exact: Or31.
  + exact: Or32.
  + exact: Or33.
- move=> e e' s t le_e; eexists; first exact: CR_Max le_e.
  by move=> _ <-; exists (SQEqJ e s t).
Qed.

Lemma crules_closed : subst_closed crules.
Proof. exact: crule_subst. Qed.

(** ** Proposition 4 (Substitution)

    If [θ] maps the variables of [Γ] to ket terms with
    [Δ ⊢ <θx|θy> = c] for every hypothesis [<x|y> = c] of [Γ], then
    [Γ ⊢ J] gives [Δ ⊢ Jθ]. With [θ] the identity it is the cut rule. *)
Theorem ctx_subst (G D : ctx) (theta : cvar G -> kterm (cvar D))
    (phi : judg (cvar G)) :
  (forall x y c, chyp G x y c -> cderives D (IpJ (theta x) (theta y) c)) ->
  cderives G phi -> cderives D (jsubst theta phi).
Proof. by move=> Htheta; apply: derives_subst crules_closed Htheta. Qed.

(** ** The marginals of a coupling are density matrices *)

Lemma ge0_real (z : C) : 0 <= z -> z = (complex.Re z)%:C.
Proof. by case: z => x y; rewrite lecE /= => /andP[/eqP -> _]. Qed.

Definition unpair (m n : nat) (p : 'I_(m * n)) : 'I_m * 'I_n :=
  enum_val (cast_ord (esym (mxvec_cast m n)) p).

Lemma unpair_mxvec (m n : nat) (i : 'I_m) (j : 'I_n) :
  unpair (mxvec_index i j) = (i, j).
Proof. by rewrite /unpair /mxvec_index cast_ordK enum_rankK. Qed.

Lemma sum_pair (m n : nat) (F : 'I_(m * n) -> C) :
  \sum_p F p = \sum_i \sum_j F (mxvec_index i j).
Proof.
rewrite (reindex (uncurry (@mxvec_index m n)) (curry_mxvec_bij m n)) /=.
by rewrite pair_bigA /=; apply: eq_bigr => -[i j].
Qed.

Lemma sum_collapse (p : nat) (k : 'I_p) (F : 'I_p -> C) :
  (forall l, l != k -> F l = 0) -> \sum_l F l = F k.
Proof. by move=> F0; rewrite (bigD1 k) //= big1 ?addr0. Qed.

Lemma quadE (p : nat) (v : 'rV[C]_p) (M : 'M[C]_p) :
  (v *m M *m v^t*) ord0 ord0 =
  \sum_i \sum_j v ord0 i * M i j * conjC (v ord0 j).
Proof.
rewrite mxE; under eq_bigr => j _ do rewrite !mxE mulr_suml.
rewrite exchange_big /=; apply: eq_bigr => i _; apply: eq_bigr => j _.
by [].
Qed.

(** [ptr] traces out the second factor of [ℂ^m ⊗ ℂ^n]. At [m = n] it is
    [QOT]'s [ptraceR]. *)
Section PartialTrace.

Variables m n : nat.
Implicit Types (A B : 'M[C]_(m * n)).

Definition ptr A : 'M[C]_m :=
  \matrix_(i, j) \sum_(k : 'I_n) A (mxvec_index i k) (mxvec_index j k).

Lemma ptr_trace A : \tr (ptr A) = \tr A.
Proof.
rewrite /mxtrace sum_pair; apply: eq_bigr => i _; rewrite mxE.
by [].
Qed.

Lemma ptr_adj A : ptr (A^t*) = (ptr A)^t*.
Proof.
apply/matrixP => i j; rewrite !mxE rmorph_sum; apply: eq_bigr => k _.
by rewrite !mxE.
Qed.

(** The partial trace is a sum of congruences [(1 ⊗ <k|) A (1 ⊗ |k>)], so
    it preserves positivity. *)
Lemma ptr_psd A : psdmx A -> psdmx (ptr A).
Proof.
move=> A_psd v.
pose w (k : 'I_n) : 'rV[C]_(m * n) :=
  \row_p (v ord0 (unpair p).1 * ((unpair p).2 == k)%:R).
have wE k i l : w k ord0 (mxvec_index i l) = v ord0 i * (l == k)%:R.
  by rewrite mxE unpair_mxvec.
have -> : (v *m ptr A *m v^t*) ord0 ord0 =
          \sum_k (w k *m A *m (w k)^t*) ord0 ord0.
  rewrite quadE; under eq_bigr => i _ do under eq_bigr => j _ do
    rewrite mxE mulr_sumr mulr_suml.
  under eq_bigr => i _ do rewrite exchange_big /=.
  rewrite exchange_big /=; apply: eq_bigr => k _.
  rewrite quadE sum_pair; apply: eq_bigr => i _.
  rewrite (@sum_collapse _ k) => [|l lk]; last first.
    by rewrite big1 // => q _; rewrite wE (negbTE lk) mulr0 !mul0r.
  rewrite sum_pair; apply: eq_bigr => j _.
  rewrite (@sum_collapse _ k) => [|l lk]; last first.
    by rewrite (wE k j l) (negbTE lk) mulr0 conjC0 mulr0.
  by rewrite !wE eqxx !mulr1.
by apply: sumr_ge0 => k _; exact: A_psd.
Qed.

End PartialTrace.

Lemma ptraceR_ptr (d : nat) (A : 'M[C]_(d * d)) : ptraceR A = ptr A.
Proof. by []. Qed.

Lemma marg_density (n : nat) (tau : 'M[C]_(n * n)) :
  is_density tau -> is_density (ptraceR tau).
Proof.
case=> [th [tp ttr]]; rewrite ptraceR_ptr; split.
  by rewrite herm_eq -ptr_adj; move: th; rewrite herm_eq => /eqP <-.
by split; [exact: ptr_psd | rewrite ptr_trace].
Qed.

Lemma coupling_marg_density (n : nat) (rho sigma : 'M[C]_n) tau :
  QCouplings rho sigma tau -> is_density rho /\ is_density sigma.
Proof.
case=> [td [<- <-]]; split; first exact: marg_density.
by rewrite -ptraceR_flip; apply: marg_density; exact: flip_is_density.
Qed.

(** ** Soundness *)

Section RuleSoundness.

Variable n : nat.

Implicit Types (u v w : 'cV[C]_n).

Lemma cdotE u v : cdot u v = kdot (kvec u) (kvec v).
Proof. by rewrite -cdot_kden !kden_kvec. Qed.

Lemma cdot_conj u v : cdot v u = conjC (cdot u v).
Proof. by rewrite !cdotE kdot_conj. Qed.

Lemma cdot_lin u v w (beta gamma : C) :
  cdot u (beta *: v + gamma *: w) = beta * cdot u v + gamma * cdot u w.
Proof. by rewrite /cdot mulmxDr -!scalemxAr !mxE. Qed.

Lemma cdot0r u : cdot u 0 = 0.
Proof. by rewrite /cdot mulmx0 mxE. Qed.

Lemma cdot_eq0 v : cdot v v = 0 -> v = 0.
Proof.
rewrite cdotE kdotE kden_kvec => /eqP; rewrite psumr_eq0 => [/allP Hv|i _].
  apply/colP => i; rewrite mxE; have /implyP /(_ isT) := Hv i (mem_index_enum _).
  by rewrite mulrC -normCK expf_eq0 /= normr_eq0 => /eqP.
by rewrite mulrC -normCK exprn_ge0.
Qed.

(** A finite cost forces both sides to be density matrices. *)
Lemma T_fin_density (rho sigma : 'M[C]_n) (e : R) :
  (T rho sigma <= e%:E)%E -> is_density rho /\ is_density sigma.
Proof.
have [[tau Htau] _|Hnone] := pselect (exists tau, QCouplings rho sigma tau).
  exact: coupling_marg_density Htau.
rewrite /T /Tc.
have -> : QCouplings rho sigma = set0.
  by apply/seteqP; split=> tau // Htau; apply: Hnone; exists tau.
by rewrite image_set0 ereal_inf0.
Qed.

(** The old term of a term under an assignment: the ket term of the
    vector of each bracket. *)
Definition old_ops : algebra_ops state_sig (DensityTerms.term n) :=
  fun _ args => TAdd (args ord0) (args ord_max).

Definition oterm X (rho : X -> 'cV[C]_n) (s : sterm X) : DensityTerms.term n :=
  eval_term old_ops (fun a => TKet (kvec (kev rho a))) s.

Lemma tden_oterm X (rho : X -> 'cV[C]_n) (s : sterm X) :
  tden (oterm rho s) = sev rho s.
Proof.
elim: s => [a | [] args IH] /=; first by rewrite kden_kvec.
by rewrite IH IH.
Qed.

(** By the completeness of the rules over the basis of [ℂ^n] (Theorem
    5), a bound on [T] is a derivation over that basis. *)
Lemma qeq_of_T (s t : DensityTerms.term n) (e : R) :
  (T (tden s) (tden t) <= e%:E)%E -> qeq e s t.
Proof.
move=> HT; have [[_ [_ Hs]] [_ [_ Ht]]] := T_fin_density HT.
by apply: qeq_complete HT; rewrite /state_term tmass_tr.
Qed.

Lemma kunit_kvec v : cdot v v = 1 -> kunit (kvec v).
Proof. by rewrite /kunit -cdot_kden kden_kvec. Qed.

End RuleSoundness.

(** Each rule is sound under every assignment, in every dimension. The
    quantitative rules reduce to the rules over the basis of [ℂ^n]: the
    vectors of the ket terms are the ket terms of that basis, and a bound
    on [T] is a derivation there. *)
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
- by [].
- by move=> a b /(_ _ erefl) /= ->.
- move=> a b c H; have /= -> := H _ (or_introl erefl).
  by have /= -> := H _ (or_intror erefl).
- move=> a a' b b' H; rewrite !kev_add; have /= -> := H _ (or_introl erefl).
  by have /= -> := H _ (or_intror erefl).
- by move=> c a a' /(_ _ erefl) /=; rewrite !kev_scale => ->.
- move=> a b /(_ _ erefl) /=; rewrite kev_sub => /cdot_eq0 /eqP.
  by rewrite subr_eq0 => /eqP.
- by move=> a b c /(_ _ erefl) /= <-; exact: cdot_conj.
- move=> a b b' c c' beta gamma H.
  have /= <- := H _ (or_introl erefl); have /= <- := H _ (or_intror erefl).
  by rewrite kev_add !kev_scale cdot_lin.
- by move=> a _; rewrite kev_zero cdot0r.
- move=> a b b' c H; have /= <- := H _ (or_introl erefl).
  exact: H _ (or_intror erefl).
- by move=> a b /(_ _ erefl) /= Hab; rewrite !sev_ket Hab.
- by move=> s _; rewrite sev_add sev_ket kev_zero proj0 addr0.
- move=> m U a HU _.
  have := laeq_sound (la_ens (fun k => kvec (kev rho (a k))) HU).
  rewrite !tden_tsum !sev_sum => H.
  transitivity (\sum_k proj (kden (kvec (kev rho (a k))))).
    by apply: eq_bigr => k _; rewrite kden_kvec.
  rewrite H; apply: eq_bigr => l _; rewrite kden_klin kev_lin; congr proj.
  by apply: eq_bigr => k _; rewrite kden_kvec.
- by move=> s t u _; rewrite !sev_add addrA.
- move=> s s' t t' H; rewrite !sev_add; have /= -> := H _ (or_introl erefl).
  by have /= -> := H _ (or_intror erefl).
- by [].
- by move=> s t /(_ _ erefl) /= ->.
- move=> s t u H; have /= -> := H _ (or_introl erefl).
  by have /= -> := H _ (or_intror erefl).
- (* DIRAC: the atom of the edge from the vector of [a] to that of [b] *)
  move=> a b c H.
  have /= Ha := H _ (Or31 _ _ erefl); have /= Hb := H _ (Or32 _ _ erefl).
  have /= Hab := H _ (Or33 _ _ erefl).
  have := qeq_T (q_dirac (kunit_kvec Ha) (kunit_kvec Hb)).
  by rewrite /= !kden_kvec /dirac_index -cdot_kden !kden_kvec Hab.
- (* MIX: the layered graphs of the premises side by side *)
  move=> p e e' s t s' t' p01 H.
  have /= Hst := H _ (or_introl erefl).
  have /= Hst' := H _ (or_intror erefl).
  rewrite -!tden_oterm in Hst Hst'.
  have := qeq_T (q_mix p01 (qeq_of_T Hst) (qeq_of_T Hst')).
  by rewrite !tden_mix // !tden_oterm -!sev_mix.
- (* COH: the layer of Lemma 8 built from the vectors of [f] and [g], whose
     mirror overlaps are [ω_kl = c_kl conj(c_lk)] *)
  move=> m f g w e c w_ge0 w_sum H.
  pose F k := kvec (kev rho (f k)); pose G k := kvec (kev rho (g k)).
  have HF : orthonormal F.
    move=> k l; rewrite /F -cdot_kden !kden_kvec.
    by apply: (H (IpJ (f k) (f l) _)); apply: Or42; exists k, l.
  have HG : orthonormal G.
    move=> k l; rewrite /G -cdot_kden !kden_kvec.
    by apply: (H (IpJ (g k) (g l) _)); apply: Or43; exists k, l.
  have He k : qeq (e k) (TKet (F k)) (TKet (G k)).
    apply: qeq_of_T; rewrite /= /F /G !kden_kvec.
    by apply: (H (SQEqJ (e k) (sket (f k)) (sket (g k)))); apply: Or41; exists k.
  have := qeq_T (q_coh He HF HG w_ge0 w_sum).
  rewrite !tden_tsum !sev_sum /= /F /G => HT.
  have -> : \sum_k proj (kev rho (kscale (amp (w k)) (f k))) =
            \sum_k proj (amp (w k) *: kden (kvec (kev rho (f k)))).
    by apply: eq_bigr => k _; rewrite kden_kvec.
  have -> : \sum_k proj (kev rho (kscale (amp (w k)) (g k))) =
            \sum_k proj (amp (w k) *: kden (kvec (kev rho (g k)))).
    by apply: eq_bigr => k _; rewrite kden_kvec.
  suff -> : coh_idx w e c = coh_index w e F G by [].
  rewrite /coh_index /coh_idx; congr (_ - 2^-1 * _).
  apply: eq_bigr => k _; apply: eq_bigr => l lk; congr (_ * complex.Re _).
  rewrite /mirror /F /G -!cdot_kden !kden_kvec (cdot_conj (kev rho (f l))).
  have Hkl : cdot (kev rho (f k)) (kev rho (g l)) = c k l.
    by apply: (H (IpJ (f k) (g l) _)); apply: Or44; exists k, l; rewrite eq_sym.
  have Hlk : cdot (kev rho (f l)) (kev rho (g k)) = c l k.
    by apply: (H (IpJ (f l) (g k) _)); apply: Or44; exists l, k.
  by rewrite Hkl Hlk.
- move=> e s s' t t' H.
  have /= -> := H _ (Or31 _ _ erefl); have /= <- := H _ (Or33 _ _ erefl).
  exact: (H _ (Or32 _ _ erefl)).
- move=> e e' s t le_e /(_ _ erefl) /= HT.
  by apply: le_trans HT _; rewrite lee_fin.
Qed.

Lemma crules_sound n : models (dmodel n) crules.
Proof.
move=> G P phi HR Hprem rho.
by apply: crule_sound_at HR _ => psi /Hprem; apply.
Qed.

(** ** Theorem 7 (Soundness in context)

    Every model of [Γ], in every dimension, satisfies what is derivable
    from [Γ]: inner products, equations and quantitative equations. *)
Theorem ctx_sound (G : ctx) (phi : judg (cvar G)) :
  cderives G phi -> dconsequence G phi.
Proof. exact: derives_consequence crules_sound. Qed.

Corollary ctx_sound_ip (G : ctx) a b c :
  cderives G (IpJ a b c) ->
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
rewrite -!tden_oterm in HT *.
exact: qeq_sound (qeq_of_T HT).
Qed.
