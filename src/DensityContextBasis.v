(** * The basis is a context (Section 9.10)

    The context [Γ_d = {<e_i|e_j> = δ_ij}] over the variables ['I_d]. The
    rules of Figure 4 over the basis [e_1, ..., e_d] are the rules in
    context at [Γ_d] ([basis_qeq]), and for terms over the basis
    derivability by Figure 4, derivability from [Γ_d] and satisfaction of
    [Γ_d] in every model coincide (Corollary 5, [basis_context]). A
    derivation over the basis moves into any context with an orthonormal
    family ([basis_move]).

    The examples of the section close the file. *)

From QOT Require Import Prelude Tensor QuantumStates PSD SymAsym Cost.
From QOT Require Import QuantumOptimalTransport LayeredGraphs GraphOperations.
From QOT Require Import GraphCost GraphOptimality.
From mathcomp.algebra_tactics Require Import ring lra.
From Stdlib Require Import Logic.FunctionalExtensionality.
From Template Require Import Signature QuantitativeTheory.
From Template Require Import DensityTerms DensityLayers DensityEquality.
From Template Require Import DensityDeduction DensitySoundness DensityCompleteness.
From Template Require Import DensityContext.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Local Open Scope ring_scope.

(** ** Terms over the basis of [ℂ^n]

    Under an assignment [ι : X -> ℂ^n], a term over the variables has a
    term over the basis of [ℂ^n] with the same matrix: replace the ket in
    each bracket by the ket term of its vector. By Theorem 5, a bound on
    [T] is then a derivation over that basis. Corollary 5 and Theorem 7
    use this; soundness in context does not. *)
Section OverBasis.

Variable n : nat.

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

Lemma qeq_of_T (s t : DensityTerms.term n) (e : R) :
  (T (tden s) (tden t) <= e%:E)%E -> qeq e s t.
Proof.
move=> HT; have [[_ [_ Hs]] [_ [_ Ht]]] := T_fin_density HT.
by apply: qeq_complete HT; rewrite /state_term tmass_tr.
Qed.

End OverBasis.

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

(** ** The basis context *)

Section Basis.

Variable d : nat.

Definition basis_ctx : ctx :=
  @Context dlang 'I_d (fun i j c => c = (i == j)%:R).

(** The terms over the basis, as terms over the variables ['I_d]. *)
Fixpoint up_ket (a : ket d) : kterm 'I_d :=
  match a with
  | KBase i => kvar i
  | KZero => kzero
  | KScale c a => kscale c (up_ket a)
  | KAdd a b => kadd (up_ket a) (up_ket b)
  end.

Fixpoint up (s : DensityTerms.term d) : sterm 'I_d :=
  match s with
  | TKet a => sket (up_ket a)
  | TAdd s t => sadd (up s) (up t)
  end.

(** The standard model: the basis of [ℂ^d] itself. *)
Definition std_vec (i : 'I_d) : 'cV[C]_d := delta_mx i ord0.

Lemma std_preserves : preserves (G := basis_ctx) (M := dmodel d) std_vec.
Proof. by move=> i j _ /= ->; exact: kdot_base. Qed.

Definition std_interp : interpretation basis_ctx (dmodel d) :=
  Interpretation std_preserves.

Lemma kev_std (a : ket d) : kev std_vec (up_ket a) = kden a.
Proof. by elim: a => [i||c a IH|a IHa b IHb] //=; rewrite ?kev_scale ?kev_add ?IH ?IHa ?IHb. Qed.

Lemma sev_std (s : DensityTerms.term d) : sev std_vec (up s) = tden s.
Proof.
elim: s => [a|s IHs t IHt] /=; first by rewrite sev_ket kev_std.
by rewrite sev_add IHs IHt.
Qed.

(** *** Translating the old syntax *)

Lemma up_ksum (l : seq (ket d)) : up_ket (DensityTerms.ksum l) = ksum (map up_ket l).
Proof. by elim: l => [|a l IH] //=; rewrite IH. Qed.

Lemma up_klin m (c : 'I_m -> C) (a : 'I_m -> ket d) :
  up_ket (DensityEquality.klin c a) = klin c (up_ket \o a).
Proof.
rewrite /DensityEquality.klin /klin up_ksum; congr ksum.
by elim: (enum _) => //= ? ? ->.
Qed.

Lemma up_tbig (a : ket d) l : up (tbig a l) = sbig (up_ket a) (map up_ket l).
Proof. by elim: l a => [|b l IH] a //=; rewrite IH. Qed.

Lemma up_tsum m (a : 'I_m -> ket d) : up (tsum a) = ssum (up_ket \o a).
Proof.
rewrite /tsum /ssum.
have -> : [seq (up_ket \o a) k | k <- enum 'I_m] = map up_ket [seq a k | k <- enum 'I_m].
  by elim: (enum _) => //= ? ? ->.
by case: [seq a k | k <- enum 'I_m] => [|b l] //=; rewrite up_tbig.
Qed.

Lemma sscale_add X (p : R) (s t : sterm X) :
  sscale p (sadd s t) = sadd (sscale p s) (sscale p t).
Proof. by rewrite /sscale /sadd /= two_args_comp. Qed.

Lemma up_scale p (s : DensityTerms.term d) : up (tscale p s) = sscale p (up s).
Proof. by elim: s => [a|s IHs t IHt] //=; rewrite sscale_add IHs IHt. Qed.

Lemma up_mix p (s t : DensityTerms.term d) : up (tmix p s t) = smix p (up s) (up t).
Proof. by rewrite /tmix /smix /= !up_scale. Qed.

(** The ket equations (43) over the basis are derivable from [Γ_d]. *)
Lemma basis_keq (a b : ket d) :
  DensityTerms.keq a b -> cderives basis_ctx (KEqJ (up_ket a) (up_ket b)).
Proof.
elim=> {a b} [a b|a b c|a|a|c a b|c e a|c e a|a|a|a b _ H|a b c _ H1 _ H2
             |a a' b b' _ H1 _ H2|c a a' _ H].
- exact: cd_noprem (CR_KAddC _ _).
- exact: cd_noprem (CR_KAddA _ _ _).
- exact: cd_noprem (CR_KAdd0 _).
- exact: cd_noprem (CR_KScale0 _).
- exact: cd_noprem (CR_KScaleDr _ _ _).
- exact: cd_noprem (CR_KScaleDl _ _ _).
- exact: cd_noprem (CR_KScaleA _ _ _).
- exact: cd_noprem (CR_KScale1 _).
- exact: cd_krefl.
- exact: cd_ksym.
- exact: cd_ktrans H1 H2.
- exact: cd_kcongD.
- exact: cd_kcongZ.
Qed.

(** *** The rules of Figure 4 are the rules in context at [Γ_d] *)

(** HYP, CONJ and LIN compute the inner products (44). *)
Lemma basis_ip (a b : ket d) :
  cderives basis_ctx (IpJ (up_ket a) (up_ket b) (kdot a b)).
Proof.
have base j : forall a0,
    cderives basis_ctx (IpJ (kvar j) (up_ket a0) (kdot (KBase j) a0)).
  elim=> [i||c a0 IH|a0 IHa b0 IHb] /=.
  - by apply: cd_hyp; rewrite /= kdot_base.
  - by rewrite kdot0r; exact: cd_lin0.
  - by rewrite kdotZr; exact: cd_scale.
  - apply: cd_ip_eq (cd_add IHa IHb) _.
    by rewrite [RHS]/kdot [kden (KAdd _ _)]/= mulmxDr mxE.
elim: a b => [j||c a IH|a IHa b IHb] b'.
- exact: base.
- have := cd_conj (cd_lin0 (G := basis_ctx) (up_ket b')).
  by move/cd_ip_eq; apply; rewrite kdot0l conjC0.
- have := cd_conj (cd_scale c (cd_conj (IH b'))).
  by move/cd_ip_eq; apply; rewrite rmorphM /= conjCK kdotZl.
- have := cd_conj (cd_add (cd_conj (IHa b')) (cd_conj (IHb b'))).
  move/cd_ip_eq; apply; rewrite rmorphD /= !conjCK.
  rewrite [RHS]kdot_conj [kdot b' _]/kdot [kden (KAdd _ _)]/= mulmxDr mxE.
  by rewrite rmorphD /= -!kdot_conj.
Qed.

(** KET_KEQ, ZERO, ENS and the closure conditions give LA. *)
Lemma basis_la (s t : DensityTerms.term d) :
  laeq s t -> cderives basis_ctx (SEqJ (up s) (up t)).
Proof.
have F (psi : judg 'I_d) : False -> cderives basis_ctx psi by [].
elim=> {s t}.
- by move=> a b /basis_keq; exact: cd_ket_keq.
- by move=> s; exact: (cd_rule basis_ctx (CR_Zero (up s)) F).
- move=> m U a HU; rewrite !up_tsum.
  have -> : up_ket \o (fun l => DensityEquality.klin (U l) a) =
            fun l => klin (U l) (up_ket \o a).
    by apply: functional_extensionality => l /=; rewrite up_klin.
  exact: (cd_rule basis_ctx (CR_Ens (up_ket \o a) HU) F).
- by move=> s t u; exact: (cd_rule basis_ctx (CR_Assoc (up s) (up t) (up u)) F).
- move=> s s' t t' _ H1 _ H2.
  by apply: (cd_rule basis_ctx (CR_Cong (up s) (up s') (up t) (up t'))) => _ [-> | ->].
- by move=> s; exact: (cd_rule basis_ctx (CR_Refl (up s)) F).
- by move=> s t _ H; apply: (cd_rule basis_ctx (CR_Sym (up s) (up t))) => _ <-.
- move=> s t u _ H1 _ H2.
  by apply: (cd_rule basis_ctx (CR_Trans (up s) (up t) (up u))) => _ [-> | ->].
Qed.

Theorem basis_qeq e (s t : DensityTerms.term d) :
  qeq e s t -> cderives basis_ctx (SQEqJ e (up s) (up t)).
Proof.
elim=> {e s t}.
- move=> a b Ha Hb.
  have H psi : [\/ psi = IpJ (up_ket a) (up_ket a) 1,
                   psi = IpJ (up_ket b) (up_ket b) 1
                 | psi = IpJ (up_ket a) (up_ket b) (kdot a b)] ->
               cderives basis_ctx psi.
    move=> [-> | -> | ->].
    + by apply: cd_ip_eq (basis_ip a a) _.
    + by apply: cd_ip_eq (basis_ip b b) _.
    + exact: basis_ip.
  exact: (cd_rule basis_ctx (CR_Dirac (up_ket a) (up_ket b) (kdot a b)) H).
- move=> p e e' s t s' t' p01 _ H _ H'; rewrite !up_mix.
  apply: (cd_rule basis_ctx (CR_Mix e e' (up s) (up t) (up s') (up t') p01)).
  by move=> _ [-> | ->].
- move=> m f g w e _ IH Hf Hg w_gt0 w_sum; rewrite !up_tsum.
  have -> : coh_index w e f g = coh_idx w e (fun k l => kdot (f k) (g l)).
    rewrite /coh_index /coh_idx; congr (_ - 2^-1 * _).
    apply: eq_bigr => k _; apply: eq_bigr => l _; congr (_ * complex.Re _).
    by rewrite /mirror [kdot (g k) _]kdot_conj.
  apply: (cd_rule basis_ctx (CR_Coh (up_ket \o f) (up_ket \o g) e
            (fun k l => kdot (f k) (g l)) w_gt0 w_sum)).
  move=> _ [[k ->] | [k [l ->]] | [k [l ->]] | [k [l [_ ->]]]].
  + exact: IH.
  + by apply: cd_ip_eq (basis_ip (f k) (f l)) _; rewrite Hf.
  + by apply: cd_ip_eq (basis_ip (g k) (g l)) _; rewrite Hg.
  + exact: basis_ip.
- move=> e s s' t t' Hs _ H Ht.
  apply: (cd_rule basis_ctx (CR_LA e (up s) (up s') (up t) (up t'))).
  by move=> _ [-> | -> | ->] //; exact: basis_la.
- move=> e e' s t _ H le_e.
  by apply: (cd_rule basis_ctx (CR_Max (up s) (up t) le_e)) => _ <-.
Qed.

(** ** Corollary 5 (A basis is a context)

    For terms over [e_1, ..., e_d] the following are equivalent:
    [s =_ε t] is derivable by the rules of Figure 4; [Γ_d ⊢ s =_ε t];
    [Γ_d ⊨ s =_ε t], that is, [T(⟦s⟧_ι, ⟦t⟧_ι) <= ε] for every
    orthonormal family [ι e_1, ..., ι e_d] in every dimension. *)
Corollary basis_context e (s t : DensityTerms.term d) :
  (qeq e s t <-> cderives basis_ctx (SQEqJ e (up s) (up t))) /\
  (cderives basis_ctx (SQEqJ e (up s) (up t)) <->
   dconsequence basis_ctx (SQEqJ e (up s) (up t))).
Proof.
have H31 : dconsequence basis_ctx (SQEqJ e (up s) (up t)) -> qeq e s t.
  move=> /(_ d std_interp) /=; rewrite !sev_std; exact: qeq_of_T.
split; split; [exact: basis_qeq | | exact: ctx_sound | ].
- by move=> /ctx_sound; exact: H31.
- by move=> /H31; exact: basis_qeq.
Qed.

(** The same for equations, with LA (Lemma 7) in place of Figure 4. *)
Corollary basis_context_eq (s t : DensityTerms.term d) :
  (laeq s t <-> cderives basis_ctx (SEqJ (up s) (up t))) /\
  (cderives basis_ctx (SEqJ (up s) (up t)) <->
   dconsequence basis_ctx (SEqJ (up s) (up t))).
Proof.
have H31 : dconsequence basis_ctx (SEqJ (up s) (up t)) -> laeq s t.
  by move=> /(_ d std_interp) /=; rewrite !sev_std; exact: laeq_complete.
split; split; [exact: basis_la | | exact: ctx_sound | ].
- by move=> /ctx_sound; exact: H31.
- by move=> /H31; exact: basis_la.
Qed.

(** A derivation over a basis can be moved into any context that contains
    an orthonormal family: Proposition 4 along [e_i ↦ u_i]. *)
Corollary basis_move (D : ctx) (u : 'I_d -> kterm (cvar D)) e
    (s t : DensityTerms.term d) :
  (forall i j, cderives D (IpJ (u i) (u j) (i == j)%:R)) ->
  qeq e s t -> cderives D (SQEqJ e (ssubst u (up s)) (ssubst u (up t))).
Proof.
move=> Hu /basis_qeq H.
by apply: (ctx_subst (G := basis_ctx)) H => i j c /= ->.
Qed.

End Basis.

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
