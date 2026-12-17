(** * Completeness in context (Section 9.10, Theorem 8)

    A context that gives every inner product of its variables [x_1, ...,
    x_m] is a Gram matrix [Γ = (Γ_xy)] ([gram_ctx]); its models exist
    exactly when [Γ ⪰ 0]. For such a context every judgment that holds in
    every model is derivable ([gram_complete]): ket equations, inner
    products, equations and quantitative equations.

    The proof does not compare models with each other. It uses a single
    model, built from the spectral decomposition [Γ = P^* D P]:
    [ι x = (√d_k P_kx)_k], over the [r] indices with [d_k != 0]
    ([gvec]). Its vectors span [ℂ^r], and the unit vector [e_j] is the
    value of the ket term [u_j = Σ_x conj(P_jx) / √d_j x] ([gu],
    [gu_val]), so every vector [v] of [ℂ^r] is the value of the ket term
    [Σ_j v_j u_j] ([kof]). So

    - the inner products of ket terms are derivable from [Γ] with the
      values they take in any model ([gram_ip]), and LIFT and
      sesquilinearity give the Hilbert–Schmidt products of terms
      ([gram_hs]);
    - so ket equations and equations of terms that hold in a model are
      derivable by KNULL ([gram_keq], [gram_seq]);
    - a quantitative equation that holds in the spanning model is
      derivable ([gram_T_complete], by the argument of Theorem 5): an
      optimal coupling is a layered graph, every layer is a COH layer in
      the bases of its Schmidt decomposition, whose vectors are values of
      ket terms, with the premises of COH and of the DIRAC that closes
      every edge given by LIFT, and MIX puts the layers side by side.

    Only the model [ι] is used, so a judgment that holds in [ι] is
    derivable ([gram_complete_at]), and by soundness the cost in [ι]
    bounds the cost in every model ([gram_T_max]); [T(⟦s⟧_ι, ⟦t⟧_ι)] is
    the least index of a derivation ([gram_T_min]). Every other model is
    the spanning one followed by an isometry, and [T] is invariant under
    isometries, so every model gives the same cost ([gram_T_eq]) and the
    least index is the cost in any model ([gram_T_min_any]). *)

From QOT Require Import Prelude Tensor QuantumStates PSD SymAsym Cost.
From QOT Require Import QuantumOptimalTransport LayeredGraphs GraphOperations.
From QOT Require Import GraphCost GraphOptimality.
From mathcomp Require Import boolp classical_sets.
From mathcomp.algebra_tactics Require Import ring lra.
From Stdlib Require Import Logic.FunctionalExtensionality.
From Template Require Import Signature QuantitativeTheory.
From Template Require Import DensityVectors DensityGraphs.
From Template Require Import DensityContext DensityContextDerived.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Local Open Scope ring_scope.

(** ** Terms are built by the smart constructors *)

Lemma kapp_zero X (args : 'I_0 -> kterm X) :
  App (sig := ket_sig) ks_zero args = kzero.
Proof. by rewrite /kzero; congr App; apply: functional_extensionality; case. Qed.

Lemma kapp_scale X c (args : 'I_1 -> kterm X) :
  App (sig := ket_sig) (ks_scale c) args = kscale c (args ord0).
Proof.
rewrite /kscale; congr App; apply: functional_extensionality => i.
by rewrite (ord1 i).
Qed.

Lemma kapp_add X (args : 'I_2 -> kterm X) :
  App (sig := ket_sig) ks_add args = kadd (args ord0) (args ord_max).
Proof. by rewrite /kadd two_argsE. Qed.


(** ** Contexts that give every inner product *)

Section Gram.

Variables (m : nat) (Gm : 'M[C]_m).

(** The context [{<x|y> = Γ_xy : x, y}]. A context that gives each entry
    only once, as [<x|y> = c] or [<y|x> = conj c], derives the others by
    CONJ. *)
Definition gram_ctx : ctx := @Context dlang 'I_m (fun x y c => c = Gm x y).

Local Notation X := 'I_m.

Lemma gram_ip n (iota : interpretation gram_ctx (dmodel n)) (a b : kterm X) :
  cderives gram_ctx (KIpJ a b (cdot (kev iota a) (kev iota b))).
Proof.
have Hvar x : forall b,
    cderives gram_ctx (KIpJ (kvar x) b (cdot (iota x) (kev iota b))).
  elim=> [y | [|c|] args IH].
  - apply: cd_hyp => /=.
    exact: (@interp_preserves _ gram_ctx (dmodel n) iota x y (Gm x y) erefl).
  - rewrite kapp_zero kev_zero cdot0r; exact: cd_lin0.
  - by rewrite kapp_scale kev_scale cdotZr; exact: cd_scale.
  - by rewrite kapp_add kev_add cdotDr; exact: cd_add.
elim: a b => [x | [|c|] args IH] b.
- exact: Hvar.
- rewrite kapp_zero kev_zero cdot0l.
  by apply: cd_ip_eq (cd_conj (cd_lin0 (G := gram_ctx) b)) _; rewrite conjC0.
- rewrite kapp_scale kev_scale cdotZl.
  apply: cd_ip_eq (cd_conj (cd_scale c (cd_conj (IH ord0 b)))) _.
  by rewrite rmorphM /= conjCK.
- rewrite kapp_add kev_add cdotDl.
  apply: cd_ip_eq (cd_conj (cd_add (cd_conj (IH ord0 b)) (cd_conj (IH ord_max b)))) _.
  by rewrite rmorphD /= !conjCK.
Qed.

(** In particular a ket equation that holds in a model is derivable. *)
Lemma gram_keq n (iota : interpretation gram_ctx (dmodel n)) (a b : kterm X) :
  kev iota a = kev iota b -> cderives gram_ctx (KEqJ a b).
Proof.
move=> Hab; apply: (cd_rule gram_ctx (CR_KNull sKet a b)) => _ <-.
apply: cd_ip_eq (gram_ip iota _ _) _.
by rewrite kev_sub Hab subrr cdot0r.
Qed.

(** LA. *)
Lemma cd_la e (s s' t t' : sterm X) :
  cderives gram_ctx (SEqJ s s') -> cderives gram_ctx (SQEqJ e s' t') ->
  cderives gram_ctx (SEqJ t' t) -> cderives gram_ctx (SQEqJ e s t).
Proof.
by move=> H1 H2 H3; apply: (cd_rule gram_ctx (CR_LA e s s' t t')) => _ [-> | -> | ->].
Qed.

(** *** Hilbert–Schmidt products and equations

    LIFT and sesquilinearity compute the Hilbert–Schmidt products of
    terms, and so an equation of terms that holds in a model is
    derivable by KNULL. *)
Lemma gram_hs n (iota : interpretation gram_ctx (dmodel n)) (s t : sterm X) :
  cderives gram_ctx (HsJ s t (hsl (sev iota s) (sev iota t))).
Proof.
have Hout a a' : forall t,
    cderives gram_ctx (HsJ (sout a a') t (hsl (sev iota (sout a a')) (sev iota t))).
  elim=> [[b b'] | [] args IH].
    apply: cd_hs_eq (cd_lift (gram_ip iota a b) (gram_ip iota a' b')) _.
    by rewrite !sev_out hsl_outer.
  rewrite sapp_add sev_add hslDr.
  exact: cd_hadd (IH ord0) (IH ord_max).
elim: s t => [[a a'] | [] args IH] t; first exact: Hout.
rewrite sapp_add sev_add.
apply: cd_hs_eq (cd_hconj (cd_hadd (cd_hconj (IH ord0 t)) (cd_hconj (IH ord_max t)))) _.
by rewrite rmorphD /= !conjCK hslDl.
Qed.

Lemma gram_seq n (iota : interpretation gram_ctx (dmodel n)) (s t : sterm X) :
  sev iota s = sev iota t -> cderives gram_ctx (SEqJ s t).
Proof.
move=> Hst; apply: (cd_rule gram_ctx (CR_KNull sOp s t)) => _ <-.
apply: cd_hs_eq (gram_hs iota _ _) _.
by rewrite /= sev_sub Hst subrr hsl0r.
Qed.

(** *** The spanning model *)

Hypotheses (G_herm : Gm \is hermsymmx) (G_psd : psdmx Gm).

Local Notation P := (spectralmx Gm).
Local Notation sp k := (spectral_diag Gm ord0 k).

Definition gpos : pred 'I_m := fun k => sp k != 0.

Local Notation r := #|gpos|.

Definition gk (j : 'I_r) : 'I_m := enum_val j.

Definition gsq (k : 'I_m) : C := amp (complex.Re (sp k)).

Definition gvec (x : X) : 'cV[C]_r := \col_j (gsq (gk j) * P (gk j) x).

Lemma gsq_sq k : gsq k * gsq k = sp k.
Proof.
have sp_ge0 := spectral_diag_nonneg G_herm G_psd k.
rewrite /gsq amp_sq; first by rewrite -ge0_real.
by have := sp_ge0; rewrite {1}(ge0_real sp_ge0) ler0c.
Qed.

Lemma gsq_conj k : conjC (gsq k) = gsq k.
Proof. exact: amp_conj. Qed.

Lemma gsq_neq0 (j : 'I_r) : gsq (gk j) != 0.
Proof.
have : gk j \in gpos by exact: enum_valP.
rewrite unfold_in /gpos -gsq_sq.
by apply: contraNneq => ->; rewrite mul0r.
Qed.

Lemma P_unitary : P *m P^t* = 1%:M.
Proof. by apply/eqP; have := spectral_unitarymx Gm; rewrite qualifE. Qed.

Lemma gvec_gram x y : cdot (gvec x) (gvec y) = Gm x y.
Proof.
rewrite /cdot mxE.
transitivity (\sum_(k in gpos) conjC (P k x) * sp k * P k y).
  rewrite [RHS]big_enum_val /=; apply: eq_bigr => j _.
  by rewrite !mxE /gk rmorphM /= gsq_conj -gsq_sq; ring.
transitivity ((P^t* *m diag_mx (spectral_diag Gm) *m P) x y).
  have Hk k : (P^t* *m diag_mx (spectral_diag Gm)) x k = conjC (P k x) * sp k.
    rewrite mxE (bigD1 k) //= big1 ?addr0; first by rewrite !mxE eqxx mulr1n.
    by move=> l lk; rewrite !mxE (negbTE lk) mulr0n mulr0.
  rewrite big_mkcond [RHS]mxE; apply: eq_bigr => k _; rewrite Hk.
  case: ifP => // /negbT; rewrite unfold_in /gpos negbK => /eqP ->.
  by rewrite mulr0 mul0r.
by rewrite -spectral_decomp.
Qed.

Lemma gvec_preserves : preserves (G := gram_ctx) (M := dmodel r) gvec.
Proof. by move=> x y c /= ->; exact: gvec_gram. Qed.

Definition gmodel : interpretation gram_ctx (dmodel r) :=
  Interpretation gvec_preserves.

(** The ket terms [u_j] with value [e_j] in the spanning model. *)
Definition gu (j : 'I_r) : kterm X :=
  klin (fun x => conjC (P (gk j) x) / gsq (gk j)) (@kvar X).

Lemma gu_val j : kev gvec (gu j) = delta_mx j ord0.
Proof.
rewrite kev_lin; apply/colP => i; rewrite summxE !mxE.
transitivity (gsq (gk i) / gsq (gk j) * (P *m P^t*) (gk i) (gk j)).
  rewrite mxE mulr_sumr; apply: eq_bigr => x _; rewrite !mxE /=; ring.
rewrite P_unitary mxE (inj_eq enum_val_inj).
have [-> | ij] := eqVneq i j; last by rewrite mulr0n mulr0.
by rewrite mulr1n mulr1 divff // gsq_neq0.
Qed.

Lemma gu_orth i j : cderives gram_ctx (KIpJ (gu i) (gu j) (i == j)%:R).
Proof.
apply: cd_ip_eq (gram_ip gmodel (gu i) (gu j)) _.
by rewrite /= !gu_val cdot_delta.
Qed.

(** *** Quantitative equations, by the argument of Theorem 5 *)

(** Every vector of [ℂ^r] is the value of a ket term. *)
Definition kof (v : 'cV[C]_r) : kterm X := klin (fun j => v j ord0) gu.

Lemma kev_kof v : kev gvec (kof v) = v.
Proof.
rewrite kev_lin; apply/colP => i; rewrite summxE (bigD1 i) //= big1 ?addr0 => [|j ji].
  by rewrite gu_val !mxE !eqxx mulr1.
by rewrite gu_val !mxE (negbTE (_ : i != j)) ?mulr0 // eq_sym.
Qed.

Lemma kof_ip u v : cderives gram_ctx (KIpJ (kof u) (kof v) (cdot u v)).
Proof. by apply: cd_ip_eq (gram_ip gmodel _ _) _; rewrite /= !kev_kof. Qed.

(** One layer: in the bases of its Schmidt decomposition it is a COH
    layer whose edges are closed by DIRAC. Its marginals, rescaled by its
    mass [mu], are the values of terms [s] and [t]. *)
Lemma gram_layer (L : 'M[C]_r) :
  L != 0 ->
  exists (s t : sterm X) (e mu : R),
    [/\ 0 < mu, cderives gram_ctx (SQEqJ e s t),
        L *m L^t* = mu%:C *: sev gvec s, (L^t* *m L)^T = mu%:C *: sev gvec t
      & complex.Re (\tr (linterp L *m Pasym r)) = mu * e].
Proof.
move=> L_neq0.
have [n [F [G [sv [F_orth G_orth sv_gt0 LE]]]]] := schmidt_decomp L.
pose mu := \sum_k sv k.
have mu_gt0 : 0 < mu.
  have [n0|n_gt0] := posnP n.
    move: L_neq0; rewrite LE big1 ?eqxx // => k _.
    by have := ltn_ord k; rewrite [X in (_ < X)%N]n0.
  rewrite lt_neqAle eq_sym sumr_ge0 ?andbT => [|k _]; last exact: ltW.
  rewrite psumr_neq0 => [|k _]; last exact: ltW.
  by apply/hasP; exists (Ordinal n_gt0); rewrite ?mem_index_enum ?sv_gt0.
pose w k := sv k / mu.
have w_gt0 k : 0 < w k by rewrite divr_gt0.
have w_ge0 k : 0 <= w k by exact: ltW.
have w_sum : \sum_k w k = 1 by rewrite -mulr_suml divff // gt_eqF.
pose c : C := (Num.sqrt mu)%:C.
have LE' : L = c *: coh_layer F G w.
  rewrite LE /coh_layer scaler_sumr; apply: eq_bigr => k _.
  rewrite scalerA; congr (_ *: _).
  rewrite /c /amp -rmorphM /= -sqrtrM ?ltW // /w mulrCA divff ?mulr1 //.
  by rewrite gt_eqF.
have csq : c * conjC c = mu%:C.
  by rewrite /c conjC_real -rmorphM /= -expr2 sqr_sqrtr // ltW.
have csq' : conjC c * c = mu%:C by rewrite mulrC.
have Hsev (h : 'I_n -> 'cV[C]_r) :
    sev gvec (ssum (fun k => kscale (amp (w k)) (kof (h k)))) =
    \sum_k proj (amp (w k) *: h k).
  by rewrite sev_sum; apply: eq_bigr => k _; rewrite kev_scale kev_kof.
exists (ssum (fun k => kscale (amp (w k)) (kof (F k)))),
       (ssum (fun k => kscale (amp (w k)) (kof (G k)))),
       (coh_idx w (fun k => dirac_idx (nsq (cdot (F k) (G k))))
                (fun k l => cdot (F k) (G l) * conjC (cdot (F l) (G k)))), mu.
split=> //.
- have Hd (h : 'I_n -> 'cV[C]_r) (h_orth : forall k l, cdot (h k) (h l) = (k == l)%:R) k l :
      cderives gram_ctx (HsJ (sket (kof (h k))) (sket (kof (h l))) (k == l)%:R).
    apply: cd_hs_eq (cd_lift (kof_ip (h k) (h l)) (kof_ip (h k) (h l))) _.
    by rewrite h_orth conjC_nat; case: (k == l); rewrite ?mulr1 ?mulr0.
  apply: (cd_rule gram_ctx (CR_Coh (fun k => kof (F k)) (fun k => kof (G k))
            (fun k => dirac_idx (nsq (cdot (F k) (G k))))
            (fun k l => cdot (F k) (G l) * conjC (cdot (F l) (G k))) w_ge0 w_sum)).
  move=> _ [[k ->] | [k [l ->]] | [k [l ->]] | [k [l [_ ->]]]].
  + apply: (cd_rule gram_ctx
              (CR_Dirac (kof (F k)) (kof (G k)) (nsq (cdot (F k) (G k))))).
    move=> _ [-> | -> | ->].
    * by apply: cd_hs_eq (Hd F F_orth k k) _; rewrite eqxx.
    * by apply: cd_hs_eq (Hd G G_orth k k) _; rewrite eqxx.
    * apply: cd_hs_eq (cd_lift (kof_ip (F k) (G k)) (kof_ip (F k) (G k))) _.
      by rewrite nsqE.
  + exact: Hd.
  + exact: Hd.
  + exact: cd_lift (kof_ip (F k) (G l)) (kof_ip (F l) (G k)).
- rewrite LE' trmxC_scale -scalemxAl -scalemxAr scalerA csq.
  by rewrite Hsev coh_layer_margL.
- rewrite LE' trmxC_scale -scalemxAl -scalemxAr scalerA csq' linearZ /=.
  by rewrite Hsev coh_layer_margR.
- rewrite LE' linterpZ -scalemxAl mxtraceZ normCK csq Re_scale.
  by rewrite coh_layer_cost.
Qed.

(** All layers: MIX, once for each layer after the first, with the
    masses renormalised at each step as in Proposition 1. *)
Lemma gram_layers (Gr : lgraph r) :
  Gr != [::] -> all (fun L => L != 0) Gr ->
  exists (s t : sterm X) (e mu : R),
    [/\ 0 < mu, cderives gram_ctx (SQEqJ e s t),
        \sum_(L <- Gr) L *m L^t* = mu%:C *: sev gvec s,
        (\sum_(L <- Gr) L^t* *m L)^T = mu%:C *: sev gvec t
      & gcost Pasym Gr = mu * e].
Proof.
elim: Gr => // L Gr IH _ /= /andP[L_neq0 G_neq0].
have [s1 [t1 [e1 [mu1 [m1_gt0 H1 HL1 HR1 Hc1]]]]] := gram_layer L_neq0.
case: Gr IH G_neq0 => [_ _|L' Gr IH G_neq0].
  exists s1, t1, e1, mu1; rewrite !big_seq1; split=> //.
  by rewrite gcostRe (ginterp_atom L).
have [//|s2 [t2 [e2 [m2 [m2_gt0 H2 HL2 HR2 Hc2]]]]] := IH _ G_neq0.
pose mu := mu1 + m2; pose p := mu1 / mu.
have mu_gt0 : 0 < mu by rewrite addr_gt0.
have p01 : 0 <= p <= 1.
  by rewrite /p ler_pdivrMr // mul1r lerDl divr_ge0 ltW.
have mp : mu * p = mu1 by rewrite /p mulrCA divff ?mulr1 // gt_eqF.
have mq : mu * (1 - p) = m2 by rewrite mulrBr mulr1 mp /mu addrAC subrr add0r.
have mix_den (A1 A2 : 'M[C]_r) :
    mu1%:C *: A1 + m2%:C *: A2 = mu%:C *: (p%:C *: A1 + (1 - p%:C) *: A2).
  rewrite scalerDr !scalerA -(rmorph1 (real_complex R)) -rmorphB -!rmorphM /=.
  by rewrite mp mq.
exists (smix p s1 s2), (smix p t1 t2), (p * e1 + (1 - p) * e2), mu; split=> //.
- by apply: (cd_rule gram_ctx (CR_Mix e1 e2 s1 t1 s2 t2 p01)) => _ [-> | ->].
- by rewrite big_cons HL1 HL2 sev_mix // mix_den.
- by rewrite sev_mix // -mix_den big_cons linearD /= HR1 HR2.
- rewrite gcostRe ginterp_cons mulmxDl linearD /= Re_D Hc1.
  rewrite -gcostRe Hc2.
  by rewrite -[in LHS]mp -[in LHS]mq -2!mulrA -mulrDr.
Qed.

(** An optimal coupling is a layered graph, so a bound on [T] in the
    spanning model is the index of a derivation. *)
Theorem gram_T_complete (s t : sterm X) (e : R) :
  (T (sev gvec s) (sev gvec t) <= e%:E)%E -> cderives gram_ctx (SQEqJ e s t).
Proof.
move=> HTe; have [rho_dens sigma_dens] := T_fin_density HTe.
have [tau /set_mem Htau HT] :=
  Tc_attained Pasym (kron_mem_QCouplings rho_dens sigma_dens).
have [Gr [HG [G_lgraph HmL HmR] G_neq0 _]] := graph_completeness Htau.
have G_nonnil : Gr != [::].
  apply: contra_eq_neq G_lgraph => ->.
  by rewrite /gmass big_nil eq_sym oner_eq0.
have [s' [t' [e' [mu [mu_gt0 Hq HL HR Hc]]]]] := gram_layers G_nonnil G_neq0.
have [[_ [_ s'_tr]] _] := T_fin_density (ctx_sound Hq gmodel).
have mu1 : mu = 1.
  apply: complexI; rewrite rmorph1 -[LHS]mulr1 -[X in _ * X]s'_tr.
  rewrite -mxtraceZ -HL -margL_mx HmL.
  by case: rho_dens => _ [_ ->].
have le_e : e' <= e.
  rewrite -lee_fin; apply: le_trans HTe.
  by rewrite /T HT -HG -gcostRe Hc mu1 mul1r.
have Hs : cderives gram_ctx (SEqJ s s').
  apply: (gram_seq (iota := gmodel)) => /=.
  by rewrite -HmL margL_mx HL mu1 rmorph1 scale1r.
have Ht : cderives gram_ctx (SEqJ t' t).
  apply: (gram_seq (iota := gmodel)) => /=.
  by rewrite -HmR margR_mx HR mu1 rmorph1 scale1r.
apply: cd_la Hs _ Ht.
by apply: (cd_rule gram_ctx (CR_Max s' t' le_e)) => _ <-.
Qed.

(** A judgment that holds in the spanning model is derivable. *)
Theorem gram_complete_at (phi : judg X) :
  dsat gvec phi -> cderives gram_ctx phi.
Proof.
case: phi => [[] a b | [] a b c | e s t] /=.
- exact: (gram_keq (iota := gmodel)).
- exact: (gram_seq (iota := gmodel)).
- by move=> <-; exact: (gram_ip gmodel).
- by move=> <-; exact: (gram_hs gmodel).
- exact: gram_T_complete.
Qed.

Theorem gram_complete (phi : judg X) :
  dconsequence gram_ctx phi -> cderives gram_ctx phi.
Proof. by move=> H; apply: gram_complete_at; exact: (H r gmodel). Qed.

Corollary gram_completeP (phi : judg X) :
  cderives gram_ctx phi <-> dconsequence gram_ctx phi.
Proof. by split; [exact: ctx_sound | exact: gram_complete]. Qed.

(** *** The cost *)

(** The cost in the spanning model bounds the cost in every model. *)
Corollary gram_T_max (s t : sterm X) n (iota : interpretation gram_ctx (dmodel n)) :
  (T (sev iota s) (sev iota t) <= T (sev gvec s) (sev gvec t))%E.
Proof.
case E: (T (sev gvec s) (sev gvec t)) => [e | | ]; last 2 first.
- exact: leey.
- by have := T_ge0 (sev gvec s) (sev gvec t); rewrite E.
have /ctx_sound H : cderives gram_ctx (SQEqJ e s t).
  by apply: gram_complete_at; rewrite /= E.
exact: H n iota.
Qed.

(** [T(⟦s⟧_ι, ⟦t⟧_ι)] in the spanning model is the least index of a
    derivation of [Γ ⊢ s =_ε t]. *)
Corollary gram_T_min (s t : sterm X) (e : R) :
  cderives gram_ctx (SQEqJ e s t) <-> (T (sev gvec s) (sev gvec t) <= e%:E)%E.
Proof.
split; first by move=> /ctx_sound /(_ r gmodel).
by move=> H; apply: gram_complete_at.
Qed.

(** *** Every model gives the same cost

    A model [ι] in dimension [n] has the inner products of the spanning
    model, so [ι x = V (gvec x)] for the isometry [V : ℂ^r → ℂ^n] whose
    columns are the values [ι u_j] ([gV]), and [⟦s⟧_ι = V ⟦s⟧ V^†]
    ([sev_gV]). Since [T] is invariant under isometries ([T_isometry]),
    the cost is the same in every model ([gram_T_eq]). *)

Section AnyModel.

Variables (n : nat) (iota : interpretation gram_ctx (dmodel n)).

Definition gV : 'M[C]_(n, r) := \matrix_(i, j) kev iota (gu j) i ord0.

Lemma gV_kof v : gV *m v = kev iota (kof v).
Proof.
rewrite kev_lin; apply/colP => i; rewrite !mxE summxE.
by apply: eq_bigr => j _; rewrite !mxE mulrC.
Qed.

Lemma kev_gV a : kev iota a = gV *m kev gvec a.
Proof.
rewrite gV_kof.
have /ctx_sound /(_ n iota) /= -> // : cderives gram_ctx (KEqJ (kof (kev gvec a)) a).
by apply: (gram_keq (iota := gmodel)); rewrite /= kev_kof.
Qed.

Lemma gV_iso : gV^t* *m gV = 1%:M.
Proof.
apply/matrixP => i j.
have := ctx_sound (gu_orth i j) iota; rewrite /= => H.
by rewrite [RHS]mxE -H cdotE mxE; apply: eq_bigr => k _; rewrite !mxE.
Qed.

Lemma sev_gV s : sev iota s = gV *m sev gvec s *m gV^t*.
Proof.
elim: s => [[a b] | [] args IH].
  by rewrite !sev_out !kev_gV trmxC_mul !mulmxA.
by rewrite sapp_add !sev_add !IH mulmxDr mulmxDl.
Qed.

Theorem gram_T_eq s t : T (sev iota s) (sev iota t) = T (sev gvec s) (sev gvec t).
Proof. by rewrite !sev_gV T_isometry ?gV_iso. Qed.

(** The least index of a derivation of [Γ ⊢ s =_ε t] is the cost in any
    model. *)
Corollary gram_T_min_any (s t : sterm X) (e : R) :
  cderives gram_ctx (SQEqJ e s t) <-> (T (sev iota s) (sev iota t) <= e%:E)%E.
Proof. by rewrite gram_T_eq; exact: gram_T_min. Qed.

End AnyModel.

(** *** Every density matrix is the value of a term *)

(** The vectors of the spanning model span [ℂ^r], so every positive
    semidefinite matrix of [ℂ^r], [Σ_i p_i v_i v_i^*] by its spectral
    decomposition, is the value of [Σ_i [√p_i v_i]]. *)
Lemma gram_term_of_psd (rho : 'M[C]_r) :
  rho \is hermsymmx -> psdmx rho -> exists s : sterm X, sev gvec s = rho.
Proof.
move=> rho_herm rho_psd.
pose P := spectralmx rho; pose sp := spectral_diag rho.
exists (ssum (fun i => kof (amp (complex.Re (sp ord0 i)) *: (row i P)^t*))).
rewrite sev_sum [RHS](spectral_decomp rho_herm) spectral_sum_eq.
apply: eq_bigr => i _; rewrite kev_kof projZ amp_conj.
have := spectral_diag_nonneg rho_herm rho_psd i; rewrite -/sp.
case: (sp ord0 i) => x y; rewrite lecE /= => /andP[/eqP -> x_ge0].
by rewrite amp_sq // /proj trmxCK.
Qed.

(** [T(ρ, σ) <= ε] for density matrices of [ℂ^r] is the index of a
    derivation from [Γ] between terms with values [ρ] and [σ] in the
    spanning model. *)
Corollary gram_qeq_of_density (rho sigma : 'M[C]_r) (e : R) :
  is_density rho -> is_density sigma -> (T rho sigma <= e%:E)%E ->
  exists s t : sterm X,
    [/\ sev gvec s = rho, sev gvec t = sigma & cderives gram_ctx (SQEqJ e s t)].
Proof.
case=> rho_herm [rho_psd _] [sigma_herm [sigma_psd _]].
have [s <-] := gram_term_of_psd rho_herm rho_psd.
have [t <-] := gram_term_of_psd sigma_herm sigma_psd.
by move=> HT; exists s, t; split=> //; apply/gram_T_min.
Qed.

End Gram.
