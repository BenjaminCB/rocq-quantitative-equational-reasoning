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
    [gu_val]). So

    - the inner products of ket terms are derivable from [Γ] with the
      values they take in any model ([gram_ip]), in particular
      [Γ ⊢ <u_i|u_j> = δ_ij];
    - every ket term [a] is derivably equal to the image, under
      [e_j ↦ u_j], of the expansion of [ι a] in the basis of [ℂ^r], by
      KNULL ([gram_keq]), and so every term [s] is derivably equal to the
      image of a term [s'] over the basis with [⟦s'⟧ = ⟦s⟧_ι]
      ([gram_term]);
    - a judgment that holds in the model [ι] holds for [s'] and [t'] over
      the basis of [ℂ^r], is derivable there by Theorem 5 or Lemma 7, and
      moves into [Γ] along [e_j ↦ u_j] (Proposition 4).

    Only the model [ι] is used, so a judgment that holds in [ι] is
    derivable ([gram_complete_at]), and by soundness the cost in [ι]
    bounds the cost in every model ([gram_T_max]); [T(⟦s⟧_ι, ⟦t⟧_ι)] is
    the least index of a derivation ([gram_T_min]). That every model gives
    the same cost would need the invariance of [T] under isometries
    between spaces of different dimensions, which is not used here. *)

From QOT Require Import Prelude Tensor QuantumStates PSD SymAsym Cost.
From QOT Require Import QuantumOptimalTransport LayeredGraphs GraphOperations.
From QOT Require Import GraphCost GraphOptimality.
From mathcomp Require Import boolp classical_sets.
From mathcomp.algebra_tactics Require Import ring lra.
From Stdlib Require Import Logic.FunctionalExtensionality.
From Template Require Import Signature QuantitativeTheory.
From Template Require Import DensityTerms DensityEquality DensityDeduction.
From Template Require Import DensitySoundness DensityCompleteness.
From Template Require Import DensityContext DensityContextBasis.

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

Lemma two_argsE (T : Type) (args : 'I_2 -> T) :
  two_args (args ord0) (args ord_max) = args.
Proof.
apply: functional_extensionality => -[[|[|k]] Hi] //=; rewrite /two_args /=.
- by congr args; apply: val_inj.
- by congr args; apply: val_inj.
Qed.

Lemma kapp_add X (args : 'I_2 -> kterm X) :
  App (sig := ket_sig) ks_add args = kadd (args ord0) (args ord_max).
Proof. by rewrite /kadd two_argsE. Qed.

Lemma sapp_add X (args : 'I_2 -> sterm X) :
  App (sig := state_sig) ss_add args = sadd (args ord0) (args ord_max).
Proof. by rewrite /sadd two_argsE. Qed.

(** ** Inner products in dimension [n] *)

Section Cdot.

Variable n : nat.
Implicit Types (u v w : 'cV[C]_n).

Lemma cdotZr u v c : cdot u (c *: v) = c * cdot u v.
Proof. by rewrite /cdot -scalemxAr mxE. Qed.

Lemma cdotDr u v w : cdot u (v + w) = cdot u v + cdot u w.
Proof. by rewrite /cdot mulmxDr mxE. Qed.

Lemma cdotZl u v c : cdot (c *: u) v = conjC c * cdot u v.
Proof. by rewrite cdot_conj cdotZr rmorphM /= -cdot_conj. Qed.

Lemma cdotDl u v w : cdot (u + v) w = cdot u w + cdot v w.
Proof. by rewrite cdot_conj cdotDr rmorphD /= -!cdot_conj. Qed.

Lemma cdot0l v : cdot 0 v = 0.
Proof. by rewrite cdot_conj cdot0r conjC0. Qed.

End Cdot.

(** ** Contexts that give every inner product *)

Section Gram.

Variables (m : nat) (Gm : 'M[C]_m).

(** The context [{<x|y> = Γ_xy : x, y}]. A context that gives each entry
    only once, as [<x|y> = c] or [<y|x> = conj c], derives the others by
    CONJ. *)
Definition gram_ctx : ctx := @Context dlang 'I_m (fun x y c => c = Gm x y).

Local Notation X := 'I_m.

Lemma gram_ip n (iota : interpretation gram_ctx (dmodel n)) (a b : kterm X) :
  cderives gram_ctx (IpJ a b (cdot (kev iota a) (kev iota b))).
Proof.
have Hvar x : forall b,
    cderives gram_ctx (IpJ (kvar x) b (cdot (iota x) (kev iota b))).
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
move=> Hab; apply: (cd_rule gram_ctx (CR_KNull a b)) => _ <-.
apply: cd_ip_eq (gram_ip iota _ _) _.
by rewrite kev_sub Hab subrr cdot0r.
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

Lemma gu_orth i j : cderives gram_ctx (IpJ (gu i) (gu j) (i == j)%:R).
Proof.
apply: cd_ip_eq (gram_ip gmodel (gu i) (gu j)) _.
by rewrite /= !gu_val -[delta_mx i _]/(kden (KBase i)) -[delta_mx j _]/(kden (KBase j)) cdot_kden kdot_base.
Qed.

(** *** Every term is the image of a term over the basis *)

(** The term over the basis of [ℂ^r] of a term under the spanning model,
    moved into [Γ] along [e_j ↦ u_j]. *)
Definition gimage (s : sterm X) : sterm X := ssubst gu (up (oterm gvec s)).

Lemma kev_gimage (v : 'cV[C]_r) :
  kev gvec (subst_term gu (up_ket (kvec v))) = v.
Proof.
rewrite kev_subst.
have -> : (fun j => kev gvec (gu j)) = @std_vec r.
  by apply: functional_extensionality => j; rewrite gu_val.
by rewrite kev_std kden_kvec.
Qed.

Lemma gram_term (s : sterm X) : cderives gram_ctx (SEqJ s (gimage s)).
Proof.
elim: s => [a | [] args IH].
- apply: cd_ket_keq; apply: (gram_keq (iota := gmodel)).
  by rewrite /= kev_gimage.
- rewrite /gimage sapp_add [oterm _ _]/= [up _]/= ssubst_add.
  apply: (cd_rule gram_ctx (CR_Cong _ _ _ _)) => _ [-> | ->].
  + exact: IH.
  + exact: IH.
Qed.

Lemma sev_gimage (s : sterm X) : sev gvec (gimage s) = sev gvec s.
Proof. by have /ctx_sound_eq /(_ r gmodel) <- := gram_term s. Qed.

(** *** Theorem 8 (Completeness in context) *)

Lemma cd_seq_sym (s t : sterm X) :
  cderives gram_ctx (SEqJ s t) -> cderives gram_ctx (SEqJ t s).
Proof. by move=> H; apply: (cd_rule gram_ctx (CR_Sym s t)) => _ <-. Qed.

Lemma cd_seq_trans (s t u : sterm X) :
  cderives gram_ctx (SEqJ s t) -> cderives gram_ctx (SEqJ t u) ->
  cderives gram_ctx (SEqJ s u).
Proof. by move=> H H'; apply: (cd_rule gram_ctx (CR_Trans s t u)) => _ [-> | ->]. Qed.

Lemma cd_la e (s s' t t' : sterm X) :
  cderives gram_ctx (SEqJ s s') -> cderives gram_ctx (SQEqJ e s' t') ->
  cderives gram_ctx (SEqJ t' t) -> cderives gram_ctx (SQEqJ e s t).
Proof.
by move=> H1 H2 H3; apply: (cd_rule gram_ctx (CR_LA e s s' t t')) => _ [-> | -> | ->].
Qed.

(** A judgment that holds in the spanning model is derivable. *)
Theorem gram_complete_at (phi : judg X) :
  dsat gvec phi -> cderives gram_ctx phi.
Proof.
have Hu i j c : chyp (basis_ctx r) i j c -> cderives gram_ctx (IpJ (gu i) (gu j) c).
  by move=> /= ->; exact: gu_orth.
case: phi => [a b | a b c | s t | e s t] /=.
- exact: (gram_keq (iota := gmodel)).
- by move=> <-; exact: (gram_ip gmodel).
- move=> Hst; apply: cd_seq_trans (gram_term s) _.
  apply: cd_seq_trans _ (cd_seq_sym (gram_term t)).
  have Hla : laeq (oterm gvec s) (oterm gvec t) by apply: laeq_complete; rewrite !tden_oterm.
  exact: (ctx_subst (G := basis_ctx r) Hu (basis_la Hla)).
- rewrite -!tden_oterm => /qeq_of_T Hq.
  apply: cd_la (gram_term s) _ (cd_seq_sym (gram_term t)).
  exact: (basis_move gu_orth Hq).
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

(** *** Every density matrix is the value of a term *)

(** The vectors of the spanning model span [ℂ^r], so every matrix of
    [ℂ^r] that is a term over the basis is a term over [X]: move it along
    [e_j ↦ u_j]. *)
Lemma gram_term_of_psd (rho : 'M[C]_r) :
  rho \is hermsymmx -> psdmx rho -> exists s : sterm X, sev gvec s = rho.
Proof.
move=> rho_herm rho_psd; have [s0 <-] := term_of_psd rho_herm rho_psd.
exists (ssubst gu (up s0)); rewrite sev_subst.
have -> : (fun j => kev gvec (gu j)) = @std_vec r.
  by apply: functional_extensionality => j; rewrite gu_val.
exact: sev_std.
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
