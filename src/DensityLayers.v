(** * Layers over vectors

    The facts about couplings and single layers that both soundness
    theorems use, stated for vectors of [ℂ^d] rather than for ket terms:
    nothing here mentions a derivation.

    - The atom of one edge [|u> ⊗ |v>] transports [|u><u|] to [|v><v|],
      and every coupling of two pure states costs [1/2 (1 - |<u|v>|^2)],
      so this is [T(|u><u|, |v><v|)] ([T_pure]). This is DIRAC.
    - [T] is jointly convex for finite costs ([T_mix]). This is MIX.
    - Lemma 8: the layer [|φ> = Σ_k √w_k |f_k> ⊗ |g_k>] of two
      orthonormal families has the mixtures [Σ_k w_k |f_k><f_k|] and
      [Σ_k w_k |g_k><g_k|] as marginals, and the cost of COH
      ([vlayer_margL], [vlayer_margR], [vlayer_cost]).
    - Two ensembles related by a unitary mix to the same matrix
      ([proj_ens]). This is ENS.

    [DensitySoundness.v] reads these facts on the vectors of ket terms
    over a basis (Theorem 4), and [DensityContext.v] reads them on the
    values of ket terms in a model (Theorem 6). *)

From QOT Require Import Prelude Tensor QuantumStates PSD SymAsym Cost.
From QOT Require Import QuantumOptimalTransport LayeredGraphs GraphOperations.
From QOT Require Import GraphCost GraphOptimality.
From mathcomp Require Import boolp classical_sets.
From mathcomp.algebra_tactics Require Import ring lra.
From Template Require Import DensityTerms.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Local Open Scope ring_scope.

(** ** Real and complex scalars *)

Lemma half_real : (2^-1 : C) = (2^-1 : R)%:C.
Proof. by rewrite fmorphV /= rmorph_nat. Qed.

Lemma Re_scale (x : R) (z : C) : complex.Re (x%:C * z) = x * complex.Re z.
Proof. by case: z => u v /=; rewrite mul0r subr0. Qed.

Lemma Re_B (x y : C) : complex.Re (x - y) = complex.Re x - complex.Re y.
Proof. by case: x => ? ?; case: y. Qed.

(** ** A coupling with a pure marginal

    A coupling of [|a><a|] and [σ] is supported on [|a> ⊗ H], and its
    cost is [1/2 (1 - <a|σ|a>)] ([4], Corollary 2.7). *)
Section PureCoupling.

Variable d : nat.

Lemma kronBl (A B D : 'M[C]_d) : (A - B) *t* D = A *t* D - B *t* D.
Proof.
apply/matrixP => p q.
case/mxvec_indexP: p => i1 i2; case/mxvec_indexP: q => j1 j2.
by rewrite !(kronmxE, mxE) mulrBl.
Qed.

Lemma coupling_pure_cost (a : 'cV[C]_d) (sigma : 'M[C]_d) tau :
  (a^t* *m a) ord0 ord0 = 1 -> QCouplings (a *m a^t*) sigma tau ->
  \tr (tau *m Pasym d) = 2^-1 * (1 - (a^t* *m sigma *m a) ord0 ord0).
Proof.
move=> a_unit [[tau_herm [tau_psd tau_tr]] [HR HL]].
pose Pi : 'M[C]_d := a *m a^t*.
have aa : a^t* *m a = 1%:M by rewrite [LHS]mx11_scalar a_unit.
have PiPi : Pi *m Pi = Pi.
  by rewrite /Pi mulmxA -[a *m _ *m a]mulmxA aa mulmx1.
have Pi_herm : Pi^t* = Pi by rewrite /Pi trmxC_mul trmxCK.
have Htau : tau^t* = tau by move: tau_herm; rewrite herm_eq => /eqP <-.
pose Pl := Pi *t* (1%:M : 'M[C]_d).
pose Pr := (1%:M : 'M[C]_d) *t* Pi.
have Pl_herm : Pl^t* = Pl by rewrite /Pl kron_trmxC Pi_herm trmxC1.
have Pl_tau : Pl *m tau = tau.
  have: ((1%:M - Pi) *t* 1%:M) *m tau = 0.
    apply: psd_quad_zero_mx => //.
    rewrite -ptraceR_trace ptraceR_kron1_conj HR -/Pi.
    by rewrite mulmxBl mul1mx PiPi subrr mul0mx mxtrace0.
  rewrite kronBl kron1mx mulmxBl mul1mx => /eqP.
  by rewrite subr_eq0 => /eqP <-.
have tau_Pl : tau *m Pl = tau.
  by have := congr1 (fun Z => Z^t*) Pl_tau; rewrite trmxC_mul Htau Pl_herm.
have PP_F : Pl *m (Pr *m flipmx d) = Pl *m Pr.
  rewrite mulmxA /Pl /Pr kron_mulmx mulmx1 mul1mx /Pi -kron_mulmx -mulmxA.
  by rewrite (diag_kron_flip_fix (a^t*)).
have trF : \tr (tau *m flipmx d) = (a^t* *m sigma *m a) ord0 ord0.
  rewrite -{1}Pl_tau -[Pl *m tau *m _]mulmxA mxtrace_mulC.
  rewrite -[tau *m _ *m Pl]mulmxA flip_kron_swap -/Pr.
  rewrite -{1}tau_Pl -[tau *m Pl *m _]mulmxA PP_F mulmxA tau_Pl.
  rewrite -ptraceL_trace ptraceL_kron1R_mulR HL /Pi mulmxA mxtrace_mulC.
  by rewrite mulmxA trace_mx11.
rewrite /Pasym -scalemxAr mxtraceZ mulmxBr mulmx1 linearB /= tau_tr trF.
by [].
Qed.

End PureCoupling.

Section Layers.

Variable d : nat.

Implicit Types (u v : 'cV[C]_d).

(** ** Inner products and edges

    The layer of a single edge from the vertex labelled [u] to the vertex
    labelled [v]: its vectorisation is [|u> ⊗ |v>]. *)
Definition edge u v : 'M[C]_d := u *m v^T.

Definition cdot u v : C := (u^t* *m v) ord0 ord0.

Lemma cdot_mx u v : u^t* *m v = (cdot u v)%:M.
Proof. by rewrite [LHS]mx11_scalar. Qed.

Lemma cdot_tr u v : v^T *m (u^T)^t* = (cdot u v)%:M.
Proof.
rewrite [LHS]mx11_scalar; congr (_%:M); rewrite /cdot !mxE.
by apply: eq_bigr => i _; rewrite !mxE mulrC.
Qed.

Lemma cdot_conj u v : cdot v u = conjC (cdot u v).
Proof.
rewrite /cdot !mxE rmorph_sum; apply: eq_bigr => i _.
by rewrite !mxE rmorphM /= conjCK mulrC.
Qed.

Lemma edge_mul_adj u v u' v' :
  edge u v *m (edge u' v')^t* = cdot v' v *: (u *m u'^t*).
Proof.
rewrite /edge trmxC_mul mulmxA -[u *m _ *m _]mulmxA cdot_tr.
by rewrite mul_mx_scalar -scalemxAl.
Qed.

Lemma edge_adj_mul u v u' v' :
  ((edge u v)^t* *m edge u' v')^T = cdot u u' *: (v' *m v^t*).
Proof.
rewrite /edge trmxC_mul mulmxA -[_ *m u^t* *m u']mulmxA cdot_mx.
rewrite mul_mx_scalar -scalemxAl linearZ /= trmx_mul trmxK.
by rewrite -map_trmx trmxK.
Qed.

Lemma tr_conj_edge u v u' v' :
  \tr (conjmx (edge u v) *m edge u' v') = cdot v u' * cdot u v'.
Proof.
have -> : conjmx (edge u v) = (u^t*)^T *m v^t*.
  by rewrite /conjmx /edge map_mxM map_trmx trmxK.
rewrite mulmxA -[_ *m v^t* *m u']mulmxA cdot_mx mul_mx_scalar -scalemxAl.
rewrite mxtraceZ mxtrace_mulC; congr (_ * _).
rewrite trace_mx11 /cdot !mxE.
by apply: eq_bigr => i _; rewrite !mxE mulrC.
Qed.

Lemma trmxC_sum (I : Type) (r : seq I) (m n : nat) (F : I -> 'M[C]_(m, n)) :
  (\sum_(i <- r) F i)^t* = \sum_(i <- r) (F i)^t*.
Proof.
by apply: (big_morph _ (@trmxC_add m n)); rewrite trmx0 map_mx0.
Qed.

Lemma conjmx_sum (I : Type) (r : seq I) (F : I -> 'M[C]_d) :
  conjmx (\sum_(i <- r) F i) = \sum_(i <- r) conjmx (F i).
Proof.
by apply: (big_morph _ _ (map_mx0 _ _ _)) => A B; exact: map_mxD.
Qed.

(** ** One edge: the cost of two pure states (DIRAC)

    The probability [1/2 (1 - |<u|v>|^2)] that the SWAP test reports
    "different" on [|u> ⊗ |v>]. *)
Definition vdirac u v : R := 2^-1 * (1 - nsq (cdot u v)).

Lemma edge_transports_vec u v :
  cdot u u = 1 -> cdot v v = 1 ->
  transports (atom (edge u v)) (proj u) (proj v).
Proof.
move=> u_unit v_unit; split.
- rewrite /is_lgraph gmass_atom lmass_trmx edge_mul_adj v_unit scale1r.
  by rewrite mxtrace_mulC trace_mx11.
- by rewrite margL_mx big_seq1 edge_mul_adj v_unit scale1r.
- by rewrite margR_mx big_seq1 edge_adj_mul u_unit scale1r.
Qed.

(** Every coupling of two pure states has the same cost. *)
Lemma pure_cost u v tau :
  cdot u u = 1 -> QCouplings (proj u) (proj v) tau ->
  \tr (tau *m Pasym d) = (vdirac u v)%:C.
Proof.
move=> u_unit /(coupling_pure_cost u_unit) ->.
rewrite /vdirac /proj mulmxA -mulmxA !cdot_mx -scalar_mxM mxE eqxx.
rewrite mulr1n [cdot v u]cdot_conj -nsqE.
by rewrite rmorphM rmorphB rmorph1 /= -half_real.
Qed.

(** So the transport cost of two pure states is the index of DIRAC. *)
Lemma T_pure u v :
  cdot u u = 1 -> cdot v v = 1 -> T (proj u) (proj v) = (vdirac u v)%:E.
Proof.
move=> u_unit v_unit.
have /transports_coupling Hc := edge_transports_vec u_unit v_unit.
rewrite /T; have [tau0 + ->] := Tc_attained Pasym (ex_intro _ _ Hc).
by rewrite inE => /(pure_cost u_unit) ->; rewrite Re_real.
Qed.

(** ** Mixtures (MIX)

    A finite bound on [T] is attained by a coupling, and the mixture of
    two couplings is a coupling of the mixtures. *)
Lemma T_attained (rho sigma : 'M[C]_d) (e : R) :
  (T rho sigma <= e%:E)%E ->
  exists2 tau, QCouplings rho sigma tau & T rho sigma = (qcost Pasym tau)%:E.
Proof.
have [[tau Htau] _|Hnone] := pselect (exists tau, QCouplings rho sigma tau).
  have [tau0 Htau0 HT0] := Tc_attained Pasym (ex_intro _ tau Htau).
  by exists tau0; [rewrite inE in Htau0 | exact: HT0].
rewrite /T /Tc.
have -> : QCouplings rho sigma = set0.
  by apply/seteqP; split=> tau // Htau; apply: Hnone; exists tau.
by rewrite image_set0 ereal_inf0.
Qed.

Lemma ptraceRD (A B : 'M[C]_(d * d)) : ptraceR (A + B) = ptraceR A + ptraceR B.
Proof. by apply/matrixP => i j; rewrite !mxE -big_split; apply: eq_bigr => k _; rewrite mxE. Qed.

Lemma ptraceLD (A B : 'M[C]_(d * d)) : ptraceL (A + B) = ptraceL A + ptraceL B.
Proof. by apply/matrixP => i j; rewrite !mxE -big_split; apply: eq_bigr => k _; rewrite mxE. Qed.

Lemma T_mix (rho sigma rho' sigma' : 'M[C]_d) (p e e' : R) :
  0 <= p <= 1 ->
  (T rho sigma <= e%:E)%E -> (T rho' sigma' <= e'%:E)%E ->
  (T (p%:C *: rho + (1 - p%:C) *: rho') (p%:C *: sigma + (1 - p%:C) *: sigma')
     <= (p * e + (1 - p) * e')%:E)%E.
Proof.
move=> /andP[p_ge0 p_le1] H H'.
have [tau [Hd [HR HL]] HT] := T_attained H.
have [tau' [Hd' [HR' HL']] HT'] := T_attained H'.
have pC_ge0 : 0 <= p%:C :> C by rewrite ler0c.
have qE : 1 - p%:C = (1 - p)%:C :> C by rewrite rmorphB rmorph1.
have qC_ge0 : 0 <= 1 - p%:C :> C by rewrite qE ler0c subr_ge0.
have Hc : QCouplings (p%:C *: rho + (1 - p%:C) *: rho')
                     (p%:C *: sigma + (1 - p%:C) *: sigma')
                     (p%:C *: tau + (1 - p%:C) *: tau').
  split; first by apply: density_convex => //; rewrite addrC subrK.
  by rewrite ptraceRD ptraceLD !ptraceR_scale !ptraceL_scale HR HL HR' HL'.
apply: le_trans (Tc_le_qcost Pasym Hc) _.
rewrite qcost_convex // qE !Re_real lee_fin.
move: H H'; rewrite HT HT' !lee_fin => H H'.
by rewrite lerD // ler_wpM2l // subr_ge0.
Qed.

(** ** Lemma 8: the layer of COH

    The mirror overlap (48) of the pairs [k] and [l] of two families of
    vectors: [ω_kl = <f_k|g_l> <g_k|f_l>], and the index that COH assigns
    to a layer whose edges carry the indices [e]. *)
Definition vmirror (n : nat) (f g : 'I_n -> 'cV[C]_d) (k l : 'I_n) : C :=
  cdot (f k) (g l) * cdot (g k) (f l).

Lemma vmirror_diag n (f g : 'I_n -> 'cV[C]_d) k :
  vmirror f g k k = (nsq (cdot (f k) (g k)))%:C.
Proof. by rewrite /vmirror nsqE [cdot (g k) _]cdot_conj. Qed.

Definition vcoh_index (n : nat) (w e : 'I_n -> R) (f g : 'I_n -> 'cV[C]_d) : R :=
  \sum_k w k * e k -
  2^-1 * \sum_k \sum_(l | l != k)
           Num.sqrt (w k * w l) * complex.Re (vmirror f g k l).

Lemma vcoh_index_le n (w e e' : 'I_n -> R) (f g : 'I_n -> 'cV[C]_d) :
  (forall k, 0 <= w k) -> (forall k, e k <= e' k) ->
  vcoh_index w e f g <= vcoh_index w e' f g.
Proof.
move=> w_ge0 le_e; rewrite /vcoh_index lerD2r; apply: ler_sum => k _.
exact: ler_wpM2l.
Qed.

Section CohLayer.

Variables (n : nat) (f g : 'I_n -> 'cV[C]_d) (w : 'I_n -> R).
Hypotheses (f_orth : forall k l, cdot (f k) (f l) = (k == l)%:R)
           (g_orth : forall k l, cdot (g k) (g l) = (k == l)%:R).
Hypotheses (w_gt0 : forall k, 0 < w k) (w_sum : \sum_k w k = 1).

(** The layer [|φ> = Σ_k √w_k |f_k> ⊗ |g_k>] of (49). *)
Definition vlayer : 'M[C]_d := \sum_k amp (w k) *: edge (f k) (g k).

Let w_ge0 k : 0 <= w k. Proof. exact: ltW. Qed.

Lemma vlayer_adj : vlayer^t* = \sum_k amp (w k) *: (edge (f k) (g k))^t*.
Proof.
rewrite /vlayer trmxC_sum; apply: eq_bigr => k _.
by rewrite trmxC_scale amp_conj.
Qed.

Lemma vlayer_margL : vlayer *m vlayer^t* = \sum_k proj (amp (w k) *: f k).
Proof.
rewrite vlayer_adj /vlayer mulmx_suml.
apply: eq_bigr => k _; rewrite mulmx_sumr (bigD1 k) //= big1 => [|l l_ne].
  rewrite addr0 -scalemxAl -scalemxAr scalerA edge_mul_adj.
  by rewrite g_orth eqxx scale1r projZ amp_conj.
rewrite -scalemxAl -scalemxAr edge_mul_adj g_orth.
by rewrite (negbTE l_ne) scale0r !scaler0.
Qed.

Lemma vlayer_margR :
  (vlayer^t* *m vlayer)^T = \sum_k proj (amp (w k) *: g k).
Proof.
rewrite vlayer_adj /vlayer mulmx_suml linear_sum /=.
apply: eq_bigr => k _; rewrite mulmx_sumr linear_sum /=.
rewrite (bigD1 k) //= big1 => [|l l_ne].
  rewrite addr0 -scalemxAl -scalemxAr scalerA linearZ /= edge_adj_mul.
  by rewrite f_orth eqxx scale1r projZ amp_conj.
rewrite -scalemxAl -scalemxAr !linearZ /= edge_adj_mul f_orth.
by rewrite eq_sym (negbTE l_ne) scale0r !scaler0.
Qed.

Lemma vlayer_mass : lmass vlayer = 1.
Proof.
rewrite lmass_trmx vlayer_margL raddf_sum /=.
rewrite -[RHS](rmorph1 (real_complex R)) -w_sum rmorph_sum /=.
apply: eq_bigr => k _; rewrite projZ mxtraceZ tr_proj.
have := f_orth k k; rewrite /cdot eqxx => ->.
by rewrite mulr1 amp_conj amp_sq.
Qed.

Lemma vlayer_overlap :
  \tr (conjmx vlayer *m vlayer) =
  \sum_k \sum_l (Num.sqrt (w k * w l))%:C * vmirror f g k l.
Proof.
rewrite /vlayer conjmx_sum mulmx_suml raddf_sum /=.
apply: eq_bigr => k _; rewrite mulmx_sumr raddf_sum /=.
apply: eq_bigr => l _.
have -> : conjmx (amp (w k) *: edge (f k) (g k)) =
          amp (w k) *: conjmx (edge (f k) (g k)).
  by rewrite /conjmx map_mxZ; congr (_ *: _); exact: amp_conj.
rewrite -scalemxAl -scalemxAr scalerA mxtraceZ tr_conj_edge.
rewrite sqrtrM // rmorphM /= /vmirror /amp.
by congr (_ * _); rewrite mulrC.
Qed.

(** The cost of the layer is the index COH gives when every edge carries
    the index of DIRAC. *)
Lemma vlayer_cost :
  complex.Re (\tr (linterp vlayer *m Pasym d)) =
  vcoh_index w (fun k => vdirac (f k) (g k)) f g.
Proof.
rewrite cost_layer_overlap vlayer_mass vlayer_overlap half_real.
rewrite Re_scale Re_B Re_sum /vcoh_index /=.
have -> : \sum_k complex.Re (\sum_l (Num.sqrt (w k * w l))%:C * vmirror f g k l)
        = \sum_k (w k * nsq (cdot (f k) (g k)) +
                  \sum_(l | l != k)
                     Num.sqrt (w k * w l) * complex.Re (vmirror f g k l)).
  apply: eq_bigr => k _; rewrite Re_sum (bigD1 k) //=; congr (_ + _).
    by rewrite Re_scale vmirror_diag /= -expr2 sqrtr_sqr ger0_norm.
  by apply: eq_bigr => l _; rewrite Re_scale.
rewrite big_split /= opprD addrA mulrBr; congr (_ - _).
have half (x y : R) : 2^-1 * (y - y * x) = y * (2^-1 * (1 - x)) by ring.
rewrite -[X in X - _]w_sum -sumrB mulr_sumr; apply: eq_bigr => k _.
exact: half.
Qed.

End CohLayer.

(** ** Two ensembles with the same mixture (ENS)

    The ensemble of a family of [m] vectors is the matrix with one row
    for each vector, and the family mixes to the transpose of its Gram
    matrix. A unitary acting on the rows leaves that matrix unchanged. *)
Definition vensmx (m : nat) (v : 'I_m -> 'cV[C]_d) : 'M[C]_(m, d) :=
  \matrix_(k, j) v k j ord0.

Lemma sum_proj_mx m (v : 'I_m -> 'cV[C]_d) :
  \sum_k proj (v k) = ((vensmx v)^t* *m vensmx v)^T.
Proof.
apply/matrixP => i j; rewrite summxE !mxE.
by apply: eq_bigr => k _; rewrite !mxE big_ord1 !mxE mulrC.
Qed.

Lemma proj_ens m (U : 'M[C]_m) (v : 'I_m -> 'cV[C]_d) :
  U \is unitarymx ->
  \sum_l proj (\sum_k U l k *: v k) = \sum_k proj (v k).
Proof.
move=> U_unitary; rewrite !sum_proj_mx.
have -> : vensmx (fun l => \sum_k U l k *: v k) = U *m vensmx v.
  apply/matrixP => l j; rewrite !mxE summxE.
  by apply: eq_bigr => k _; rewrite !mxE.
by rewrite trmxC_mul mulmxA -[_ *m U^t* *m U]mulmxA unitary_trmxCV ?mulmx1.
Qed.

End Layers.
