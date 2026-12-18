(** * Layered graphs for the rules

    The matrix facts behind the quantitative rules. DIRAC draws an edge,
    COH puts edges in one layer (Lemma 8) and MIX puts layers side by
    side, and the cost of each graph is the index of its rule. A bound on
    [T] is a layered graph ([graph_of_T]) and a layered graph bounds [T]
    ([T_le_graph]); every layer is a COH layer in the bases of its Schmidt
    decomposition ([schmidt_decomp]). Isometries map layered graphs to
    layered graphs of the same cost, so [T] is invariant under them
    ([T_isometry]). *)

From QOT Require Import Prelude Tensor QuantumStates PSD SymAsym Cost.
From QOT Require Import QuantumOptimalTransport LayeredGraphs GraphOperations.
From QOT Require Import GraphCost GraphOptimality.
From mathcomp Require Import boolp classical_sets.
From mathcomp.algebra_tactics Require Import ring lra.
From Template Require Import DensityVectors.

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

(** ** The indices of DIRAC and COH

    DIRAC has index [1/2 (1 - c)] for [<[a], [b]> = |<a|b>|^2 = c], the
    probability that the SWAP test reports "different" on [|a> ⊗ |b>].
    COH has an index computed from the Hilbert–Schmidt products
    [c_kl = <f_k f_l^†, g_l g_k^†> = <f_k|g_l> <g_k|f_l>], [k != l], which
    are the mirror overlaps (47). The sum over [k != l] runs over ordered
    pairs, and is real when [c_lk = c_kl^*] ([coh_sum_real]). *)
Definition dirac_idx (c : R) : R := 2^-1 * (1 - c).

Lemma dirac_idxE c : dirac_idx c = (2^-1 * (1 - c))%R.
Proof. by []. Qed.

Definition coh_sum (m : nat) (w : 'I_m -> R) (c : 'I_m -> 'I_m -> C) : C :=
  \sum_k \sum_(l | l != k) (Num.sqrt (w k * w l))%:C * c k l.

Definition coh_idx (m : nat) (w e : 'I_m -> R) (c : 'I_m -> 'I_m -> C) : R :=
  \sum_k w k * e k - 2^-1 * complex.Re (coh_sum w c).

(** Only the [c_kl] with [k != l] count. *)
Lemma eq_coh_idx m (w e : 'I_m -> R) (c c' : 'I_m -> 'I_m -> C) :
  (forall k l, k != l -> c k l = c' k l) -> coh_idx w e c = coh_idx w e c'.
Proof.
move=> Hc; rewrite /coh_idx /coh_sum; congr (_ - 2^-1 * complex.Re _).
by apply: eq_bigr => k _; apply: eq_bigr => l lk; rewrite Hc // eq_sym.
Qed.

(** The pairs [(k, l)] and [(l, k)] have conjugate terms when
    [c_lk = c_kl^*], so taking the real part does nothing. Every model
    gives such [c_kl], since [<A^†, B^†> = <A, B>^*]. *)
Lemma coh_sum_real m (w : 'I_m -> R) (c : 'I_m -> 'I_m -> C) :
  (forall k l, k != l -> c l k = conjC (c k l)) ->
  (complex.Re (coh_sum w c))%:C = coh_sum w c.
Proof.
move=> Hc; apply: Re_real_id; rewrite /coh_sum conjC_sum.
rewrite (exchange_big_dep (fun _ => true)) //=.
apply: eq_bigr => k _; rewrite conjC_sum.
apply: eq_big => [l | l lk]; first by rewrite eq_sym.
by rewrite eq_sym in lk; rewrite rmorphM /= conjC_real [w l * _]mulrC (Hc k l).
Qed.

(** The mirror overlaps of vectors [f_k] and [g_k] satisfy
    [c_lk = c_kl^*], so on them the real part does nothing. *)
Lemma coh_sum_real_overlap n m (w : 'I_m -> R) (f g : 'I_m -> 'cV[C]_n) :
  let c k l := cdot (f k) (g l) * conjC (cdot (f l) (g k)) in
  (complex.Re (coh_sum w c))%:C = coh_sum w c.
Proof. by apply: coh_sum_real => k l _; rewrite rmorphM /= conjCK mulrC. Qed.

Lemma coh_idx_le m (w e e' : 'I_m -> R) (c : 'I_m -> 'I_m -> C) :
  (forall k, 0 <= w k) -> (forall k, e k <= e' k) ->
  coh_idx w e c <= coh_idx w e' c.
Proof.
move=> w_ge0 le_e; rewrite /coh_idx lerD2r; apply: ler_sum => k _.
exact: ler_wpM2l.
Qed.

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

Section Layers.

Variable d : nat.

Implicit Types (u v : 'cV[C]_d) (L : 'M[C]_d) (G : lgraph d).

(** ** Edges

    The layer of a single edge from the vertex labelled [u] to the vertex
    labelled [v]: its vectorisation is [|u> ⊗ |v>]. *)
Definition edge u v : 'M[C]_d := u *m v^T.

Lemma cdot_tr u v : v^T *m (u^T)^t* = (cdot u v)%:M.
Proof.
rewrite [LHS]mx11_scalar; congr (_%:M); rewrite /cdot !mxE.
by apply: eq_bigr => i _; rewrite !mxE mulrC.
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

(** ** The layer of DIRAC *)

Lemma edge_transports u v :
  cdot u u = 1 -> cdot v v = 1 ->
  transports (atom (edge u v)) (proj u) (proj v).
Proof.
move=> u_unit v_unit; split.
- rewrite /is_lgraph gmass_atom lmass_trmx edge_mul_adj v_unit scale1r.
  by rewrite mxtrace_mulC trace_mx11.
- by rewrite margL_mx big_seq1 edge_mul_adj v_unit scale1r.
- by rewrite margR_mx big_seq1 edge_adj_mul u_unit scale1r.
Qed.

(** The cost of a coupling of two pure states. *)
Lemma tr_pure_coupling u v tau :
  cdot u u = 1 -> QCouplings (proj u) (proj v) tau ->
  \tr (tau *m Pasym d) = (dirac_idx (nsq (cdot u v)))%:C.
Proof.
move=> u_unit /(coupling_pure_cost u_unit) ->.
rewrite /dirac_idx /proj mulmxA -mulmxA !cdot_mx -scalar_mxM mxE eqxx.
rewrite mulr1n [cdot v u]cdot_conj -nsqE.
by rewrite rmorphM rmorphB rmorph1 /= -half_real.
Qed.

Lemma gcost_pure u v G :
  cdot u u = 1 -> transports G (proj u) (proj v) ->
  gcost Pasym G = dirac_idx (nsq (cdot u v)).
Proof.
move=> u_unit /transports_coupling /(tr_pure_coupling u_unit).
by rewrite gcostRe => ->.
Qed.

(** ** Lemma 8 (The layer of COH)

    The layer [|φ> = Σ_k √s_k |f_k> ⊗ |g_k>] of (48) has mass one, the
    mixtures [Σ_k s_k |f_k><f_k|] and [Σ_k s_k |g_k><g_k|] as marginals,
    and the cost that COH gives when every premise is closed by
    DIRAC. *)
Section CohLayer.

Variables (n : nat) (f g : 'I_n -> 'cV[C]_d) (w : 'I_n -> R).
Hypotheses (f_orth : forall k l, cdot (f k) (f l) = (k == l)%:R).
Hypotheses (g_orth : forall k l, cdot (g k) (g l) = (k == l)%:R).
Hypotheses (w_ge0 : forall k, 0 <= w k) (w_sum : \sum_k w k = 1).

Definition coh_layer : 'M[C]_d :=
  \sum_k amp (w k) *: edge (f k) (g k).

Lemma coh_layer_adj :
  coh_layer^t* = \sum_k amp (w k) *: (edge (f k) (g k))^t*.
Proof.
rewrite /coh_layer trmxC_sum; apply: eq_bigr => k _.
by rewrite trmxC_scale amp_conj.
Qed.

Lemma coh_layer_margL :
  coh_layer *m coh_layer^t* = \sum_k proj (amp (w k) *: f k).
Proof.
rewrite coh_layer_adj /coh_layer mulmx_suml.
apply: eq_bigr => k _; rewrite mulmx_sumr (bigD1 k) //= big1 => [|l l_ne].
  rewrite addr0 -scalemxAl -scalemxAr scalerA edge_mul_adj.
  by rewrite g_orth eqxx scale1r projZ amp_conj.
rewrite -scalemxAl -scalemxAr edge_mul_adj g_orth.
by rewrite (negbTE l_ne) scale0r !scaler0.
Qed.

Lemma coh_layer_margR :
  (coh_layer^t* *m coh_layer)^T = \sum_k proj (amp (w k) *: g k).
Proof.
rewrite coh_layer_adj /coh_layer mulmx_suml linear_sum /=.
apply: eq_bigr => k _; rewrite mulmx_sumr linear_sum /=.
rewrite (bigD1 k) //= big1 => [|l l_ne].
  rewrite addr0 -scalemxAl -scalemxAr scalerA linearZ /= edge_adj_mul.
  by rewrite f_orth eqxx scale1r projZ amp_conj.
rewrite -scalemxAl -scalemxAr !linearZ /= edge_adj_mul f_orth.
by rewrite eq_sym (negbTE l_ne) scale0r !scaler0.
Qed.

Lemma coh_layer_mass : lmass coh_layer = 1.
Proof.
rewrite lmass_trmx coh_layer_margL raddf_sum /=.
rewrite -[RHS](rmorph1 (real_complex R)) -w_sum rmorph_sum /=.
apply: eq_bigr => k _.
by rewrite tr_proj cdotZl cdotZr f_orth eqxx mulr1 amp_conj amp_sq.
Qed.

Lemma coh_layer_overlap :
  \tr (conjmx coh_layer *m coh_layer) =
  \sum_k \sum_l (Num.sqrt (w k * w l))%:C *
                (cdot (f k) (g l) * conjC (cdot (f l) (g k))).
Proof.
rewrite /coh_layer conjmx_sum mulmx_suml raddf_sum /=.
apply: eq_bigr => k _; rewrite mulmx_sumr raddf_sum /=.
apply: eq_bigr => l _.
have -> : conjmx (amp (w k) *: edge (f k) (g k)) =
          amp (w k) *: conjmx (edge (f k) (g k)).
  by rewrite /conjmx map_mxZ; congr (_ *: _); exact: amp_conj.
rewrite -scalemxAl -scalemxAr scalerA mxtraceZ tr_conj_edge.
rewrite sqrtrM // rmorphM /= /amp -cdot_conj.
by congr (_ * _); rewrite mulrC.
Qed.

(** The index COH assigns when its premises are closed by DIRAC. *)
Lemma coh_layer_cost :
  complex.Re (\tr (linterp coh_layer *m Pasym d)) =
  coh_idx w (fun k => dirac_idx (nsq (cdot (f k) (g k))))
    (fun k l => cdot (f k) (g l) * conjC (cdot (f l) (g k))).
Proof.
rewrite cost_layer_overlap coh_layer_mass coh_layer_overlap half_real.
rewrite Re_scale Re_B Re_sum /coh_idx /coh_sum /=.
have -> : \sum_k complex.Re (\sum_l (Num.sqrt (w k * w l))%:C *
                              (cdot (f k) (g l) * conjC (cdot (f l) (g k))))
        = \sum_k (w k * nsq (cdot (f k) (g k)) +
                  complex.Re (\sum_(l | l != k) (Num.sqrt (w k * w l))%:C *
                     (cdot (f k) (g l) * conjC (cdot (f l) (g k))))).
  apply: eq_bigr => k _; rewrite (bigD1 k) //= Re_D; congr (_ + _).
  by rewrite Re_scale -nsqE /= -expr2 sqrtr_sqr ger0_norm.
rewrite big_split /= -Re_sum opprD addrA mulrBr; congr (_ - _).
have half (x y : R) : 2^-1 * (y - y * x) = y * (2^-1 * (1 - x)) by ring.
rewrite -[X in X - _]w_sum -sumrB mulr_sumr; apply: eq_bigr => k _.
exact: half.
Qed.

End CohLayer.

(** ** Layered graphs and the cost *)

(** A finite cost forces both sides to be density matrices. *)
Lemma T_fin_density (rho sigma : 'M[C]_d) (e : R) :
  (T rho sigma <= e%:E)%E -> is_density rho /\ is_density sigma.
Proof.
have [[tau Htau] _|Hnone] := pselect (exists tau, QCouplings rho sigma tau).
  exact: coupling_marg_density Htau.
rewrite /T TcE.
have -> : QCouplings rho sigma = set0.
  by apply/seteqP; split=> tau // Htau; apply: Hnone; exists tau.
by rewrite image_set0 ereal_inf0.
Qed.

(** A layered graph from [ρ] to [σ] bounds [T(ρ, σ)] by its cost. *)
Lemma T_le_graph (rho sigma : 'M[C]_d) G :
  transports G rho sigma -> (T rho sigma <= (gcost Pasym G)%:E)%E.
Proof.
move=> /transports_coupling HG.
exact: (Tc_le_qcost Pasym_scheme (ginterp_herm G) HG).
Qed.

(** A bound on [T] is a layered graph: an optimal coupling exists, and
    every coupling is a layered graph. *)
Lemma graph_of_T (rho sigma : 'M[C]_d) (e : R) :
  (T rho sigma <= e%:E)%E ->
  exists2 G, transports G rho sigma & gcost Pasym G <= e.
Proof.
move=> HT; have [rho_dens sigma_dens] := T_fin_density HT.
have [tau /set_mem Htau HTt] :=
  Tc_attained Pasym (kron_mem_QCouplings rho_dens sigma_dens).
have [G [HG HGt _ _]] := graph_completeness Htau.
exists G => //; rewrite -lee_fin; apply: le_trans HT.
by rewrite /T HTt -HG -gcostRe.
Qed.

(** ** The bases of a layer

    The Schmidt decomposition of the vector of a layer, as a singular
    value decomposition of its amplitude matrix:
    [Λ = Σ_k √σ_k |f_k> <g_k|^T] with [(f_k)] and [(g_k)] orthonormal and
    [σ_k > 0]. The [f_k] are the eigenvectors of [Λ Λ^t*] with a nonzero
    eigenvalue [σ_k], and [g_k] is the row of [Λ] along [f_k],
    normalised. *)
Lemma schmidt_decomp L :
  exists (n : nat) (F G : 'I_n -> 'cV[C]_d) (sv : 'I_n -> R),
    [/\ forall k l, cdot (F k) (F l) = (k == l)%:R,
        forall k l, cdot (G k) (G l) = (k == l)%:R,
        forall k, 0 < sv k
      & L = \sum_k (Num.sqrt (sv k))%:C *: edge (F k) (G k)].
Proof.
pose H := L *m L^t*.
have H_herm : H \is hermsymmx by rewrite herm_eq /H trmxC_mul trmxCK.
pose P := spectralmx H; pose sp := spectral_diag H.
have PPt : P *m P^t* = 1%:M by apply/unitarymxP; exact: spectral_unitarymx.
have PtP : P^t* *m P = 1%:M.
  by apply: unitary_trmxCV; exact: spectral_unitarymx.
have HH : H = P^t* *m diag_mx sp *m P by exact: spectral_decomp.
pose M := P *m L.
have MMt : M *m M^t* = diag_mx sp.
  rewrite /M trmxC_mul mulmxA -[P *m L *m _]mulmxA -/H HH !mulmxA PPt mul1mx.
  by rewrite -mulmxA PPt mulmx1.
have MME i i' : \sum_j M i j * conjC (M i' j) = sp ord0 i *+ (i == i').
  have /matrixP /(_ i i') := MMt; rewrite !mxE => <-.
  by apply: eq_bigr => j _; rewrite !mxE.
pose dR (i : 'I_d) : R := \sum_j nsq (M i j).
have spE i : sp ord0 i = (dR i)%:C.
  have := MME i i; rewrite eqxx mulr1n => <-.
  by rewrite /dR rmorph_sum /=; apply: eq_bigr => j _; rewrite nsqE.
have dR_ge0 i : 0 <= dR i by apply: sumr_ge0 => j _; exact: nsq_ge0.
have row0 i : dR i = 0 -> row i M = 0.
  move=> /eqP; rewrite psumr_eq0 => [/allP M0|j _]; last exact: nsq_ge0.
  apply/rowP => j; rewrite [LHS]mxE [RHS]mxE; apply/eqP; rewrite -nsq_eq0.
  by have := M0 j; rewrite mem_index_enum => /(_ isT).
pose J := [pred i | dR i != 0].
pose idx (k : 'I_#|J|) : 'I_d := enum_val k.
have idx_gt0 k : 0 < dR (idx k).
  by rewrite lt_neqAle eq_sym dR_ge0 andbT; exact: (enum_valP k).
pose F (k : 'I_#|J|) : 'cV[C]_d := (row (idx k) P)^t*.
pose G (k : 'I_#|J|) : 'cV[C]_d :=
  (Num.sqrt (dR (idx k)))^-1%:C *: (row (idx k) M)^T.
exists #|J|, F, G, (fun k => dR (idx k)); split=> //.
- move=> k l; rewrite /cdot /F trmxCK -(inj_eq enum_val_inj).
  have /matrixP /(_ (idx k) (idx l)) := PPt; rewrite !mxE => <-.
  by apply: eq_bigr => j _; rewrite !mxE.
- move=> k l.
  have -> : cdot (G k) (G l) =
      ((Num.sqrt (dR (idx k)))^-1 * (Num.sqrt (dR (idx l)))^-1)%:C *
      \sum_j M (idx l) j * conjC (M (idx k) j).
    rewrite /cdot mxE mulr_sumr; apply: eq_bigr => j _.
    rewrite !mxE rmorphM /= conjC_real rmorphM /=.
    by rewrite mulrACA [conjC _ * _]mulrC.
  rewrite MME (inj_eq enum_val_inj) eq_sym.
  have [->|_] := eqVneq k l; last by rewrite mulr0n mulr0.
  rewrite mulr1n spE -rmorphM /= -invfM -expr2 sqr_sqrtr //.
  by rewrite mulVf ?rmorph1 // gt_eqF.
- have LE : L = \sum_i (row i P)^t* *m row i M.
    rewrite -[LHS]mul1mx -PtP -mulmxA -/M; apply/matrixP => x y.
    rewrite mxE summxE; apply: eq_bigr => i _.
    by rewrite !mxE big_ord1 !mxE.
  rewrite {1}LE (bigID (mem J)) /= [X in _ + X]big1 ?addr0 => [|i].
    rewrite big_enum_val; apply: eq_bigr => k _.
    rewrite /edge /G /F linearZ /= trmxK -scalemxAr scalerA -rmorphM /=.
    by rewrite divff ?scale1r // gt_eqF // sqrtr_gt0.
  by rewrite inE negbK => /eqP /row0 ->; rewrite mulmx0.
Qed.

End Layers.

(** ** Isometries

    An isometry [V : ℂ^r → ℂ^n] ([V^† V = 1]) maps a layer [Λ] to
    [V Λ V^T], whose vector is [(V ⊗ V)] applied to that of [Λ]. It keeps
    the mass and the cost of every layer and maps both marginals to
    [V (·) V^†] ([transports_liso]). Conversely, a layered graph between
    two states in the range of [V] has all its layers in the range of
    [V ⊗ V], since the marginals vanish off the range, so it is the image
    of a graph between the states themselves ([transports_lpull]). Hence
    [T] is invariant under isometries between spaces of different
    dimensions ([T_isometry]). *)

Lemma trmx_sum_seq (I : Type) (s : seq I) (m k : nat) (F : I -> 'M[C]_(m, k)) :
  (\sum_(i <- s) F i)^T = \sum_(i <- s) (F i)^T.
Proof.
by apply/matrixP => i j; rewrite mxE !summxE; apply: eq_bigr => x _; rewrite mxE.
Qed.

Section Isometry.

Variables (n r : nat) (V : 'M[C]_(n, r)).
Hypothesis V_iso : V^t* *m V = 1%:M.

Implicit Types (L : 'M[C]_r) (G : lgraph r).

Definition liso L : 'M[C]_n := V *m L *m V^T.

Lemma VT_adj : (V^T)^t* = map_mx conjC V.
Proof. by rewrite trmxK. Qed.

Lemma V_isoT : V^T *m map_mx conjC V = 1%:M.
Proof.
have := congr1 trmx V_iso; rewrite trmx_mul trmx1 => <-.
by rewrite map_trmx trmxK.
Qed.

Lemma liso_mul_adj L : liso L *m (liso L)^t* = V *m (L *m L^t*) *m V^t*.
Proof.
rewrite /liso !trmxC_mul VT_adj !mulmxA -[V *m L *m V^T *m _]mulmxA V_isoT.
by rewrite mulmx1.
Qed.

Lemma liso_adj_mul L :
  ((liso L)^t* *m liso L)^T = V *m (L^t* *m L)^T *m V^t*.
Proof.
rewrite /liso !trmxC_mul VT_adj !mulmxA.
rewrite -[map_mx conjC V *m L^t* *m V^t* *m V]mulmxA V_iso mulmx1.
by rewrite !trmx_mul trmxK map_trmx trmxK !mulmxA map_trmx.
Qed.

Lemma lmass_liso L : lmass (liso L) = lmass L.
Proof.
by rewrite lmass_trmx liso_mul_adj mxtrace_mulC [_ *m (V *m _)]mulmxA V_iso mul1mx lmass_trmx.
Qed.

Lemma tr_conj_liso L :
  \tr (conjmx (liso L) *m liso L) = \tr (conjmx L *m L).
Proof.
rewrite /conjmx /liso !map_mxM !mulmxA -[_ *m V^t* *m V]mulmxA V_iso.
by rewrite mulmx1 mxtrace_mulC !mulmxA V_isoT mul1mx.
Qed.

Lemma gmass_liso G : gmass (map liso G) = gmass G.
Proof. by rewrite /gmass big_map; apply: eq_bigr => L _; exact: lmass_liso. Qed.

Lemma margL_liso G : margL (map liso G) = V *m margL G *m V^t*.
Proof.
rewrite !margL_mx big_map mulmx_sumr mulmx_suml.
by apply: eq_bigr => L _; exact: liso_mul_adj.
Qed.

Lemma margR_liso G : margR (map liso G) = V *m margR G *m V^t*.
Proof.
rewrite !margR_mx big_map !trmx_sum_seq mulmx_sumr mulmx_suml.
by apply: eq_bigr => L _; exact: liso_adj_mul.
Qed.

Lemma gcost_liso G : gcost Pasym (map liso G) = gcost Pasym G.
Proof.
rewrite !gcostRe !tr_ginterp_mul big_map; congr (complex.Re _).
by apply: eq_bigr => L _; rewrite !cost_layer_overlap lmass_liso tr_conj_liso.
Qed.

Lemma transports_liso G rho sigma :
  transports G rho sigma ->
  transports (map liso G) (V *m rho *m V^t*) (V *m sigma *m V^t*).
Proof.
case=> mG mL mR; split; first by rewrite /is_lgraph gmass_liso.
- by rewrite margL_liso mL.
- by rewrite margR_liso mR.
Qed.

Lemma iso_cancel (A B : 'M[C]_r) : V *m A *m V^t* = V *m B *m V^t* -> A = B.
Proof.
move=> /(congr1 (fun M => V^t* *m M *m V)).
by rewrite !mulmxA V_iso !mul1mx -!mulmxA V_iso !mulmx1.
Qed.

(** *** Layers between states in the range of [V] *)

Definition lpull (L : 'M[C]_n) : 'M[C]_r := V^t* *m L *m (V^t*)^T.

(** If [Q] kills [Σ_Λ Λ Λ^†], it kills every layer [Λ]: the masses
    [|Q Λ|^2] are nonnegative and sum to [Tr(Q (Σ_Λ Λ Λ^†) Q^†) = 0]. *)
Lemma supp_left (G : lgraph n) (Q M : 'M[C]_n) :
  \sum_(L <- G) L *m L^t* = M -> Q *m M = 0 ->
  forall L : 'M[C]_n, L \in G -> Q *m L = 0.
Proof.
move=> HM QM.
have : \sum_(L <- G) lmass (Q *m L) = 0.
  transitivity (\tr (Q *m M *m Q^t*)); last by rewrite QM mul0mx mxtrace0.
  rewrite -HM mulmx_sumr mulmx_suml raddf_sum /=; apply: eq_bigr => L _.
  by rewrite lmass_trmx trmxC_mul !mulmxA.
move=> /eqP; rewrite psumr_eq0 => [/allP HG L /HG /implyP /(_ isT)|L _].
  by rewrite lmass_eq0 => /eqP.
exact: lmass_ge0.
Qed.

Lemma QV : (1%:M - V *m V^t*) *m V = 0.
Proof. by rewrite mulmxBl mul1mx -mulmxA V_iso mulmx1 subrr. Qed.

Lemma Q_range (A : 'M[C]_r) : (1%:M - V *m V^t*) *m (V *m A *m V^t*) = 0.
Proof. by rewrite !mulmxA QV !mul0mx. Qed.

Lemma P_fix (L : 'M[C]_n) : (1%:M - V *m V^t*) *m L = 0 -> V *m V^t* *m L = L.
Proof. by move=> /eqP; rewrite mulmxBl mul1mx subr_eq0 => /eqP <-. Qed.

Lemma pull_layer (G : lgraph n) rho sigma (L : 'M[C]_n) :
  transports G (V *m rho *m V^t*) (V *m sigma *m V^t*) -> L \in G ->
  liso (lpull L) = L.
Proof.
case=> _ mL mR LG.
have PL : V *m V^t* *m L = L.
  apply: P_fix; apply: supp_left (Q_range rho) _ LG.
  by rewrite -margL_mx.
have PLT : V *m V^t* *m L^T = L^T.
  apply: P_fix; apply: (@supp_left (map trmx G)) (Q_range sigma) _ (map_f _ LG).
  rewrite -mR margR_mx big_map trmx_sum_seq; apply: eq_bigr => L' _.
  by rewrite trmx_mul map_trmx !trmxK.
have LP : L *m (V *m V^t*)^T = L.
  by have := congr1 trmx PLT; rewrite trmx_mul !trmxK.
by rewrite /liso /lpull !mulmxA PL -mulmxA -trmx_mul LP.
Qed.

Lemma transports_lpull (G : lgraph n) rho sigma :
  transports G (V *m rho *m V^t*) (V *m sigma *m V^t*) ->
  transports (map lpull G) rho sigma /\
  gcost Pasym (map lpull G) = gcost Pasym G.
Proof.
move=> HG.
have E : map liso (map lpull G) = G.
  rewrite -map_comp -[RHS]map_id; apply/eq_in_map => L LG /=.
  exact: pull_layer HG LG.
split; last by rewrite -[in RHS]E gcost_liso.
case: HG; rewrite -{1 2 3}E => mG mL mR; split.
- by rewrite /is_lgraph -gmass_liso.
- by apply: iso_cancel; rewrite -margL_liso.
- by apply: iso_cancel; rewrite -margR_liso.
Qed.

End Isometry.

Lemma le_of_fin (x y : \bar R) :
  (0 <= y)%E -> (forall e : R, (y <= e%:E)%E -> (x <= e%:E)%E) -> (x <= y)%E.
Proof.
case: y => [e _ H | _ _ | ]; [exact: H | exact: leey | by rewrite leeNy_eq].
Qed.

Theorem T_isometry n r (V : 'M[C]_(n, r)) (rho sigma : 'M[C]_r) :
  V^t* *m V = 1%:M ->
  T (V *m rho *m V^t*) (V *m sigma *m V^t*) = T rho sigma.
Proof.
move=> V_iso; apply/eqP; rewrite eq_le; apply/andP; split.
  apply: le_of_fin (T_ge0 _ _) _ => e /graph_of_T [G HG He].
  apply: le_trans (T_le_graph (transports_liso V_iso HG)) _.
  by rewrite gcost_liso // lee_fin.
apply: le_of_fin (T_ge0 _ _) _ => e /graph_of_T [G HG He].
have [HG' Hc] := transports_lpull V_iso HG.
by apply: le_trans (T_le_graph HG') _; rewrite Hc lee_fin.
Qed.
