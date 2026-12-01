(** * Soundness of the quantitative rules

    Theorem 4 of the notes: a derivation of [s =_ε t] describes a layered
    graph that transports [⟦s⟧] to [⟦t⟧] at antisymmetric cost at most
    [ε], so [T(⟦s⟧, ⟦t⟧) <= ε]. DIRAC draws an edge, COH puts edges in one
    layer (Lemma 8), MIX puts layers side by side and LA renames the
    vertices. *)

From QOT Require Import Prelude Tensor QuantumStates PSD SymAsym Cost.
From QOT Require Import QuantumOptimalTransport LayeredGraphs GraphOperations.
From QOT Require Import GraphCost GraphOptimality.
From mathcomp.algebra_tactics Require Import ring lra.
From Template Require Import DensityTerms DensityLayers DensityEquality.
From Template Require Import DensityDeduction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Local Open Scope ring_scope.

Section Soundness.

Variable d : nat.

Implicit Types (a b : ket d) (s t : term d) (u v : 'cV[C]_d).

(** The facts about layers in [DensityLayers.v] are stated for vectors;
    here they are read on the vectors [kden a] of ket terms over the
    basis. *)
Lemma cdot_kden a b : cdot (kden a) (kden b) = kdot a b.
Proof. by []. Qed.

(** ** The layer of DIRAC *)

Lemma edge_transports a b :
  kunit a -> kunit b ->
  transports (atom (edge (kden a) (kden b))) (tden (TKet a)) (tden (TKet b)).
Proof. exact: edge_transports_vec. Qed.

(** The cost of a coupling of two pure states. *)
Lemma tr_pure_coupling a b tau :
  kunit a -> QCouplings (tden (TKet a)) (tden (TKet b)) tau ->
  \tr (tau *m Pasym d) = (dirac_index a b)%:C.
Proof. exact: pure_cost. Qed.

Lemma gcost_pure a b (G : lgraph d) :
  kunit a -> transports G (tden (TKet a)) (tden (TKet b)) ->
  gcost Pasym G = dirac_index a b.
Proof.
move=> a_unit /transports_coupling /(tr_pure_coupling a_unit).
by rewrite /gcost /qcost => ->.
Qed.

(** ** Lemma 8 (The layer of COH), over the basis *)
Section CohLayer.

Variables (n : nat) (f g : 'I_n -> ket d) (w : 'I_n -> R).
Hypotheses (f_orth : orthonormal f) (g_orth : orthonormal g).
Hypotheses (w_gt0 : forall k, 0 < w k) (w_sum : \sum_k w k = 1).

Definition coh_layer : 'M[C]_d :=
  vlayer (fun k => kden (f k)) (fun k => kden (g k)) w.

Lemma coh_layer_margL :
  coh_layer *m coh_layer^t* = tden (tsum (fun k => KScale (amp (w k)) (f k))).
Proof. by rewrite tden_tsum /coh_layer vlayer_margL. Qed.

Lemma coh_layer_margR :
  (coh_layer^t* *m coh_layer)^T =
  tden (tsum (fun k => KScale (amp (w k)) (g k))).
Proof. by rewrite tden_tsum /coh_layer vlayer_margR. Qed.

Lemma coh_layer_mass : lmass coh_layer = 1.
Proof. by rewrite /coh_layer vlayer_mass. Qed.

Lemma coh_layer_cost :
  complex.Re (\tr (linterp coh_layer *m Pasym d)) =
  coh_index w (fun k => dirac_index (f k) (g k)) f g.
Proof. by rewrite /coh_layer vlayer_cost. Qed.

End CohLayer.

Lemma coh_index_le n (w e e' : 'I_n -> R) (f g : 'I_n -> ket d) :
  (forall k, 0 <= w k) -> (forall k, e k <= e' k) ->
  coh_index w e f g <= coh_index w e' f g.
Proof.
move=> w_ge0 le_e; rewrite /coh_index lerD2r; apply: ler_sum => k _.
exact: ler_wpM2l.
Qed.

(** ** Theorem 4 (Soundness) *)
Theorem qeq_sound e s t :
  qeq e s t ->
  exists2 G : lgraph d, transports G (tden s) (tden t) & gcost Pasym G <= e.
Proof.
elim=> {e s t}.
- move=> a b a_unit b_unit.
  have HG := edge_transports a_unit b_unit.
  by exists (atom (edge (kden a) (kden b))); rewrite ?(gcost_pure a_unit HG).
- move=> p e e' s t s' t' p01 _ [G HG leG] _ [G' HG' leG'].
  have /andP[p_ge0 p_le1] := p01.
  have pC_ge0 : 0 <= p%:C :> C by rewrite ler0c.
  have pC_le1 : p%:C <= 1 :> C by rewrite -(rmorph1 (real_complex R)) lecR.
  exists (csum p%:C G G').
    by rewrite !tden_mix //; exact: transports_csum.
  rewrite /gcost ginterp_csum // qcost_convex ?subr_ge0 //.
  rewrite -(rmorph1 (real_complex R)) -rmorphB /=.
  by rewrite lerD // ler_wpM2l // subr_ge0.
- move=> n f g w e _ IH f_orth g_orth w_gt0 w_sum.
  have f_unit k : kunit (f k) by rewrite /kunit f_orth eqxx.
  exists (atom (coh_layer f g w)).
    split.
    + by rewrite /is_lgraph gmass_atom coh_layer_mass.
    + by rewrite margL_mx big_seq1 coh_layer_margL.
    + by rewrite margR_mx big_seq1 coh_layer_margR.
  rewrite /gcost /qcost ginterp_atom coh_layer_cost //.
  apply: coh_index_le => k; first exact: ltW.
  by have [G HG] := IH k; rewrite (gcost_pure (f_unit k) HG).
- move=> e s s' t t' /laeq_sound -> _ [G HG leG] /laeq_sound <-.
  by exists G.
- move=> e e' s t _ [G HG leG] le_e.
  by exists G => //; exact: le_trans leG le_e.
Qed.

(** In particular [T(⟦s⟧, ⟦t⟧) <= ε]. *)
Corollary qeq_T e s t : qeq e s t -> (T (tden s) (tden t) <= e%:E)%E.
Proof.
move=> /qeq_sound [G /transports_coupling HG leG].
apply: le_trans (Tc_le_qcost Pasym HG) _.
by rewrite lee_fin.
Qed.

(** Both sides of a derivable equation are state terms, and its index is
    nonnegative. *)
Corollary qeq_state e s t : qeq e s t -> state_term s /\ state_term t.
Proof.
move=> /qeq_sound [G [HG HL HR] _].
rewrite /state_term !tmass_tr -HL -HR /margL /margR.
by rewrite ptraceR_trace ptraceL_trace -gmass_tr.
Qed.

Corollary qeq_ge0 e s t : qeq e s t -> 0 <= e.
Proof.
move=> /qeq_T; rewrite -lee_fin; apply: le_trans.
exact: T_ge0.
Qed.

End Soundness.
