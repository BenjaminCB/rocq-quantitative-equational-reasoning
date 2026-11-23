(** * The stabilised cost as a split coupling problem

    Müller-Hermes defines [Ts(ρ, σ) = inf_γ T(ρ ⊗ γ, σ ⊗ γ)] over ancillas
    [γ] of every finite dimension ([QOT.QuantumOptimalTransport.Ts]). His
    Theorem 4.2, equation (53) of the notes, computes it as

      [Ts(ρ, σ) = T(ρ ⊗ 1/2, σ ⊗ 1/2)
                = min { Tr(P_asym X) + Tr(P_sym Y) : X, Y ⪰ 0, X + Y ∈ C(ρ, σ) }]

    (his statement has [P_sym] and [P_asym] exchanged; the proof, and the
    notes, have them as here). We prove it without twirling. Regroup
    [(H ⊗ K) ⊗ (H ⊗ K)] as [(H ⊗ H) ⊗ (K ⊗ K)]. The swap of [H ⊗ K]
    becomes [S_H ⊗ S_K], so

      [P_asym(H ⊗ K) = P_asym(H) ⊗ P_sym(K) + P_sym(H) ⊗ P_asym(K)].

    A coupling of [ρ ⊗ γ] and [σ ⊗ γ] is cut by [P_sym(K)] and [P_asym(K)]
    into the two halves of a split coupling of [ρ] and [σ] of the same
    cost. Conversely a split coupling [(X, Y)] gives the coupling
    [X ⊗ |Φ+><Φ+| + Y ⊗ |Ψ-><Ψ-|] of [ρ ⊗ 1/2] and [σ ⊗ 1/2], with the Bell
    states [Φ+] (symmetric) and [Ψ-] (antisymmetric) on the qubit ancilla. *)

From mathcomp Require Import classical_sets.
From QOT Require Import Prelude Tensor QuantumStates PSD SymAsym Cost.
From QOT Require Import QuantumOptimalTransport LayeredGraphs GraphCost.
From QOT Require Import Vectorisation GraphOptimality.
From mathcomp.algebra_tactics Require Import ring lra.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Local Open Scope ring_scope.

(** ** Pairs of indices *)

Definition unpair (m n : nat) (p : 'I_(m * n)) : 'I_m * 'I_n :=
  enum_val (cast_ord (esym (mxvec_cast m n)) p).

Lemma unpairK (m n : nat) (p : 'I_(m * n)) :
  mxvec_index (unpair p).1 (unpair p).2 = p.
Proof.
by rewrite /mxvec_index /unpair -surjective_pairing enum_valK cast_ordKV.
Qed.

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

(** ** Partial traces between factors of different dimensions

    [ptr] traces out the second factor of [ℂ^m ⊗ ℂ^n] and [ptl] the first.
    At [m = n] they are [QOT]'s [ptraceR] and [ptraceL]. *)
Section PartialTrace.

Variables m n : nat.
Implicit Types (A B : 'M[C]_(m * n)).

Definition ptr A : 'M[C]_m :=
  \matrix_(i, j) \sum_(k : 'I_n) A (mxvec_index i k) (mxvec_index j k).

Definition ptl A : 'M[C]_n :=
  \matrix_(i, j) \sum_(k : 'I_m) A (mxvec_index k i) (mxvec_index k j).

Lemma ptrD A B : ptr (A + B) = ptr A + ptr B.
Proof.
by apply/matrixP => i j; rewrite !mxE -big_split; apply: eq_bigr => k _; rewrite mxE.
Qed.

Lemma ptlD A B : ptl (A + B) = ptl A + ptl B.
Proof.
by apply/matrixP => i j; rewrite !mxE -big_split; apply: eq_bigr => k _; rewrite mxE.
Qed.

Lemma ptr_trace A : \tr (ptr A) = \tr A.
Proof.
rewrite /mxtrace sum_pair; apply: eq_bigr => i _; rewrite mxE.
by [].
Qed.

Lemma ptr_kron (M : 'M[C]_m) (N : 'M[C]_n) : ptr (M *t* N) = \tr N *: M.
Proof.
apply/matrixP => i j; rewrite !mxE /mxtrace mulr_suml.
by apply: eq_bigr => k _; rewrite kronmxE mulrC.
Qed.

Lemma ptl_kron (M : 'M[C]_m) (N : 'M[C]_n) : ptl (M *t* N) = \tr M *: N.
Proof.
apply/matrixP => i j; rewrite !mxE /mxtrace mulr_suml.
by apply: eq_bigr => k _; rewrite kronmxE.
Qed.

Lemma ptr_adj A : ptr (A^t*) = (ptr A)^t*.
Proof.
apply/matrixP => i j; rewrite !mxE rmorph_sum; apply: eq_bigr => k _.
by rewrite !mxE.
Qed.

Lemma ptl_adj A : ptl (A^t*) = (ptl A)^t*.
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

Lemma kron1_mulE (B : 'M[C]_n) A i k q :
  ((1%:M *t* B) *m A) (mxvec_index i k) q =
  \sum_l B k l * A (mxvec_index i l) q.
Proof.
rewrite mxE sum_pair (@sum_collapse _ i) => [|i' i'i]; last first.
  by rewrite big1 // => l _; rewrite kronmxE mxE eq_sym (negbTE i'i) !mul0r.
by apply: eq_bigr => l _; rewrite kronmxE mxE eqxx mul1r.
Qed.

Lemma mul_kron1E (B : 'M[C]_n) A p i k :
  (A *m (1%:M *t* B)) p (mxvec_index i k) =
  \sum_l A p (mxvec_index i l) * B l k.
Proof.
rewrite mxE sum_pair (@sum_collapse _ i) => [|i' i'i]; last first.
  by rewrite big1 // => l _; rewrite kronmxE mxE (negbTE i'i) mul0r mulr0.
by apply: eq_bigr => l _; rewrite kronmxE mxE eqxx mul1r.
Qed.

(** An operator on the traced factor moves around the trace. *)
Lemma ptr_mulC (B : 'M[C]_n) A :
  ptr ((1%:M *t* B) *m A) = ptr (A *m (1%:M *t* B)).
Proof.
apply/matrixP => i j; rewrite !mxE.
under eq_bigr => k _ do rewrite kron1_mulE.
under [RHS]eq_bigr => k _ do rewrite mul_kron1E.
rewrite exchange_big /=; apply: eq_bigr => k _; apply: eq_bigr => l _.
by rewrite mulrC.
Qed.

Lemma tr_ptr_mul (M : 'M[C]_m) A :
  \tr (ptr A *m M) = \tr (A *m (M *t* 1%:M)).
Proof.
rewrite /mxtrace [RHS]sum_pair; apply: eq_bigr => i _.
rewrite mxE; under eq_bigr => j _ do rewrite mxE mulr_suml.
rewrite exchange_big /=; apply: eq_bigr => k _.
rewrite mxE sum_pair; apply: eq_bigr => j _.
rewrite (@sum_collapse _ k) => [|l lk]; last first.
  by rewrite kronmxE mxE (negbTE lk) mulr0 mulr0.
by rewrite kronmxE mxE eqxx mulr1.
Qed.

End PartialTrace.

(** ** Bilinearity of the Kronecker product *)

Lemma kronDl (m1 n1 m2 n2 : nat) (A A' : 'M[C]_(m1, n1)) (B : 'M[C]_(m2, n2)) :
  (A + A') *t* B = A *t* B + A' *t* B.
Proof.
apply/matrixP => p q; case/mxvec_indexP: p => i1 i2.
by case/mxvec_indexP: q => j1 j2; rewrite !(kronmxE, mxE) mulrDl.
Qed.

Lemma kronDr (m1 n1 m2 n2 : nat) (A : 'M[C]_(m1, n1)) (B B' : 'M[C]_(m2, n2)) :
  A *t* (B + B') = A *t* B + A *t* B'.
Proof.
apply/matrixP => p q; case/mxvec_indexP: p => i1 i2.
by case/mxvec_indexP: q => j1 j2; rewrite !(kronmxE, mxE) mulrDr.
Qed.

Lemma kronZl (m1 n1 m2 n2 : nat) (c : C) (A : 'M[C]_(m1, n1)) (B : 'M[C]_(m2, n2)) :
  (c *: A) *t* B = c *: (A *t* B).
Proof.
apply/matrixP => p q; case/mxvec_indexP: p => i1 i2.
by case/mxvec_indexP: q => j1 j2; rewrite !(kronmxE, mxE) mulrA.
Qed.

Lemma kronZr (m1 n1 m2 n2 : nat) (c : C) (A : 'M[C]_(m1, n1)) (B : 'M[C]_(m2, n2)) :
  A *t* (c *: B) = c *: (A *t* B).
Proof.
apply/matrixP => p q; case/mxvec_indexP: p => i1 i2.
by case/mxvec_indexP: q => j1 j2; rewrite !(kronmxE, mxE) mulrCA.
Qed.

Lemma kronNl (m1 n1 m2 n2 : nat) (A : 'M[C]_(m1, n1)) (B : 'M[C]_(m2, n2)) :
  (- A) *t* B = - (A *t* B).
Proof. by rewrite -scaleN1r kronZl scaleN1r. Qed.

Lemma kronNr (m1 n1 m2 n2 : nat) (A : 'M[C]_(m1, n1)) (B : 'M[C]_(m2, n2)) :
  A *t* (- B) = - (A *t* B).
Proof. by rewrite -scaleN1r kronZr scaleN1r. Qed.

Lemma kron0l (m1 n1 m2 n2 : nat) (B : 'M[C]_(m2, n2)) :
  (0 : 'M[C]_(m1, n1)) *t* B = 0.
Proof. by rewrite -(scale0r (0 : 'M[C]_(m1, n1))) kronZl scale0r. Qed.

Lemma tr_kron (m n : nat) (A : 'M[C]_m) (B : 'M[C]_n) :
  \tr (A *t* B) = \tr A * \tr B.
Proof. by rewrite -(ptr_trace (A *t* B)) ptr_kron mxtraceZ mulrC. Qed.

Lemma kron_herm (m n : nat) (A : 'M[C]_m) (B : 'M[C]_n) :
  A \is hermsymmx -> B \is hermsymmx -> A *t* B \is hermsymmx.
Proof. by rewrite !herm_eq kron_trmxC => /eqP {1}-> /eqP {1}->. Qed.

(** ** Regrouping [(H ⊗ K) ⊗ (H ⊗ K)] as [(H ⊗ H) ⊗ (K ⊗ K)]

    [Rg] is the permutation matrix sending the basis vector
    [(i, a) ⊗ (j, b)] to [(i, j) ⊗ (a, b)]. *)
Section Regroup.

Variables d D : nat.

Definition rg (p : 'I_((d * d) * (D * D))) : 'I_((d * D) * (d * D)) :=
  let: (ij, ab) := unpair p in let: (i, j) := unpair ij in
  let: (a, b) := unpair ab in mxvec_index (mxvec_index i a) (mxvec_index j b).

Definition ug (x : 'I_((d * D) * (d * D))) : 'I_((d * d) * (D * D)) :=
  let: (ia, jb) := unpair x in let: (i, a) := unpair ia in
  let: (j, b) := unpair jb in mxvec_index (mxvec_index i j) (mxvec_index a b).

Lemma rgE i j a b :
  rg (mxvec_index (mxvec_index i j) (mxvec_index a b)) =
  mxvec_index (mxvec_index i a) (mxvec_index j b).
Proof. by rewrite /rg !unpair_mxvec. Qed.

Lemma ugE i a j b :
  ug (mxvec_index (mxvec_index i a) (mxvec_index j b)) =
  mxvec_index (mxvec_index i j) (mxvec_index a b).
Proof. by rewrite /ug !unpair_mxvec. Qed.

Lemma rgK : cancel rg ug.
Proof.
move=> p; case/mxvec_indexP: p => ij ab.
case/mxvec_indexP: ij => i j; case/mxvec_indexP: ab => a b.
by rewrite rgE ugE.
Qed.

Lemma ugK : cancel ug rg.
Proof.
move=> x; case/mxvec_indexP: x => ia jb.
case/mxvec_indexP: ia => i a; case/mxvec_indexP: jb => j b.
by rewrite ugE rgE.
Qed.

Definition Rg : 'M[C]_((d * d) * (D * D), (d * D) * (d * D)) :=
  \matrix_(p, x) (x == rg p)%:R.

Lemma Rg_mulE (k : nat) (M : 'M[C]_((d * D) * (d * D), k)) p y :
  (Rg *m M) p y = M (rg p) y.
Proof.
rewrite mxE (@sum_collapse _ (rg p)) => [|x xp]; last first.
  by rewrite mxE (negbTE xp) mul0r.
by rewrite mxE eqxx mul1r.
Qed.

Lemma mul_RgTE (k : nat) (M : 'M[C]_(k, (d * D) * (d * D))) x p :
  (M *m Rg^T) x p = M x (rg p).
Proof.
rewrite mxE (@sum_collapse _ (rg p)) => [|y yp]; last first.
  by rewrite mxE mxE (negbTE yp) mulr0.
by rewrite mxE mxE eqxx mulr1.
Qed.

Lemma RgT_mulE (k : nat) (M : 'M[C]_((d * d) * (D * D), k)) x y :
  (Rg^T *m M) x y = M (ug x) y.
Proof.
rewrite mxE (@sum_collapse _ (ug x)) => [|p px]; last first.
  by rewrite !mxE -(can2_eq ugK rgK) eq_sym (negbTE px) mul0r.
by rewrite !mxE ugK eqxx mul1r.
Qed.

Lemma mul_RgE (k : nat) (M : 'M[C]_(k, (d * d) * (D * D))) x y :
  (M *m Rg) x y = M x (ug y).
Proof.
rewrite mxE (@sum_collapse _ (ug y)) => [|p py]; last first.
  by rewrite !mxE -(can2_eq ugK rgK) eq_sym (negbTE py) mulr0.
by rewrite !mxE ugK eqxx mulr1.
Qed.

Lemma Rg_adj : Rg^t* = Rg^T.
Proof. by apply/matrixP => x p; rewrite !mxE conjC_nat. Qed.

Lemma Rg_RgT : Rg *m Rg^T = 1%:M.
Proof.
apply/matrixP => p q; rewrite Rg_mulE !mxE.
by rewrite (inj_eq (can_inj rgK)) eq_sym.
Qed.

Lemma RgT_Rg : Rg^T *m Rg = 1%:M.
Proof.
apply/matrixP => x y; rewrite RgT_mulE !mxE ugK.
by rewrite eq_sym.
Qed.

Lemma regroupE (G : 'M[C]_((d * D) * (d * D))) p q :
  (Rg *m G *m Rg^T) p q = G (rg p) (rg q).
Proof. by rewrite mul_RgTE Rg_mulE. Qed.

Lemma ungroupE (Z : 'M[C]_((d * d) * (D * D))) x y :
  (Rg^T *m Z *m Rg) x y = Z (ug x) (ug y).
Proof. by rewrite mul_RgE RgT_mulE. Qed.

(** The swap of [H ⊗ K] is the tensor product of the swaps. *)
Lemma regroup_flip : Rg *m flipmx (d * D) *m Rg^T = flipmx d *t* flipmx D.
Proof.
apply/matrixP => p q; case/mxvec_indexP: p => ij ab.
case/mxvec_indexP: ij => i j; case/mxvec_indexP: ab => a b.
case/mxvec_indexP: q => ij ab.
case/mxvec_indexP: ij => i' j'; case/mxvec_indexP: ab => a' b'.
rewrite regroupE !rgE flipmxE kronmxE !flipmxE !mxvec_index_inj2.
by rewrite -natrM mulnb andbACA.
Qed.

Lemma regroup_Pasym :
  Rg *m Pasym (d * D) *m Rg^T = Pasym d *t* Psym D + Psym d *t* Pasym D.
Proof.
have E : Rg *m Pasym (d * D) *m Rg^T =
         2^-1 *: (1%:M - flipmx d *t* flipmx D).
  rewrite /Pasym -scalemxAr -scalemxAl mulmxBr mulmx1 mulmxBl Rg_RgT.
  by rewrite regroup_flip.
rewrite E /Pasym /Psym !kronZl !kronZr !kronDl !kronDr !kronNl !kronNr.
rewrite kron1mx2; apply/matrixP => p q; rewrite !mxE.
by field.
Qed.

(** The marginals of a coupling, read in the regrouped factors. *)
Lemma ptr_regroup (G : 'M[C]_((d * D) * (d * D))) :
  ptr (ptr (Rg *m G *m Rg^T)) = ptr (ptraceR G).
Proof.
apply/matrixP => i i'; rewrite !mxE.
under eq_bigr => j _ do rewrite mxE sum_pair.
under [RHS]eq_bigr => a _ do rewrite mxE sum_pair.
rewrite exchange_big /=; apply: eq_bigr => a _.
apply: eq_bigr => j _; apply: eq_bigr => b _.
by rewrite regroupE !rgE.
Qed.

Lemma ptl_regroup (G : 'M[C]_((d * D) * (d * D))) :
  ptl (ptr (Rg *m G *m Rg^T)) = ptr (ptraceL G).
Proof.
apply/matrixP => j j'; rewrite !mxE.
under eq_bigr => i _ do rewrite mxE sum_pair.
under [RHS]eq_bigr => b _ do rewrite mxE sum_pair.
under eq_bigr => i _ do rewrite exchange_big /=.
rewrite exchange_big /=; apply: eq_bigr => b _.
apply: eq_bigr => i _; apply: eq_bigr => a _.
by rewrite regroupE !rgE.
Qed.

Lemma ptraceR_ungroup (A : 'M[C]_(d * d)) (B : 'M[C]_(D * D)) :
  ptraceR (Rg^T *m (A *t* B) *m Rg) = ptr A *t* ptr B.
Proof.
apply/matrixP => x y; case/mxvec_indexP: x => i a; case/mxvec_indexP: y => i' a'.
rewrite kronmxE !mxE sum_pair mulr_suml; apply: eq_bigr => j _.
rewrite mulr_sumr; apply: eq_bigr => b _.
by rewrite ungroupE !ugE kronmxE.
Qed.

Lemma ptraceL_ungroup (A : 'M[C]_(d * d)) (B : 'M[C]_(D * D)) :
  ptraceL (Rg^T *m (A *t* B) *m Rg) = ptl A *t* ptl B.
Proof.
apply/matrixP => x y; case/mxvec_indexP: x => j b; case/mxvec_indexP: y => j' b'.
rewrite kronmxE !mxE sum_pair mulr_suml; apply: eq_bigr => i _.
rewrite mulr_sumr; apply: eq_bigr => a _.
by rewrite ungroupE !ugE kronmxE.
Qed.

End Regroup.

Lemma tr_sum_kron (m n : nat) (X Y P1 P2 : 'M[C]_m) (B1 B2 Q1 Q2 : 'M[C]_n) :
  \tr ((X *t* B1 + Y *t* B2) *m (P1 *t* Q1 + P2 *t* Q2)) =
  \tr (X *m P1) * \tr (B1 *m Q1) + \tr (X *m P2) * \tr (B1 *m Q2) +
  (\tr (Y *m P1) * \tr (B2 *m Q1) + \tr (Y *m P2) * \tr (B2 *m Q2)).
Proof. by rewrite mulmxDl !mulmxDr !kron_mulmx !mxtraceD !tr_kron. Qed.

Lemma ptr_split (m n : nat) (Z : 'M[C]_(m * n)) (Q1 Q2 : 'M[C]_n) :
  Q1 + Q2 = 1%:M ->
  ptr (Z *m (1%:M *t* Q1)) + ptr (Z *m (1%:M *t* Q2)) = ptr Z.
Proof. by move=> HQ; rewrite -ptrD -mulmxDr -kronDr HQ kron1mx2 mulmx1. Qed.

Lemma tr_ptr_split (m n : nat) (Z : 'M[C]_(m * n)) (P1 P2 : 'M[C]_m) (Q1 Q2 : 'M[C]_n) :
  \tr (ptr (Z *m (1%:M *t* Q1)) *m P1) + \tr (ptr (Z *m (1%:M *t* Q2)) *m P2) =
  \tr (Z *m (P1 *t* Q1 + P2 *t* Q2)).
Proof.
rewrite !tr_ptr_mul -!mulmxA !kron_mulmx !mulmx1 !mul1mx mulmxDr mxtraceD.
by [].
Qed.

(** ** The symmetric and antisymmetric projectors *)

Lemma Psym_eq (d : nat) : Psym d = 1%:M - Pasym d.
Proof.
rewrite /Psym /Pasym; apply/matrixP => p q; rewrite !mxE.
by field.
Qed.

Lemma Psym_herm (d : nat) : Psym d \is hermsymmx.
Proof.
rewrite Psym_eq herm_eq trmxC_sub trmxC1.
by move: (Pasym_herm d); rewrite herm_eq => /eqP <-.
Qed.

Lemma Psym_idem (d : nat) : Psym d *m Psym d = Psym d.
Proof.
rewrite Psym_eq mulmxBl mul1mx mulmxBr mulmx1 Pasym_idem.
by rewrite subrr subr0.
Qed.

Lemma ptrZ (m n : nat) (c : C) (A : 'M[C]_(m * n)) : ptr (c *: A) = c *: ptr A.
Proof.
apply/matrixP => i j; rewrite !mxE mulr_sumr.
by apply: eq_bigr => k _; rewrite mxE.
Qed.

Lemma ptlZ (m n : nat) (c : C) (A : 'M[C]_(m * n)) : ptl (c *: A) = c *: ptl A.
Proof.
apply/matrixP => i j; rewrite !mxE mulr_sumr.
by apply: eq_bigr => k _; rewrite mxE.
Qed.

Lemma ptraceR_ptr (d : nat) (A : 'M[C]_(d * d)) : ptraceR A = ptr A.
Proof. by []. Qed.

Lemma ptraceL_ptl (d : nat) (A : 'M[C]_(d * d)) : ptraceL A = ptl A.
Proof. by []. Qed.

(** A Kronecker product with a rank-one positive operator is positive. *)
Lemma psd_kron_proj (m n : nat) (A : 'M[C]_m) (b : 'cV[C]_n) :
  psdmx A -> psdmx (A *t* (b *m b^t*)).
Proof.
move=> A_psd v.
pose u : 'rV[C]_m := \row_i \sum_a v ord0 (mxvec_index i a) * b a ord0.
have uE i : u ord0 i = \sum_a v ord0 (mxvec_index i a) * b a ord0 by rewrite mxE.
have -> : (v *m (A *t* (b *m b^t*)) *m v^t*) ord0 ord0 =
          (u *m A *m u^t*) ord0 ord0.
  rewrite !quadE sum_pair; apply: eq_bigr => i _.
  under eq_bigr => a _ do rewrite sum_pair.
  rewrite exchange_big /=; apply: eq_bigr => j _.
  rewrite !uE rmorph_sum mulr_suml mulr_suml; apply: eq_bigr => a _.
  rewrite mulr_sumr; apply: eq_bigr => c _.
  rewrite kronmxE !mxE big_ord1 !mxE rmorphM /=.
  ring.
exact: A_psd.
Qed.

(** ** The qubit ancilla

    [Φ+ = (|00> + |11>)/√2] is the vector of the layer [1/√2 · 1] and
    [Ψ- = (|01> - |10>)/√2] that of [1/√2 · J]. Both have the maximally
    mixed qubit as their two marginals; the first is fixed by the swap and
    the second is negated by it. *)
Section Qubit.

Lemma sum2 (F : 'I_2 -> C) : \sum_i F i = F ord0 + F ord_max.
Proof. by rewrite big_ord_recl big_ord1; congr (_ + _); congr F; apply/val_inj. Qed.

Lemma ord2P (a : 'I_2) : a = ord0 \/ a = ord_max.
Proof. by case: a => [[|[|//]]] H; [left|right]; apply/val_inj. Qed.

Definition Jmx : 'M[C]_2 :=
  \matrix_(a, b) (((a == ord0) && (b == ord_max))%:R -
                  ((a == ord_max) && (b == ord0))%:R).

Ltac qubit_entries :=
  by rewrite /= ?eqxx /= ?(rmorphN, rmorphB, conjC_nat, conjC0, conjC1) /=; simpc.

Lemma Jmx_unit : Jmx *m Jmx^t* = 1%:M.
Proof.
apply/matrixP => a b; rewrite !mxE sum2 !mxE.
by case: (ord2P a) => ->; case: (ord2P b) => ->; qubit_entries.
Qed.

Lemma Jmx_unit' : (Jmx^t* *m Jmx)^T = 1%:M.
Proof.
apply/matrixP => a b; rewrite !mxE sum2 !mxE.
by case: (ord2P a) => ->; case: (ord2P b) => ->; qubit_entries.
Qed.

Lemma conjmx_Jmx : conjmx Jmx = Jmx.
Proof.
apply/matrixP => a b; rewrite !mxE.
by case: (ord2P a) => ->; case: (ord2P b) => ->; qubit_entries.
Qed.

Lemma tr_Jmx2 : \tr (conjmx Jmx *m Jmx) = - 2%:R.
Proof.
rewrite conjmx_Jmx /mxtrace sum2 !mxE !sum2 !mxE.
qubit_entries.
Qed.

Lemma lmass_Jmx : lmass Jmx = 2%:R.
Proof.
rewrite /lmass sum2 !sum2 !mxE /= ?eqxx /=.
by rewrite subrr sub0r subr0 normrN normr0 normr1 expr0n expr1n /= add0r addr0.
Qed.

Lemma conjmx1 : conjmx (1%:M : 'M[C]_2) = 1%:M.
Proof. by apply/matrixP => a b; rewrite !mxE conjC_nat. Qed.

Definition maxmix : 'M[C]_2 := 2^-1 *: 1%:M.

Definition bell_sym : 'M[C]_(2 * 2) := 2^-1 *: linterp (1%:M : 'M[C]_2).
Definition bell_asym : 'M[C]_(2 * 2) := 2^-1 *: linterp Jmx.

Lemma half_ge0 : 0 <= (2^-1 : C).
Proof. by rewrite invr_ge0 ler0n. Qed.

Lemma half_conjC : conjC (2^-1 : C) = 2^-1.
Proof. by rewrite fmorphV /= conjC_nat. Qed.

Lemma bell_herm (L : 'M[C]_2) : (2^-1 *: linterp L : 'M[C]_(2 * 2)) \is hermsymmx.
Proof. by apply: herm_scale_real; [exact: half_conjC | exact: linterp_herm]. Qed.

Lemma ptr_bell (L : 'M[C]_2) : L *m L^t* = 1%:M -> ptr (2^-1 *: linterp L) = maxmix.
Proof. by move=> HL; rewrite ptrZ -ptraceR_ptr ptraceR_linterp HL. Qed.

Lemma ptl_bell (L : 'M[C]_2) : (L^t* *m L)^T = 1%:M -> ptl (2^-1 *: linterp L) = maxmix.
Proof. by move=> HL; rewrite ptlZ -ptraceL_ptl ptraceL_linterp HL. Qed.

Lemma tr_bell (L : 'M[C]_2) : lmass L = 2%:R -> \tr (2^-1 *: linterp L) = 1.
Proof. by move=> HL; rewrite mxtraceZ -lmass_tr HL mulVf ?pnatr_eq0. Qed.

Lemma ptr_bell_sym : ptr bell_sym = maxmix.
Proof. by rewrite ptr_bell // mul1mx trmxC1. Qed.

Lemma ptl_bell_sym : ptl bell_sym = maxmix.
Proof. by rewrite ptl_bell // trmxC1 mul1mx trmx1. Qed.

Lemma ptr_bell_asym : ptr bell_asym = maxmix.
Proof. by rewrite ptr_bell // Jmx_unit. Qed.

Lemma ptl_bell_asym : ptl bell_asym = maxmix.
Proof. by rewrite ptl_bell // Jmx_unit'. Qed.

Lemma tr_bell_Psym (L : 'M[C]_2) :
  \tr ((2^-1 *: linterp L) *m Psym 2) =
  \tr (2^-1 *: linterp L) - \tr ((2^-1 *: linterp L) *m Pasym 2).
Proof. by rewrite Psym_eq mulmxBr mulmx1 linearB. Qed.

Lemma bell_sym_Pasym : \tr (bell_sym *m Pasym 2) = 0.
Proof.
rewrite /bell_sym -scalemxAl mxtraceZ cost_layer_overlap conjmx1 mul1mx.
by rewrite mxtrace1 lmass1 subrr !mulr0.
Qed.

Lemma bell_asym_Pasym : \tr (bell_asym *m Pasym 2) = 1.
Proof.
rewrite /bell_asym -scalemxAl mxtraceZ cost_layer_overlap tr_Jmx2 lmass_Jmx.
by rewrite opprK mulrA -natrD; field.
Qed.

Lemma bell_sym_Psym : \tr (bell_sym *m Psym 2) = 1.
Proof.
by rewrite tr_bell_Psym bell_sym_Pasym subr0 tr_bell // lmass1.
Qed.

Lemma bell_asym_Psym : \tr (bell_asym *m Psym 2) = 0.
Proof.
by rewrite tr_bell_Psym bell_asym_Pasym tr_bell ?subrr // lmass_Jmx.
Qed.

Lemma psd_kron_bell (m : nat) (A : 'M[C]_m) (L : 'M[C]_2) :
  psdmx A -> psdmx (A *t* (2^-1 *: linterp L : 'M[C]_(2 * 2))).
Proof.
by move=> A_psd; rewrite kronZr; apply: psd_scale half_ge0 _; exact: psd_kron_proj.
Qed.

End Qubit.

Lemma RgT_adj (d D : nat) : (Rg d D)^T^t* = Rg d D.
Proof. by apply/matrixP => p x; rewrite !mxE conjC_nat. Qed.

Lemma trmxC1' (n : nat) : (1%:M : 'M[C]_n)^t* = 1%:M.
Proof. exact: trmxC1. Qed.

Lemma maxmix_density : is_density maxmix.
Proof.
split; first by apply: herm_scale_real; rewrite ?half_conjC // herm_eq trmxC1.
split; last by rewrite mxtraceZ mxtrace1 mulVf ?pnatr_eq0.
apply: psd_scale half_ge0 _ => v; rewrite mulmx1.
exact: rv_selfdot_ge0.
Qed.

(** ** Split couplings (53) *)
Section Split.

Variable d : nat.

Implicit Types (rho sigma : 'M[C]_d) (X Y : 'M[C]_(d * d)).

(** A split coupling: a coupling [X + Y] whose layers are sorted into the
    ones charged by [P_asym] (in [X]) and those charged by [P_sym] (in
    [Y]). *)
Definition split_coupling rho sigma X Y : Prop :=
  [/\ X \is hermsymmx, psdmx X, Y \is hermsymmx, psdmx Y
    & QCouplings rho sigma (X + Y)].

Definition scost X Y : R :=
  complex.Re (\tr (X *m Pasym d) + \tr (Y *m Psym d)).

(** *** A split coupling is a coupling with an ancilla

    Given two states [Bs], [Ba] of [K ⊗ K] with the same marginals [γ],
    [Bs] fixed by the swap and [Ba] negated by it, [X ⊗ Bs + Y ⊗ Ba] is a
    coupling of [ρ ⊗ γ] and [σ ⊗ γ] of cost [Tr(P_asym X) + Tr(P_sym Y)]. *)
Section Lift.

Variables (D : nat) (gamma : 'M[C]_D) (Bs Ba : 'M[C]_(D * D)).
Hypotheses (Bs_herm : Bs \is hermsymmx) (Ba_herm : Ba \is hermsymmx).
Hypotheses (Bs_psd : forall A : 'M[C]_(d * d), psdmx A -> psdmx (A *t* Bs)).
Hypotheses (Ba_psd : forall A : 'M[C]_(d * d), psdmx A -> psdmx (A *t* Ba)).
Hypotheses (Bs_tr : \tr Bs = 1) (Ba_tr : \tr Ba = 1).
Hypotheses (Bs_ptr : ptr Bs = gamma) (Ba_ptr : ptr Ba = gamma).
Hypotheses (Bs_ptl : ptl Bs = gamma) (Ba_ptl : ptl Ba = gamma).
Hypotheses (Bs_sym : \tr (Bs *m Psym D) = 1) (Bs_asym : \tr (Bs *m Pasym D) = 0).
Hypotheses (Ba_sym : \tr (Ba *m Psym D) = 0) (Ba_asym : \tr (Ba *m Pasym D) = 1).

Lemma split_coupling_lift_gen rho sigma X Y :
  split_coupling rho sigma X Y ->
  exists2 G, QCouplings (rho *t* gamma) (sigma *t* gamma) G &
    complex.Re (\tr (G *m Pasym (d * D))) = scost X Y.
Proof.
case=> Xh Xp Yh Yp [[_ [_ trXY]] [HR HL]].
pose M := X *t* Bs + Y *t* Ba.
pose R := Rg d D.
have Mh : M \is hermsymmx by apply: hermD; exact: kron_herm.
have Mp : psdmx M by apply: psdD; [exact: Bs_psd | exact: Ba_psd].
have RMR : R^T *m M *m R =
           R^T *m (X *t* Bs) *m R + R^T *m (Y *t* Ba) *m R.
  by rewrite /M mulmxDr mulmxDl.
exists (R^T *m M *m R).
  split; [split; [|split] | split].
  - rewrite herm_eq; apply/eqP; rewrite !trmxC_mul RgT_adj Rg_adj.
    by move: Mh; rewrite herm_eq => /eqP {1}<-; rewrite mulmxA.
  - by have := psd_conj R^T Mp; rewrite RgT_adj.
  - rewrite mxtrace_mulC mulmxA Rg_RgT mul1mx /M mxtraceD !tr_kron.
    by rewrite Bs_tr Ba_tr !mulr1 -mxtraceD.
  - rewrite RMR ptraceRD !ptraceR_ungroup Bs_ptr Ba_ptr -kronDl -ptrD.
    by rewrite -ptraceR_ptr HR.
  - rewrite RMR ptraceLD !ptraceL_ungroup Bs_ptl Ba_ptl -kronDl -ptlD.
    by rewrite -ptraceL_ptl HL.
have -> : \tr (R^T *m M *m R *m Pasym (d * D)) =
          \tr (M *m (R *m Pasym (d * D) *m R^T)).
  by rewrite -!mulmxA mxtrace_mulC !mulmxA.
rewrite regroup_Pasym tr_sum_kron Bs_sym Bs_asym Ba_sym Ba_asym /scost.
by congr complex.Re; ring.
Qed.

End Lift.

(** With the qubit ancilla, [Bs = |Φ+><Φ+|] and [Ba = |Ψ-><Ψ-|]. *)
Lemma split_coupling_lift rho sigma X Y :
  split_coupling rho sigma X Y ->
  exists2 G, QCouplings (rho *t* maxmix) (sigma *t* maxmix) G &
    complex.Re (\tr (G *m Pasym (d * 2))) = scost X Y.
Proof.
have trs : \tr bell_sym = 1 by rewrite tr_bell // lmass1.
have tra : \tr bell_asym = 1 by rewrite tr_bell // lmass_Jmx.
exact: (split_coupling_lift_gen (bell_herm _) (bell_herm _)
  (fun A => @psd_kron_bell _ A _) (fun A => @psd_kron_bell _ A _) trs tra
  ptr_bell_sym ptr_bell_asym ptl_bell_sym ptl_bell_asym
  bell_sym_Psym bell_sym_Pasym bell_asym_Psym bell_asym_Pasym).
Qed.

(** *** A coupling with any ancilla cuts into a split coupling *)
Lemma coupling_split (D : nat) rho sigma (gamma : 'M[C]_D) G :
  \tr gamma = 1 -> QCouplings (rho *t* gamma) (sigma *t* gamma) G ->
  exists X Y, split_coupling rho sigma X Y /\
    scost X Y = complex.Re (\tr (G *m Pasym (d * D))).
Proof.
move=> trg [[Gh [Gp trG]] [HR HL]].
pose R := Rg d D.
pose Z := R *m G *m R^T.
pose cut (P : 'M[C]_(D * D)) := ptr ((1%:M *t* P) *m Z *m (1%:M *t* P)).
have Gadj : G^t* = G by move: Gh; rewrite herm_eq => /eqP <-.
have Zh : Z \is hermsymmx.
  rewrite herm_eq; apply/eqP; rewrite /Z !trmxC_mul RgT_adj Rg_adj Gadj.
  by rewrite mulmxA.
have Zadj : Z^t* = Z by move: Zh; rewrite herm_eq => /eqP <-.
have Zp : psdmx Z by have := psd_conj R Gp; rewrite Rg_adj.
have cutE P : P *m P = P -> cut P = ptr (Z *m (1%:M *t* P)).
  move=> PP; rewrite /cut -mulmxA ptr_mulC -mulmxA kron_mulmx mulmx1.
  by rewrite PP.
have cut_herm P : P \is hermsymmx -> cut P \is hermsymmx.
  rewrite [P \is _]herm_eq => /eqP Padj.
  rewrite /cut herm_eq; apply/eqP; rewrite -ptr_adj; congr ptr.
  by rewrite trmxC_mul [(_ *m Z)^t*]trmxC_mul kron_trmxC trmxC1 -Padj Zadj mulmxA.
have cut_psd P : P \is hermsymmx -> psdmx (cut P).
  move=> Ph; apply: ptr_psd.
  have := psd_conj (1%:M *t* P) Zp.
  by move: Ph; rewrite herm_eq kron_trmxC trmxC1 => /eqP <-.
have sumE : cut (Psym D) + cut (Pasym D) = ptr Z.
  rewrite (cutE _ (Psym_idem D)) (cutE _ (Pasym_idem D)).
  by apply: ptr_split; rewrite Psym_eq subrK.
have trZ : \tr Z = 1.
  by rewrite /Z mxtrace_mulC mulmxA RgT_Rg mul1mx.
exists (cut (Psym D)), (cut (Pasym D)); split.
  split.
  - exact: cut_herm (Psym_herm D).
  - exact: cut_psd (Psym_herm D).
  - exact: cut_herm (Pasym_herm D).
  - exact: cut_psd (Pasym_herm D).
  rewrite sumE; split; [split; [|split] | split].
  - by rewrite herm_eq -ptr_adj Zadj.
  - exact: ptr_psd.
  - by rewrite ptr_trace.
  - by rewrite ptraceR_ptr /Z ptr_regroup HR ptr_kron trg scale1r.
  - by rewrite ptraceL_ptl /Z ptl_regroup HL ptr_kron trg scale1r.
rewrite /scost (cutE _ (Psym_idem D)) (cutE _ (Pasym_idem D)) tr_ptr_split.
rewrite -regroup_Pasym; congr complex.Re.
rewrite /Z !mulmxA -[R *m G *m R^T *m R]mulmxA RgT_Rg mulmx1.
by rewrite mxtrace_mulC !mulmxA RgT_Rg mul1mx.
Qed.

(** *** Theorem 4.2 of Müller-Hermes, equation (53) *)
Theorem Ts_split rho sigma :
  is_density rho -> is_density sigma ->
  exists X Y,
    [/\ split_coupling rho sigma X Y,
        Ts rho sigma = (scost X Y)%:E,
        T (rho *t* maxmix) (sigma *t* maxmix) = (scost X Y)%:E
      & forall X' Y', split_coupling rho sigma X' Y' -> scost X Y <= scost X' Y'].
Proof.
move=> [rh [rp rtr]] [sh [sp str]].
have prod : split_coupling rho sigma (rho *t* sigma) 0.
  split; rewrite ?addr0; [exact: kron_herm | exact: psd_kron | exact: herm0
                         | exact: psd0 |].
  split; first split; [exact: kron_herm | split; [exact: psd_kron |] |].
    by rewrite tr_kron rtr str mulr1.
  by rewrite ptraceR_kron ptraceL_kron rtr str !scale1r.
have [G0 HG0 _] := split_coupling_lift prod.
have [tau /set_mem Htau HT] := Tc_attained Pasym (ex_intro _ G0 HG0).
have trm : \tr maxmix = 1 by case: maxmix_density => _ [].
have [X [Y [HXY HXYc]]] := coupling_split trm Htau.
have minXY X' Y' : split_coupling rho sigma X' Y' -> scost X Y <= scost X' Y'.
  move=> /split_coupling_lift [G' HG' <-]; rewrite HXYc -lee_fin -HT.
  by apply: ereal_inf_lbound; exists G'.
have HT' : T (rho *t* maxmix) (sigma *t* maxmix) = (scost X Y)%:E.
  by rewrite /T HT HXYc.
exists X, Y; split=> //.
apply/eqP; rewrite eq_le; apply/andP; split.
  rewrite -HT'; apply: ereal_inf_lbound.
  by exists 2, maxmix; split=> //; exact: maxmix_density.
apply/ereal_infP => _ [D [gamma [[_ [_ trg]] ->]]].
apply/ereal_infP => _ [G HG <-]; rewrite lee_fin.
have [X' [Y' [HXY' <-]]] := coupling_split trg HG.
exact: minXY.
Qed.

(** [Ts(ρ, σ)] is the least cost of a split coupling. *)
Corollary Ts_le_scost rho sigma X Y :
  is_density rho -> is_density sigma -> split_coupling rho sigma X Y ->
  (Ts rho sigma <= (scost X Y)%:E)%E.
Proof.
move=> rd sd HXY; have [X0 [Y0 [_ -> _ min0]]] := Ts_split rd sd.
by rewrite lee_fin; exact: min0.
Qed.

Corollary Ts_attained rho sigma :
  is_density rho -> is_density sigma ->
  exists X Y, split_coupling rho sigma X Y /\ Ts rho sigma = (scost X Y)%:E.
Proof.
by move=> rd sd; have [X [Y [HXY HTs _ _]]] := Ts_split rd sd; exists X, Y.
Qed.

(** The first equality of Theorem 4.2: one qubit of ancilla suffices. *)
Corollary Ts_qubit rho sigma :
  is_density rho -> is_density sigma ->
  Ts rho sigma = T (rho *t* maxmix) (sigma *t* maxmix).
Proof.
by move=> rd sd; have [X [Y [_ -> -> _]]] := Ts_split rd sd.
Qed.

End Split.
