(** * Vectors and projectors

    The scalars, the inner product [<u|v>] of [ℂ^d] and the projectors
    [|v><v|] that the theory of density matrices is built on. The scalars
    [C], the predicates [psdmx] and [is_density] and the cost [T] come
    from the library [QOT]. *)

From QOT Require Import Prelude QuantumStates PSD.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Local Open Scope ring_scope.

(** ** Real numbers inside the complex numbers

    Weights and indices are real numbers, and amplitudes are complex. *)

(** The squared modulus of a complex number, as a real number. *)
Definition nsq (z : C) : R := complex.Re z ^+ 2 + complex.Im z ^+ 2.

Lemma nsqE (z : C) : (nsq z)%:C = z * conjC z.
Proof. by rewrite /nsq add_Re2_Im2 sqr_normc. Qed.

Lemma nsq_ge0 (z : C) : 0 <= nsq z.
Proof. by rewrite /nsq addr_ge0 // sqr_ge0. Qed.

Lemma nsq_eq0 (z : C) : (nsq z == 0) = (z == 0).
Proof.
by rewrite -(inj_eq (@complexI _)) nsqE mulf_eq0 conjC_eq0 orbb.
Qed.

Lemma nsq0 : nsq 0 = 0.
Proof. by apply: complexI; rewrite nsqE mul0r. Qed.

Lemma conjC_real (x : R) : conjC (x%:C) = x%:C.
Proof. exact: conjc_real. Qed.

(** The amplitude of a weight. *)
Definition amp (p : R) : C := (Num.sqrt p)%:C.

Lemma amp_sq (p : R) : 0 <= p -> amp p * amp p = p%:C.
Proof. by move=> p_ge0; rewrite /amp -rmorphM /= -expr2 sqr_sqrtr. Qed.

Lemma amp_conj (p : R) : conjC (amp p) = amp p.
Proof. exact: conjC_real. Qed.

Section Vectors.

Variable d : nat.

Implicit Types (u v w : 'cV[C]_d).

(** ** The inner product [<u|v>], conjugate linear in [u] *)

Definition cdot u v : C := (u^t* *m v) ord0 ord0.

Lemma cdotE u v : cdot u v = \sum_i conjC (u i ord0) * v i ord0.
Proof. by rewrite /cdot mxE; apply: eq_bigr => i _; rewrite !mxE. Qed.

Lemma cdot_mx u v : u^t* *m v = (cdot u v)%:M.
Proof. by rewrite [LHS]mx11_scalar. Qed.

Lemma cdot_conj u v : cdot v u = conjC (cdot u v).
Proof.
rewrite !cdotE rmorph_sum /=; apply: eq_bigr => i _.
by rewrite rmorphM /= conjCK mulrC.
Qed.

Lemma cdot_lin u v w (beta gamma : C) :
  cdot u (beta *: v + gamma *: w) = beta * cdot u v + gamma * cdot u w.
Proof. by rewrite /cdot mulmxDr -!scalemxAr !mxE. Qed.

Lemma cdotZr u v c : cdot u (c *: v) = c * cdot u v.
Proof. by rewrite /cdot -scalemxAr mxE. Qed.

Lemma cdotDr u v w : cdot u (v + w) = cdot u v + cdot u w.
Proof. by rewrite /cdot mulmxDr mxE. Qed.

Lemma cdotZl u v c : cdot (c *: u) v = conjC c * cdot u v.
Proof. by rewrite cdot_conj cdotZr rmorphM /= -cdot_conj. Qed.

Lemma cdotDl u v w : cdot (u + v) w = cdot u w + cdot v w.
Proof. by rewrite cdot_conj cdotDr rmorphD /= -!cdot_conj. Qed.

Lemma cdot0r u : cdot u 0 = 0.
Proof. by rewrite /cdot mulmx0 mxE. Qed.

Lemma cdot0l v : cdot 0 v = 0.
Proof. by rewrite cdot_conj cdot0r conjC0. Qed.

Lemma cdot_eq0 v : cdot v v = 0 -> v = 0.
Proof.
rewrite cdotE => /eqP; rewrite psumr_eq0 => [/allP Hv|i _].
  apply/colP => i; rewrite mxE; have /implyP /(_ isT) := Hv i (mem_index_enum _).
  by rewrite mulrC -normCK expf_eq0 /= normr_eq0 => /eqP.
by rewrite mulrC -normCK exprn_ge0.
Qed.

(** The basis vectors are orthonormal. *)
Lemma cdot_delta (i j : 'I_d) :
  cdot (delta_mx i ord0) (delta_mx j ord0) = (i == j)%:R.
Proof.
rewrite cdotE (bigD1 i) //= big1 ?addr0 => [|k k_ne].
  by rewrite !mxE !eqxx conjC1 mul1r andbT eq_sym.
by rewrite !mxE (negbTE k_ne) conjC0 mul0r.
Qed.

(** ** The projector [|v><v|], of trace [<v|v>] *)

Definition proj v : 'M[C]_d := v *m v^t*.

Lemma tr_proj v : \tr (proj v) = cdot v v.
Proof. by rewrite /proj mxtrace_mulC trace_mx11. Qed.

Lemma projZ c v : proj (c *: v) = (c * conjC c) *: proj v.
Proof. by rewrite /proj trmxC_scale -scalemxAl -scalemxAr scalerA. Qed.

Lemma proj0 : proj 0 = 0.
Proof. by rewrite /proj mul0mx. Qed.

End Vectors.
