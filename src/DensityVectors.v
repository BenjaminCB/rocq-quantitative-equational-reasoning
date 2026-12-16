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

Lemma cdot_ge0 v : 0 <= cdot v v.
Proof.
rewrite cdotE sumr_ge0 // => i _.
by rewrite mulrC -normCK exprn_ge0.
Qed.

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

(** ** The Hilbert–Schmidt inner product [<A, B> = Tr(A^† B)]

    The lift of [<u|v>] to the outer products [u v^†] (see
    [HilbertSchmidt.v]). *)
Definition hs (A B : 'M[C]_d) : C := \tr (A^t* *m B).

Implicit Types (A B : 'M[C]_d).

Lemma hs_conj A B : hs B A = conjC (hs A B).
Proof. by rewrite /hs trace_conjC trmxC_mul trmxCK. Qed.

Lemma hs_lin A B B' (beta gamma : C) :
  hs A (beta *: B + gamma *: B') = beta * hs A B + gamma * hs A B'.
Proof. by rewrite /hs mulmxDr -!scalemxAr mxtraceD !mxtraceZ. Qed.

Lemma hsDr A B B' : hs A (B + B') = hs A B + hs A B'.
Proof. by rewrite /hs mulmxDr mxtraceD. Qed.

Lemma hsDl A A' B : hs (A + A') B = hs A B + hs A' B.
Proof. by rewrite /hs trmxC_add mulmxDl mxtraceD. Qed.

Lemma hs0r A : hs A 0 = 0.
Proof. by rewrite /hs mulmx0 mxtrace0. Qed.

(** [<A, A> = Σ_ij |A_ij|^2]. *)
Lemma hs_eq0 A : hs A A = 0 -> A = 0.
Proof.
have -> : hs A A = \sum_j \sum_i `|A i j| ^+ 2.
  rewrite /hs /mxtrace; apply: eq_bigr => j _; rewrite mxE.
  by apply: eq_bigr => i _; rewrite !mxE normCK mulrC.
have sq_ge0 i j : 0 <= `|A i j| ^+ 2 by exact: exprn_ge0.
move=> /eqP; rewrite psumr_eq0 => [/allP HA | j _]; last exact: sumr_ge0.
apply/matrixP => i j; rewrite mxE.
move: (HA j (mem_index_enum _)) => /implyP /(_ isT) /eqP.
move=> /eqP; rewrite psumr_eq0 // => /allP /(_ i (mem_index_enum _)) /implyP /(_ isT).
by rewrite expf_eq0 /= normr_eq0 => /eqP.
Qed.

(** LIFT: [<u u'^†, v v'^†> = <u|v> conj <u'|v'>]. *)
Lemma hs_outer u u' v v' :
  hs (u *m u'^t*) (v *m v'^t*) = cdot u v * conjC (cdot u' v').
Proof.
rewrite /hs trmxC_mul trmxCK mulmxA -[u' *m _ *m v]mulmxA cdot_mx.
rewrite mul_mx_scalar -scalemxAl mxtraceZ -cdot_conj.
by rewrite mxtrace_mulC trace_mx11.
Qed.

Lemma hs_proj u v : hs (proj u) (proj v) = cdot u v * conjC (cdot u v).
Proof. exact: hs_outer. Qed.

(** [<[u], [u]> = <u|u>^2], so [<[u], [u]> = 1] makes [u] a unit, and
    [<[u], [v]> = |<u|v>|^2], so [<[u], [v]> = 0] makes [u] and [v]
    orthogonal. *)
Lemma unit_of_hs u : hs (proj u) (proj u) = 1 -> cdot u u = 1.
Proof.
have u_real : conjC (cdot u u) = cdot u u by exact/conj_Creal/ger0_real/cdot_ge0.
rewrite hs_proj u_real -expr2 => /eqP.
by rewrite sqrp_eq1 ?cdot_ge0 // => /eqP.
Qed.

Lemma orth_of_hs u v : hs (proj u) (proj v) = 0 -> cdot u v = 0.
Proof. by rewrite hs_proj => /eqP; rewrite mulf_eq0 conjC_eq0 orbb => /eqP. Qed.

Lemma orthonormal_of_hs m (F : 'I_m -> 'cV[C]_d) :
  (forall k l, hs (proj (F k)) (proj (F l)) = (k == l)%:R) ->
  forall k l, cdot (F k) (F l) = (k == l)%:R.
Proof.
move=> H k l; have := H k l.
by case: eqVneq => [<- | _]; [exact: unit_of_hs | exact: orth_of_hs].
Qed.

End Vectors.
