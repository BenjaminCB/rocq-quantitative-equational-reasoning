(** * The Gram dilation

    Two ensembles of vectors with the same Gram matrix are, after padding,
    unitary combinations of each other. This is what makes ENS complete
    for equations of terms ([DensityContextCompleteness.v]). *)

From QOT Require Import Prelude Tensor QuantumStates PSD Cost LayeredGraphs.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Local Open Scope ring_scope.

(** ** Two ensembles with the same Gram matrix

    The linear algebra behind the completeness of ENS. An ensemble of [N] vectors of [ℂ^d] is
    a matrix [X] with [N] rows, and the matrix it mixes to is the
    transpose of [X^t* *m X]. If two ensembles mix to the same matrix
    then, after padding both with [N] zero vectors, one is a unitary
    combination of the other [9].

    The padding makes room for the unitary: the map [K] sending the
    vectors of [X] to those of [Y] is only a partial isometry, and
    [[K, 1 - K K^t*], [1 - K^t* K, K^t*]] is a unitary that extends it. *)
Section GramDilation.

Variables N d : nat.

(** The case of a diagonal Gram matrix. The inverse of [0] is [0], so
    [sp^-1] is the pseudoinverse of the diagonal. *)
Lemma partial_isometry_diag (X Y : 'M[C]_(N, d)) (sp : 'rV[C]_d) :
  X^t* *m X = diag_mx sp -> Y^t* *m Y = diag_mx sp ->
  exists K : 'M[C]_N,
    [/\ K *m X = Y, K^t* *m Y = X & K *m K^t* *m K = K].
Proof.
move=> HX HY.
pose spV : 'rV[C]_d := \row_i (sp ord0 i)^-1.
have sp_sum (Z : 'M[C]_(N, d)) i :
    Z^t* *m Z = diag_mx sp -> sp ord0 i = \sum_k conjC (Z k i) * Z k i.
  move=> /matrixP /(_ i i); rewrite !mxE eqxx mulr1n => <-.
  by apply: eq_bigr => k _; rewrite !mxE.
have sp_real i : conjC (sp ord0 i) = sp ord0 i.
  rewrite (sp_sum X) // rmorph_sum /=; apply: eq_bigr => k _.
  by rewrite rmorphM /= conjCK mulrC.
have spV_herm : (diag_mx spV)^t* = diag_mx spV.
  rewrite tr_diag_mx map_diag_mx; congr diag_mx; apply/rowP => i.
  by rewrite !mxE fmorphV; congr (_^-1); exact: sp_real.
have col0 (Z : 'M[C]_(N, d)) k i :
    Z^t* *m Z = diag_mx sp -> sp ord0 i = 0 -> Z k i = 0.
  move=> HZ /eqP; rewrite (sp_sum Z) // psumr_eq0 => [/allP /(_ k)|j _].
    rewrite mem_index_enum => /(_ isT); rewrite mulf_eq0 conjC_eq0 orbb.
    by move/eqP.
  by rewrite mulrC -normCK exprn_ge0.
have absorb (Z : 'M[C]_(N, d)) :
    Z^t* *m Z = diag_mx sp -> Z *m diag_mx spV *m diag_mx sp = Z.
  move=> HZ; rewrite -mulmxA mulmx_diag mul_mx_diag; apply/matrixP => k i.
  rewrite !mxE; have [sp0|sp_neq0] := eqVneq (sp ord0 i) 0.
    by rewrite (col0 Z) // mul0r.
  by rewrite mulVf // mulr1.
have spVK p (Z : 'M[C]_(p, d)) :
    Z *m diag_mx spV *m diag_mx sp *m diag_mx spV = Z *m diag_mx spV.
  rewrite -!mulmxA !mulmx_diag; congr (_ *m diag_mx _); apply/rowP => i.
  rewrite !mxE; have [->|sp_neq0] := eqVneq (sp ord0 i) 0.
    by rewrite invr0 !mul0r.
  by rewrite mulrA mulVf // mul1r.
have HXl p (Z : 'M[C]_(p, d)) : Z *m X^t* *m X = Z *m diag_mx sp.
  by rewrite -mulmxA HX.
have HYl p (Z : 'M[C]_(p, d)) : Z *m Y^t* *m Y = Z *m diag_mx sp.
  by rewrite -mulmxA HY.
exists (Y *m diag_mx spV *m X^t*); split.
- by rewrite HXl absorb.
- by rewrite !trmxC_mul trmxCK spV_herm !mulmxA HYl absorb.
- by rewrite !trmxC_mul trmxCK spV_herm !mulmxA HXl HYl !spVK.
Qed.

(** The general case, by diagonalising the Gram matrix. *)
Lemma partial_isometry (X Y : 'M[C]_(N, d)) :
  X^t* *m X = Y^t* *m Y ->
  exists K : 'M[C]_N,
    [/\ K *m X = Y, K^t* *m Y = X & K *m K^t* *m K = K].
Proof.
move=> HXY; pose G := X^t* *m X.
have G_herm : G \is hermsymmx by rewrite herm_eq /G trmxC_mul trmxCK.
pose P := spectralmx G; pose sp := spectral_diag G.
have PPt : P *m P^t* = 1%:M by apply/unitarymxP; exact: spectral_unitarymx.
have PtP : P^t* *m P = 1%:M.
  by apply: unitary_trmxCV; exact: spectral_unitarymx.
have HG : G = P^t* *m diag_mx sp *m P by exact: spectral_decomp.
have diagE (Z : 'M[C]_(N, d)) :
    Z^t* *m Z = G -> (Z *m P^t*)^t* *m (Z *m P^t*) = diag_mx sp.
  move=> HZ; rewrite trmxC_mul trmxCK mulmxA -[P *m _ *m Z]mulmxA HZ HG.
  by rewrite !mulmxA PPt mul1mx -mulmxA PPt mulmx1.
have [K [HK HKt HKK]] :=
  partial_isometry_diag (diagE X (erefl _)) (diagE Y (esym HXY)).
exists K; split=> //.
- by rewrite -[X]mulmx1 -PtP [X *m _]mulmxA mulmxA HK -mulmxA PtP mulmx1.
- by rewrite -[Y]mulmx1 -PtP [Y *m _]mulmxA mulmxA HKt -mulmxA PtP mulmx1.
Qed.

(** The unitary that extends a partial isometry. *)
Lemma partial_isometry_unitary (K : 'M[C]_N) :
  K *m K^t* *m K = K ->
  block_mx K (1%:M - K *m K^t*) (1%:M - K^t* *m K) (K^t*) \is unitarymx.
Proof.
move=> HK.
have HKt : K^t* *m K *m K^t* = K^t*.
  by have := congr1 (fun Z => Z^t*) HK; rewrite !trmxC_mul trmxCK mulmxA.
have herm1 : (1%:M - K *m K^t*)^t* = 1%:M - K *m K^t*.
  by rewrite trmxC_sub trmxC1 trmxC_mul trmxCK.
have herm2 : (1%:M - K^t* *m K)^t* = 1%:M - K^t* *m K.
  by rewrite trmxC_sub trmxC1 trmxC_mul trmxCK.
apply/unitarymxP.
rewrite tr_block_mx map_block_mx herm1 herm2 trmxCK mulmx_block.
rewrite [in RHS](@scalar_mx_block _ N N); congr block_mx.
- rewrite mulmxBl mul1mx mulmxBr mulmx1 mulmxA HK.
  by rewrite subrr subr0 addrC subrK.
- by rewrite mulmxBr mulmx1 mulmxBl mul1mx mulmxA HK !subrr addr0.
- by rewrite mulmxBl mul1mx mulmxBr mulmx1 mulmxA HKt !subrr addr0.
- rewrite mulmxBl mul1mx mulmxBr mulmx1 mulmxA HKt.
  by rewrite subrr subr0 subrK.
Qed.

Theorem gram_dilation (X Y : 'M[C]_(N, d)) :
  X^t* *m X = Y^t* *m Y ->
  exists2 U : 'M[C]_(N + N),
    U \is unitarymx & U *m col_mx X 0 = col_mx Y 0.
Proof.
move=> /partial_isometry [K [HK HKt HKK]].
exists (block_mx K (1%:M - K *m K^t*) (1%:M - K^t* *m K) (K^t*)).
  exact: partial_isometry_unitary.
rewrite mul_block_col !mulmx0 !addr0 HK; congr col_mx.
by rewrite mulmxBl mul1mx -mulmxA HK HKt subrr.
Qed.

End GramDilation.
