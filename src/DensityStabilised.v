(** * The stabilised cost

    Section 9.9 of the notes. One more axiom, COH⁻, which reads the layer
    of COH through [P_sym] instead of [P_asym], makes the rules sound and
    complete for the stabilised cost [Ts] (Theorem 6). We work with the
    split couplings of (53), [StabilisedCost.Ts_split]: the layers of [X]
    are charged by [P_asym] and built by DIRAC and COH, those of [Y] are
    charged by [P_sym] and built by COH⁻. *)

From QOT Require Import Prelude Tensor QuantumStates PSD SymAsym Cost.
From QOT Require Import QuantumOptimalTransport LayeredGraphs GraphOperations.
From QOT Require Import GraphCost GraphOptimality.
From mathcomp Require Import boolp.
From mathcomp.algebra_tactics Require Import ring lra.
From Template Require Import DensityTerms DensityEquality DensityDeduction.
From Template Require Import DensitySoundness DensityCompleteness StabilisedCost.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Local Open Scope ring_scope.

Section Stabilised.

Variable d : nat.

Implicit Types (a b : ket d) (s t : term d) (e p : R).

(** ** The rule COH⁻

    The index [ε⁻ = 1/2 (1 + Σ_k s_k |<f_k|g_k>|^2 + Σ_(k≠l) √(s_k s_l) ω_kl)]
    is [Tr(P_sym |φ><φ|)] for the layer [φ] of (48). *)
Definition cohm_index (n : nat) (w : 'I_n -> R) (f g : 'I_n -> ket d) : R :=
  2^-1 * (1 + \sum_k w k * nsq (kdot (f k) (g k)) +
          \sum_k \sum_(l | l != k)
            Num.sqrt (w k * w l) * complex.Re (mirror f g k l)).

(** If [ε] is the index COH gives with the exact DIRAC indices as
    premises, then [ε⁻ = 1 - ε]. *)
Lemma cohm_indexE n (w : 'I_n -> R) (f g : 'I_n -> ket d) :
  \sum_k w k = 1 ->
  cohm_index w f g = 1 - coh_index w (fun k => dirac_index (f k) (g k)) f g.
Proof.
move=> w_sum; rewrite /cohm_index /coh_index /dirac_index.
have E k : w k * (2^-1 * (1 - nsq (kdot (f k) (g k)))) =
           2^-1 * w k - 2^-1 * (w k * nsq (kdot (f k) (g k))) by ring.
rewrite (eq_bigr _ (fun k _ => E k)) sumrB -!mulr_sumr w_sum.
have key (A B : R) : 2^-1 * (1 + A + B) = 1 - ((2^-1 * 1 - 2^-1 * A) - 2^-1 * B).
  by field.
exact: key.
Qed.

(** ⊢±: DIRAC, MIX, COH, COH⁻, LA and MAX. *)
Inductive qeqs : R -> term d -> term d -> Prop :=
| qs_dirac a b :
    kunit a -> kunit b ->
    qeqs (dirac_index a b) (TKet a) (TKet b)
| qs_mix p e e' s t s' t' :
    0 <= p <= 1 -> qeqs e s t -> qeqs e' s' t' ->
    qeqs (p * e + (1 - p) * e') (tmix p s s') (tmix p t t')
| qs_coh n (f g : 'I_n -> ket d) (w e : 'I_n -> R) :
    (forall k, qeqs (e k) (TKet (f k)) (TKet (g k))) ->
    orthonormal f -> orthonormal g ->
    (forall k, 0 < w k) -> \sum_k w k = 1 ->
    qeqs (coh_index w e f g)
      (tsum (fun k => KScale (amp (w k)) (f k)))
      (tsum (fun k => KScale (amp (w k)) (g k)))
| qs_cohm n (f g : 'I_n -> ket d) (w : 'I_n -> R) :
    orthonormal f -> orthonormal g ->
    (forall k, 0 < w k) -> \sum_k w k = 1 ->
    qeqs (cohm_index w f g)
      (tsum (fun k => KScale (amp (w k)) (f k)))
      (tsum (fun k => KScale (amp (w k)) (g k)))
| qs_la e s s' t t' : laeq s s' -> qeqs e s' t' -> laeq t' t -> qeqs e s t
| qs_max e e' s t : qeqs e s t -> e <= e' -> qeqs e' s t.

(** Every derivation of ⊢ is one of ⊢±. *)
Lemma qeq_qeqs e s t : qeq e s t -> qeqs e s t.
Proof.
elim=> {e s t}.
- exact: qs_dirac.
- by move=> *; exact: qs_mix.
- by move=> *; exact: qs_coh.
- by move=> *; apply: qs_la; eauto.
- by move=> *; apply: qs_max; eauto.
Qed.

Lemma qs_eq e e' s t : qeqs e s t -> e = e' -> qeqs e' s t.
Proof. by move=> Hq <-. Qed.

(** ** Lemma 9 (Pure states)

    A split coupling of [|a><a|] and [|b><b|] is [(μ Π, (1 - μ) Π)] for the
    one coupling [Π = |a ⊗ b><a ⊗ b|]; its cost [μ c + (1 - μ)(1 - c)] is
    at least [c = 1/2 (1 - |<a|b>|^2)], since [c <= 1/2]. *)
Section PureStates.

Implicit Types (u v : 'cV[C]_d).

Lemma psd_part_zero (n k : nat) (M N : 'M[C]_n) (W : 'M[C]_(k, n)) :
  psdmx M -> M \is hermsymmx -> psdmx N ->
  \tr (W *m (M + N) *m W^t*) = 0 -> W *m M = 0.
Proof.
move=> Mp Mh Np H0; apply: psd_quad_zero_mx => //.
have h1 := mxtrace_psd_ge0 (psd_conj W Mp).
have h2 := mxtrace_psd_ge0 (psd_conj W Np).
move: H0; rewrite mulmxDr mulmxDl mxtraceD => /eqP.
by rewrite paddr_eq0 // => /andP[/eqP -> _].
Qed.

Lemma proj_idem u : (u^t* *m u) ord0 ord0 = 1 -> proj u *m proj u = proj u.
Proof.
move=> u_unit; rewrite /proj mulmxA -[u *m _ *m u]mulmxA.
by rewrite [u^t* *m u]mx11_scalar u_unit mulmx1.
Qed.

Lemma kron_proj_linterp u v : proj u *t* proj v = linterp (edge u v).
Proof.
apply/matrixP => p q; case/mxvec_indexP: p => i j; case/mxvec_indexP: q => i' j'.
rewrite kronmxE linterpE /proj /edge !mxE !big_ord1 !mxE rmorphM /=.
by ring.
Qed.

Lemma linterp_rank1 (L : 'M[C]_d) (M : 'M[C]_(d * d)) :
  linterp L *m M *m linterp L =
  ((lket L)^t* *m M *m lket L) ord0 ord0 *: linterp L.
Proof.
rewrite /linterp !mulmxA -[_ *m M *m lket L]mulmxA -[_ *m (M *m _)]mulmxA.
rewrite [(lket L)^t* *m (M *m lket L)]mx11_scalar mulmxA.
by rewrite mul_mx_scalar -scalemxAl.
Qed.

Lemma ge0_real (z : C) : 0 <= z -> z = (complex.Re z)%:C.
Proof. by case: z => x y; rewrite lecE /= => /andP[/eqP -> _]. Qed.

(** The support of a split coupling of two pure states. *)
Lemma split_pure_support a b X Y :
  kunit a -> kunit b ->
  split_coupling (tden (TKet a)) (tden (TKet b)) X Y ->
  X = ((lket (edge (kden a) (kden b)))^t* *m X *m
         lket (edge (kden a) (kden b))) ord0 ord0 *:
        linterp (edge (kden a) (kden b)).
Proof.
move=> a_unit b_unit [Xh Xp Yh Yp [_ [HR HL]]].
pose u := kden a; pose v := kden b.
have u1 : (u^t* *m u) ord0 ord0 = 1 by exact: a_unit.
have v1 : (v^t* *m v) ord0 ord0 = 1 by exact: b_unit.
have Xadj : X^t* = X by move: Xh; rewrite herm_eq => /eqP <-.
have Padj w : (proj w)^t* = proj w by rewrite /proj trmxC_mul trmxCK.
have Wadj (A : 'M[C]_d) : A^t* = A -> (1%:M - A)^t* = 1%:M - A.
  by move=> HA; rewrite trmxC_sub trmxC1 HA.
have left : X = (proj u *t* 1%:M) *m X.
  have: ((1%:M - proj u) *t* 1%:M) *m X = 0.
    apply: psd_part_zero (Xp) Xh Yp _.
    rewrite -ptraceR_trace ptraceR_kron1_conj HR /= -/u.
    by rewrite mulmxBl mul1mx proj_idem // subrr mul0mx mxtrace0.
  rewrite kronBl kron1mx mulmxBl mul1mx => /eqP.
  by rewrite subr_eq0 => /eqP {1}->.
have right : X = (1%:M *t* proj v) *m X.
  have: (1%:M *t* (1%:M - proj v)) *m X = 0.
    apply: psd_part_zero (Xp) Xh Yp _.
    rewrite -ptraceL_trace ptraceL_kron1R_conj HL /= -/v.
    by rewrite mulmxBl mul1mx proj_idem // subrr mul0mx mxtrace0.
  rewrite kronDr kronNr kron1mx mulmxBl mul1mx => /eqP.
  by rewrite subr_eq0 => /eqP {1}->.
have Pi : X = linterp (edge u v) *m X.
  by rewrite -kron_proj_linterp -[proj u]mulmx1 -[proj v]mul1mx -kron_mulmx
     -mulmxA -right -left.
have Pi' : X = X *m linterp (edge u v).
  have := congr1 (fun Z => Z^t*) Pi.
  by rewrite trmxC_mul Xadj /linterp trmxC_mul trmxCK.
by rewrite -linterp_rank1 -/u -/v -Pi -Pi'.
Qed.

Lemma split_pure a b X Y :
  kunit a -> kunit b ->
  split_coupling (tden (TKet a)) (tden (TKet b)) X Y ->
  dirac_index a b <= scost X Y.
Proof.
move=> a_unit b_unit HXY.
have [Xh Xp Yh Yp [[_ [_ trXY]] [HR HL]]] := HXY.
have HYX : split_coupling (tden (TKet a)) (tden (TKet b)) Y X.
  by case: HXY => *; split=> //; rewrite addrC.
pose L := edge (kden a) (kden b); pose phi := lket L.
have HX := split_pure_support a_unit b_unit HXY.
have HY := split_pure_support a_unit b_unit HYX.
rewrite -/L -/phi in HX HY.
set mX := (phi^t* *m X *m phi) ord0 ord0 in HX.
set mY := (phi^t* *m Y *m phi) ord0 ord0 in HY.
have mY_ge0 : 0 <= mY.
  by have := Yp (phi^t*); rewrite trmxCK.
have HL1 : QCouplings (tden (TKet a)) (tden (TKet b)) (linterp L).
  have := transports_coupling (edge_transports a_unit b_unit).
  by rewrite ginterp_atom.
have trL : \tr (linterp L) = 1 by case: HL1 => -[_ []].
have cL := tr_pure_coupling a_unit HL1.
have cL' : \tr (linterp L *m Psym d) = 1 - (dirac_index a b)%:C.
  by rewrite Psym_eq mulmxBr mulmx1 linearB /= trL cL.
have mXY : mX = 1 - mY.
  move: trXY; rewrite {1}HX {1}HY -scalerDl mxtraceZ trL mulr1.
  by move=> <-; rewrite addrK.
rewrite /scost HX HY -!scalemxAl !mxtraceZ cL cL' mXY (ge0_real mY_ge0).
set r := complex.Re mY.
have r_ge0 : 0 <= r by rewrite -lecR -ge0_real.
have -> : (1 - r%:C) * (dirac_index a b)%:C + r%:C * (1 - (dirac_index a b)%:C) =
          (dirac_index a b + r * nsq (kdot a b))%:C.
  rewrite -(rmorph1 (real_complex R)) -!rmorphB -!rmorphM -rmorphD; congr (_%:C).
  rewrite /dirac_index; move: (nsq _) => x.
  have key (r0 x0 : R) : (1 - r0) * (2^-1 * (1 - x0)) + r0 * (1 - 2^-1 * (1 - x0)) =
    2^-1 * (1 - x0) + r0 * x0 by field.
  exact: key.
by rewrite Re_real lerDl mulr_ge0 // nsq_ge0.
Qed.

Lemma split_coupling_edge a b :
  kunit a -> kunit b ->
  split_coupling (tden (TKet a)) (tden (TKet b))
    (linterp (edge (kden a) (kden b))) 0.
Proof.
move=> a_unit b_unit; split; rewrite ?addr0;
  [exact: linterp_herm | exact: linterp_psd | exact: herm0 | exact: psd0 |].
by have := transports_coupling (edge_transports a_unit b_unit); rewrite ginterp_atom.
Qed.

Lemma scost_edge a b :
  kunit a -> kunit b ->
  scost (linterp (edge (kden a) (kden b))) 0 = dirac_index a b.
Proof.
move=> a_unit b_unit; have [_ _ _ _ H] := split_coupling_edge a_unit b_unit.
rewrite addr0 in H.
by rewrite /scost mul0mx mxtrace0 addr0 (tr_pure_coupling a_unit H).
Qed.

Theorem Ts_pure a b :
  kunit a -> kunit b ->
  Ts (tden (TKet a)) (tden (TKet b)) = (dirac_index a b)%:E /\
  T (tden (TKet a)) (tden (TKet b)) = (dirac_index a b)%:E.
Proof.
move=> a_unit b_unit.
have ad := state_term_density (kunit_state a_unit).
have bd := state_term_density (kunit_state b_unit).
split.
  have [X [Y [HXY HTs]]] := Ts_attained ad bd.
  apply/eqP; rewrite eq_le; apply/andP; split.
    by have := Ts_le_scost ad bd (split_coupling_edge a_unit b_unit); rewrite scost_edge.
  by rewrite HTs lee_fin; exact: split_pure HXY.
apply/eqP; rewrite eq_le; apply/andP; split.
  apply: ereal_inf_lbound; exists (linterp (edge (kden a) (kden b))).
    by have [_ _ _ _] := split_coupling_edge a_unit b_unit; rewrite addr0.
  by rewrite -(scost_edge a_unit b_unit) /scost mul0mx mxtrace0 addr0.
apply/ereal_infP => _ [tau Htau <-].
by rewrite (tr_pure_coupling a_unit Htau).
Qed.

End PureStates.

(** ** The layers of DIRAC, COH and COH⁻ as split couplings *)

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

Variables (n : nat) (f g : 'I_n -> ket d) (w : 'I_n -> R).
Hypotheses (f_orth : orthonormal f) (g_orth : orthonormal g).
Hypotheses (w_gt0 : forall k, 0 < w k) (w_sum : \sum_k w k = 1).

Let lhs := tsum (fun k => KScale (amp (w k)) (f k)).
Let rhs := tsum (fun k => KScale (amp (w k)) (g k)).

Lemma coh_layer_coupling :
  QCouplings (tden lhs) (tden rhs) (linterp (coh_layer f g w)).
Proof.
rewrite -ginterp_atom; apply: transports_coupling; split.
- by rewrite /is_lgraph gmass_atom coh_layer_mass.
- by rewrite margL_mx big_seq1 coh_layer_margL.
- by rewrite margR_mx big_seq1 coh_layer_margR.
Qed.

Lemma split_coh : split_coupling (tden lhs) (tden rhs) (linterp (coh_layer f g w)) 0.
Proof.
split; rewrite ?addr0; [exact: linterp_herm | exact: linterp_psd | exact: herm0
                       | exact: psd0 | exact: coh_layer_coupling].
Qed.

Lemma split_cohm : split_coupling (tden lhs) (tden rhs) 0 (linterp (coh_layer f g w)).
Proof.
split; rewrite ?add0r; [exact: herm0 | exact: psd0 | exact: linterp_herm
                       | exact: linterp_psd | exact: coh_layer_coupling].
Qed.

Lemma scost_coh :
  scost (linterp (coh_layer f g w)) 0 =
  coh_index w (fun k => dirac_index (f k) (g k)) f g.
Proof. by rewrite /scost mul0mx mxtrace0 addr0 coh_layer_cost. Qed.

Lemma coh_layer_sym_cost :
  complex.Re (\tr (linterp (coh_layer f g w) *m Psym d)) = cohm_index w f g.
Proof.
rewrite Psym_eq mulmxBr mulmx1 linearB /= -lmass_tr coh_layer_mass //.
by rewrite Re_B coh_layer_cost // cohm_indexE.
Qed.

Lemma scost_cohm : scost 0 (linterp (coh_layer f g w)) = cohm_index w f g.
Proof. by rewrite /scost mul0mx mxtrace0 add0r coh_layer_sym_cost. Qed.

End Layers.

(** ** Soundness *)

Lemma split_mix p (rho sigma rho' sigma' : 'M[C]_d) X Y X' Y' :
  0 <= p <= 1 ->
  split_coupling rho sigma X Y -> split_coupling rho' sigma' X' Y' ->
  split_coupling (p%:C *: rho + (1 - p%:C) *: rho')
                 (p%:C *: sigma + (1 - p%:C) *: sigma')
                 (p%:C *: X + (1 - p%:C) *: X') (p%:C *: Y + (1 - p%:C) *: Y').
Proof.
case/andP=> p_ge0 p_le1 [Xh Xp Yh Yp [HXY [HR HL]]] [Xh' Xp' Yh' Yp' [HXY' [HR' HL']]].
have pC_ge0 : 0 <= p%:C :> C by rewrite ler0c.
have qC_ge0 : 0 <= 1 - p%:C :> C.
  by rewrite -(rmorph1 (real_complex R)) -rmorphB ler0c subr_ge0.
have pr : conjC p%:C = p%:C by exact: conjC_real.
have qr : conjC (1 - p%:C) = 1 - p%:C by rewrite -(rmorph1 (real_complex R)) -rmorphB conjC_real.
have E : p%:C *: X + (1 - p%:C) *: X' + (p%:C *: Y + (1 - p%:C) *: Y') =
         p%:C *: (X + Y) + (1 - p%:C) *: (X' + Y').
  by rewrite !scalerDr addrACA.
split.
- by apply: hermD; apply: herm_scale_real.
- by apply: psdD; apply: psd_scale.
- by apply: hermD; apply: herm_scale_real.
- by apply: psdD; apply: psd_scale.
rewrite E; split; first by apply: density_convex => //; rewrite addrC subrK.
by rewrite ptraceRD ptraceLD !ptraceR_scale !ptraceL_scale HR HL HR' HL'.
Qed.

Lemma scost_mix p (X Y X' Y' : 'M[C]_(d * d)) :
  scost (p%:C *: X + (1 - p%:C) *: X') (p%:C *: Y + (1 - p%:C) *: Y') =
  p * scost X Y + (1 - p) * scost X' Y'.
Proof.
rewrite /scost !mulmxDl -!scalemxAl !mxtraceD !mxtraceZ.
rewrite -(rmorph1 (real_complex R)) -rmorphB !Re_D !Re_scale /=.
by ring.
Qed.

(** The stronger statement (∗) of the proof of Theorem 6. *)
Theorem qeqs_sound e s t :
  qeqs e s t ->
  exists X Y, split_coupling (tden s) (tden t) X Y /\ scost X Y <= e.
Proof.
elim=> {e s t}.
- move=> a b a_unit b_unit; exists (linterp (edge (kden a) (kden b))), 0.
  by split; [exact: split_coupling_edge | rewrite scost_edge].
- move=> p e e' s t s' t' p01 _ [X [Y [HXY le]]] _ [X' [Y' [HXY' le']]].
  have /andP[p_ge0 p_le1] := p01.
  exists (p%:C *: X + (1 - p%:C) *: X'), (p%:C *: Y + (1 - p%:C) *: Y').
  rewrite !tden_mix //; split; first exact: split_mix.
  by rewrite scost_mix lerD // ler_wpM2l // subr_ge0.
- move=> n f g w e _ IH f_orth g_orth w_gt0 w_sum.
  exists (linterp (coh_layer f g w)), 0; split; first exact: split_coh.
  rewrite scost_coh //; apply: coh_index_le => k; first exact: ltW.
  have [X [Y [HXY le]]] := IH k.
  have f_unit : kunit (f k) by rewrite /kunit f_orth eqxx.
  have g_unit : kunit (g k) by rewrite /kunit g_orth eqxx.
  exact: le_trans (split_pure f_unit g_unit HXY) le.
- move=> n f g w f_orth g_orth w_gt0 w_sum.
  exists 0, (linterp (coh_layer f g w)); split; first exact: split_cohm.
  by rewrite scost_cohm.
- move=> e s s' t t' /laeq_sound -> _ [X [Y [HXY le]]] /laeq_sound <-.
  by exists X, Y.
- move=> e e' s t _ [X [Y [HXY le]]] le_e.
  by exists X, Y; split=> //; exact: le_trans le le_e.
Qed.

Corollary qeqs_density e s t :
  qeqs e s t -> is_density (tden s) /\ is_density (tden t).
Proof. by case/qeqs_sound => X [Y [[_ _ _ _ H] _]]; exact: coupling_marg_density H. Qed.

Corollary qeqs_state e s t : qeqs e s t -> state_term s /\ state_term t.
Proof.
case/qeqs_density => -[_ [_ Hs]] [_ [_ Ht]].
by rewrite /state_term !tmass_tr Hs Ht.
Qed.

Corollary qeqs_Ts e s t : qeqs e s t -> (Ts (tden s) (tden t) <= e%:E)%E.
Proof.
move=> Hq; have [sd td] := qeqs_density Hq.
have [X [Y [HXY le]]] := qeqs_sound Hq.
by apply: le_trans (Ts_le_scost sd td HXY) _; rewrite lee_fin.
Qed.

(** ** Lemma 10 (Finite mixtures)

    [Σ_j p_j u_j] is the term [p_1 u_1 + (p_2 u_2 + ... + [0])]. Any
    relation closed under MIX and LA is closed under finite mixtures. *)
Definition wsum (I : Type) (r : seq I) (p : I -> R) (u : I -> term d) : term d :=
  foldr (fun j acc => TAdd (tscale (p j) (u j)) acc) (TKet KZero) r.

Lemma tden_wsum (I : eqType) (r : seq I) (p : I -> R) (u : I -> term d) :
  (forall j, j \in r -> 0 <= p j) ->
  tden (wsum r p u) = \sum_(j <- r) (p j)%:C *: tden (u j).
Proof.
elim: r => [|j r IH] p_ge0 /=; first by rewrite big_nil proj0.
rewrite big_cons tden_scale ?p_ge0 ?mem_head // IH // => i ir.
by apply: p_ge0; rewrite inE ir orbT.
Qed.

Section FiniteMix.

Variable Q : R -> term d -> term d -> Prop.
Hypothesis Qmix : forall p e e' s t s' t',
  0 <= p <= 1 -> Q e s t -> Q e' s' t' ->
  Q (p * e + (1 - p) * e') (tmix p s s') (tmix p t t').
Hypothesis Qla : forall e s s' t t', laeq s s' -> Q e s' t' -> laeq t' t -> Q e s t.

Lemma finite_mix (I : eqType) (r : seq I) (p e : I -> R) (u v : I -> term d) :
  (forall j, j \in r -> 0 < p j) -> \sum_(j <- r) p j = 1 ->
  (forall j, j \in r -> Q (e j) (u j) (v j)) ->
  Q (\sum_(j <- r) p j * e j) (wsum r p u) (wsum r p v).
Proof.
elim: r p => [|j r IH] p p_gt0 p_sum Hq.
  by move: p_sum; rewrite big_nil => /eqP; rewrite eq_sym oner_eq0.
have pj_gt0 : 0 < p j by apply: p_gt0; exact: mem_head.
have pr_gt0 i : i \in r -> 0 < p i by move=> ir; apply: p_gt0; rewrite inE ir orbT.
move: p_sum; rewrite big_cons => p_sum.
have [r0|r_ne] := eqVneq r [::].
  move: p_sum Hq; rewrite r0 big_nil addr0 => pj1 Hq.
  rewrite big_cons big_nil addr0 pj1 mul1r.
  apply: Qla (Hq j (mem_head _ _)) _; apply: laeq_complete;
    by rewrite /= tden_scale ?pj1 ?ler01 // /= ?proj0 addr0 scale1r.
pose q := 1 - p j.
have q_gt0 : 0 < q.
  rewrite /q -p_sum addrC addKr.
  have [i ir] : exists i, i \in r.
    by case E: r r_ne => [|i r'] // _; exists i; rewrite mem_head.
  have pr_ge0 k : k \in r -> 0 <= p k by move=> /pr_gt0 /ltW.
  rewrite lt_neqAle eq_sym (big_seq_cond predT) /= psumr_eq0 /=; last first.
    by move=> k /andP[kr _]; exact: pr_ge0.
  rewrite sumr_ge0 ?andbT; last by move=> k /andP[kr _]; exact: pr_ge0.
  apply/allPn; exists i => //; rewrite ir /= gt_eqF //; exact: pr_gt0.
pose p' i := p i / q.
have p'_gt0 i : i \in r -> 0 < p' i.
  by move=> ir; apply: divr_gt0 (pr_gt0 i ir) q_gt0.
have p'_sum : \sum_(i <- r) p' i = 1.
  have Er : \sum_(i <- r) p i = q by rewrite /q -p_sum addrC addKr.
  by rewrite /p' -big_distrl /= Er divff // gt_eqF.
have Hqr i : i \in r -> Q (e i) (u i) (v i).
  by move=> ir; apply: Hq; rewrite inE ir orbT.
have Hr := IH p' p'_gt0 p'_sum Hqr.
have p01 : 0 <= p j <= 1 by rewrite ltW //= -subr_ge0 ltW.
have Hm := Qmix p01 (Hq j (mem_head _ _)) Hr.
have qq i : q * p' i = p i by rewrite /p' mulrCA divff ?mulr1 // gt_eqF.
have Hu (w : I -> term d) :
    laeq (wsum (j :: r) p w) (tmix (p j) (w j) (wsum r p' w)).
  apply: laeq_complete; rewrite tden_mix // /= tden_scale ?ltW //; congr (_ + _).
  rewrite !tden_wsum => [|i ir|i ir]; last by exact: ltW (pr_gt0 i ir).
    rewrite scaler_sumr; apply: eq_big_seq => i _.
    rewrite scalerA -(rmorph1 (real_complex R)) -rmorphB -rmorphM /=.
    by rewrite -/q qq.
  exact: ltW (p'_gt0 i ir).
apply: Qla (Hu u) _ (la_sym (Hu v)).
suff -> : \sum_(i <- j :: r) p i * e i =
          p j * e j + (1 - p j) * \sum_(i <- r) p' i * e i by [].
rewrite big_cons -/q mulr_sumr; congr (_ + _).
by apply: eq_big_seq => i _; rewrite mulrA qq.
Qed.

End FiniteMix.

Corollary qeqs_finite_mix (I : eqType) (r : seq I) (p e : I -> R) (u v : I -> term d) :
  (forall j, j \in r -> 0 < p j) -> \sum_(j <- r) p j = 1 ->
  (forall j, j \in r -> qeqs (e j) (u j) (v j)) ->
  qeqs (\sum_(j <- r) p j * e j) (wsum r p u) (wsum r p v).
Proof. exact: (@finite_mix qeqs (@qs_mix) (@qs_la)). Qed.

(** ** Completeness *)

(** Step 3 for a layer of [Y]: COH⁻ derives it directly. The proof is that
    of [layer_derivable], with COH⁻ in place of DIRAC and COH. *)
Lemma layer_derivable_cohm (L : 'M[C]_d) :
  L != 0 ->
  exists (s t : term d) (e m : R),
    [/\ 0 < m, qeqs e s t, L *m L^t* = m%:C *: tden s,
        (L^t* *m L)^T = m%:C *: tden t
      & complex.Re (\tr (linterp L *m Psym d)) = m * e].
Proof.
move=> L_neq0.
have [n [F [G [sv [F_orth G_orth sv_gt0 LE]]]]] := schmidt_decomp L.
pose m := \sum_k sv k.
have m_gt0 : 0 < m.
  have [n0|n_gt0] := posnP n.
    move: L_neq0; rewrite LE big1 ?eqxx // => k _.
    by have := ltn_ord k; rewrite [X in (_ < X)%N]n0.
  rewrite lt_neqAle eq_sym sumr_ge0 ?andbT => [|k _]; last exact: ltW.
  rewrite psumr_neq0 => [|k _]; last exact: ltW.
  by apply/hasP; exists (Ordinal n_gt0); rewrite ?mem_index_enum ?sv_gt0.
pose w k := sv k / m.
have w_gt0 k : 0 < w k by rewrite divr_gt0.
have w_sum : \sum_k w k = 1 by rewrite -mulr_suml divff // gt_eqF.
pose f k := kvec (F k); pose g k := kvec (G k).
have f_orth : orthonormal f.
  by move=> k l; rewrite /kdot !kden_kvec; exact: F_orth.
have g_orth : orthonormal g.
  by move=> k l; rewrite /kdot !kden_kvec; exact: G_orth.
pose c : C := (Num.sqrt m)%:C.
have LE' : L = c *: coh_layer f g w.
  rewrite LE /coh_layer scaler_sumr; apply: eq_bigr => k _.
  rewrite scalerA /f /g !kden_kvec; congr (_ *: _).
  rewrite /c /amp -rmorphM /= -sqrtrM ?ltW // /w mulrCA divff ?mulr1 //.
  by rewrite gt_eqF.
have csq : c * conjC c = m%:C.
  by rewrite /c conjC_real -rmorphM /= -expr2 sqr_sqrtr // ltW.
have csq' : conjC c * c = m%:C by rewrite mulrC.
exists (tsum (fun k => KScale (amp (w k)) (f k))),
       (tsum (fun k => KScale (amp (w k)) (g k))),
       (cohm_index w f g), m; split=> //.
- exact: qs_cohm.
- rewrite LE' trmxC_scale -scalemxAl -scalemxAr scalerA csq.
  by rewrite coh_layer_margL.
- rewrite LE' trmxC_scale -scalemxAl -scalemxAr scalerA csq' linearZ /=.
  by rewrite coh_layer_margR.
- rewrite LE' linterpZ -scalemxAl mxtraceZ normCK csq Re_scale.
  by rewrite coh_layer_sym_cost.
Qed.

(** What Steps 1-3 give for one layer [L], charged by [W]. *)
Definition layer_data (W : 'M[C]_(d * d)) (L : 'M[C]_d) (x : term d * term d * R * R) :=
  let: (s, t, e, m) := x in
  [/\ 0 < m, qeqs e s t, L *m L^t* = m%:C *: tden s,
      (L^t* *m L)^T = m%:C *: tden t
    & complex.Re (\tr (linterp L *m W)) = m * e].

Lemma trmx_sum (I : Type) (r : seq I) (F : I -> 'M[C]_d) :
  (\sum_(j <- r) F j)^T = \sum_(j <- r) (F j)^T.
Proof.
elim: r => [|j r IH]; first by rewrite !big_nil trmx0.
by rewrite !big_cons linearD /= IH.
Qed.

Lemma Re_sum_seq (I : Type) (r : seq I) (F : I -> C) :
  complex.Re (\sum_(j <- r) F j) = \sum_(j <- r) complex.Re (F j).
Proof.
elim: r => [|j r IH]; first by rewrite !big_nil.
by rewrite !big_cons Re_D IH.
Qed.

(** Steps 1-5: an optimal split coupling is read off as a derivation. *)
Theorem qeqs_attained s t :
  state_term s -> state_term t ->
  exists2 e : R, qeqs e s t & Ts (tden s) (tden t) = e%:E.
Proof.
move=> s_state t_state.
have rho_dens := state_term_density s_state.
have sigma_dens := state_term_density t_state.
have [X [Y [HXY HTs]]] := Ts_attained rho_dens sigma_dens.
have [Xh Xp Yh Yp [_ [HR HL]]] := HXY.
pose GX := spec_graph X; pose GY := spec_graph Y.
have GXE : ginterp GX = X by exact: spec_graph_interp.
have GYE : ginterp GY = Y by exact: spec_graph_interp.
pose W (x : 'M[C]_d * bool) := if x.2 then Pasym d else Psym d.
have Hdata : forall x : 'M[C]_d * bool,
    exists y, x.1 != 0 -> layer_data (W x) x.1 y.
  move=> [L b]; have [->|L0] := eqVneq L 0.
    by exists (TKet KZero, TKet KZero, 0, 0).
  case: b.
    have [s' [t' [e' [m' [m_gt0 Hq HmL HmR Hc]]]]] := layer_derivable L0.
    by exists (s', t', e', m') => _; split=> //; exact: qeq_qeqs.
  have [s' [t' [e' [m' [m_gt0 Hq HmL HmR Hc]]]]] := layer_derivable_cohm L0.
  by exists (s', t', e', m').
have [F HF] := choice Hdata.
pose r := [seq (L, true) | L <- GX] ++ [seq (L, false) | L <- GY].
pose u x := (F x).1.1.1; pose v x := (F x).1.1.2.
pose ex x := (F x).1.2; pose p x := (F x).2.
have r_nz x : x \in r -> x.1 != 0.
  rewrite mem_cat => /orP[] /mapP[L Lin ->] /=.
    by move: (nonzero_layers_all [seq spec_layer X k | k <- enum 'I_(d * d)]) => /allP; apply.
  by move: (nonzero_layers_all [seq spec_layer Y k | k <- enum 'I_(d * d)]) => /allP; apply.
have HFr x : x \in r ->
    [/\ 0 < p x, qeqs (ex x) (u x) (v x), x.1 *m x.1^t* = (p x)%:C *: tden (u x),
        (x.1^t* *m x.1)^T = (p x)%:C *: tden (v x)
      & complex.Re (\tr (linterp x.1 *m W x)) = p x * ex x].
  by move=> xr; have := HF x (r_nz x xr); rewrite /p /u /v /ex; case: (F x) => -[[]].
have p_gt0 x : x \in r -> 0 < p x by move=> /HFr[].
have Hq x : x \in r -> qeqs (ex x) (u x) (v x) by move=> /HFr[].
have sumL : \sum_(x <- r) (p x)%:C *: tden (u x) = tden s.
  transitivity (\sum_(x <- r) x.1 *m x.1^t*).
    by apply: eq_big_seq => x /HFr[_ _ -> _ _].
  rewrite big_cat !big_map /= -!margL_mx /margL GXE GYE -ptraceRD.
  exact: HR.
have sumR : \sum_(x <- r) (p x)%:C *: tden (v x) = tden t.
  transitivity (\sum_(x <- r) (x.1^t* *m x.1)^T).
    by apply: eq_big_seq => x /HFr[_ _ _ -> _].
  rewrite big_cat !big_map /= -!trmx_sum -!margR_mx /margR GXE GYE -ptraceLD.
  exact: HL.
have psum : \sum_(x <- r) p x = 1.
  have : \tr (tden s) = 1 by rewrite -tmass_tr.
  rewrite -sumL raddf_sum /= (eq_big_seq (fun x => (p x)%:C)) => [|x xr]; last first.
    have [us _] := qeqs_state (Hq x xr).
    by rewrite mxtraceZ -tmass_tr us mulr1.
  by rewrite -rmorph_sum => /(congr1 (@complex.Re _)).
have Hmix := qeqs_finite_mix p_gt0 psum Hq.
have idx : \sum_(x <- r) p x * ex x = scost X Y.
  transitivity (\sum_(x <- r) complex.Re (\tr (linterp x.1 *m W x))).
    by apply: eq_big_seq => x /HFr[_ _ _ _ ->].
  rewrite big_cat !big_map /= /scost Re_D -!Re_sum_seq -!tr_ginterp_mul.
  by rewrite GXE GYE.
have p_ge0 x : x \in r -> 0 <= p x by move=> /p_gt0 /ltW.
exists (scost X Y); last exact: HTs.
apply: qs_la _ (qs_eq Hmix idx) _; apply: laeq_complete.
  by rewrite tden_wsum; [rewrite sumL | exact: p_ge0].
by rewrite tden_wsum; [exact: sumR | exact: p_ge0].
Qed.

(** ** Theorem 6 (The theory of [Ts]) *)
Theorem qeqs_complete e s t :
  state_term s -> state_term t ->
  (Ts (tden s) (tden t) <= e%:E)%E -> qeqs e s t.
Proof.
move=> s_state t_state; have [e' He' ->] := qeqs_attained s_state t_state.
by rewrite lee_fin; exact: qs_max.
Qed.

Corollary qeqsP e s t :
  state_term s -> state_term t ->
  qeqs e s t <-> (Ts (tden s) (tden t) <= e%:E)%E.
Proof.
by move=> s_state t_state; split; [exact: qeqs_Ts | exact: qeqs_complete].
Qed.

(** [Ts(⟦s⟧, ⟦t⟧) = min {ε : ⊢± s =_ε t}]. *)
Corollary Ts_min s t :
  state_term s -> state_term t ->
  Ts (tden s) (tden t) = ereal_inf [set e%:E | e in [set e | qeqs e s t]].
Proof.
move=> s_state t_state; apply/eqP; rewrite eq_le; apply/andP; split.
  by apply/ereal_infP => _ [e /= He <-]; exact: qeqs_Ts.
have [e He ->] := qeqs_attained s_state t_state.
by apply: ge_ereal_inf; exists e%:E => //; exists e.
Qed.

(** Every derivation of ⊢ is one of ⊢±, so [Ts <= T]. *)
Corollary Ts_le_T s t :
  state_term s -> state_term t ->
  (Ts (tden s) (tden t) <= T (tden s) (tden t))%E.
Proof.
move=> s_state t_state; have [e He ->] := qeq_attained s_state t_state.
exact: qeqs_Ts (qeq_qeqs He).
Qed.

End Stabilised.
