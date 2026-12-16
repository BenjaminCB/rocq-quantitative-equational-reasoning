(** * Lifting inner products with the Hilbert–Schmidt product

    1. [inner_product U]: a binary function [U -> U -> C] with the axioms
       IP1–IP3 of a complex inner product.
    2. [lift f]: for any binary function [f] on [U], a binary function on
       the space [F f] of finite sums of outer products [|a><b|],
       [lift f A B = Σ_ij f a_i b_j * f b'_j a'_i]
       for [A = Σ_i |a_i><a'_i|] and [B = Σ_j |b_j><b'_j|].
    3. [lift_ip]: if [f] is an inner product, so is [lift f]. *)

From QOT Require Import Prelude QuantumStates PSD.
From mathcomp Require Import boolp functions.
From mathcomp.algebra_tactics Require Import ring.
From HB Require Import structures.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Local Open Scope ring_scope.

(** ** 1. Complex inner products *)

(** [0 <= z] in [C] means that [z] is real and nonnegative. *)
Record inner_product (U : lmodType C) := InnerProduct {
  ip :> U -> U -> C;
  ip_conj : forall x y, ip x y = (ip y x)^*;
  ip_linear : forall x y z a b,
    ip x (a *: y + b *: z) = a * ip x y + b * ip x z;
  ip_ge0 : forall x, 0 <= ip x x;
  ip_eq0 : forall x, ip x x = 0 -> x = 0
}.

Section InnerProductFacts.

Variables (U : lmodType C) (f : inner_product U).

Lemma ip0r x : f x 0 = 0.
Proof. by have := ip_linear f x 0 0 0 0; rewrite !scale0r addr0 !mul0r addr0. Qed.

Lemma ipDr x y z : f x (y + z) = f x y + f x z.
Proof. by have := ip_linear f x y z 1 1; rewrite !scale1r !mul1r. Qed.

Lemma ipZr x a y : f x (a *: y) = a * f x y.
Proof. by have := ip_linear f x y 0 a 0; rewrite scale0r addr0 mul0r addr0. Qed.

Lemma ipNr x y : f x (- y) = - f x y.
Proof. by rewrite -scaleN1r ipZr mulN1r. Qed.

Lemma ip_sumr x I r (P : pred I) (G : I -> U) :
  f x (\sum_(i <- r | P i) G i) = \sum_(i <- r | P i) f x (G i).
Proof. exact: (big_morph _ (ipDr x) (ip0r x)). Qed.

Lemma ipZl x a y : f (a *: x) y = a^* * f x y.
Proof. by rewrite ip_conj ipZr rmorphM /= -ip_conj. Qed.

Lemma ipNl x y : f (- x) y = - f x y.
Proof. by rewrite -scaleN1r ipZl rmorphN1 mulN1r. Qed.

Lemma ip_suml y I r (P : pred I) (G : I -> U) :
  f (\sum_(i <- r | P i) G i) y = \sum_(i <- r | P i) f (G i) y.
Proof.
rewrite ip_conj ip_sumr rmorph_sum /=; apply: eq_bigr => i _.
by rewrite -ip_conj.
Qed.

Lemma ip_self_conj x : (f x x)^* = f x x.
Proof. exact/conj_Creal/ger0_real/ip_ge0. Qed.

End InnerProductFacts.

(** ** 2. The lift *)

Section Lift.

Variables (U : lmodType C) (f : U -> U -> C).

(** The list [[:: (a_1, a'_1); ...; (a_n, a'_n)]] represents
    [Σ_i |a_i><a'_i|], which acts by [x ↦ Σ_i f a'_i x *: a_i]. *)
Definition rep := seq (U * U).

Definition act (r : rep) : U -> U := fun x => \sum_(p <- r) f p.2 x *: p.1.

Definition rscale (c : C) (r : rep) : rep := [seq (c *: p.1, p.2) | p <- r].

Lemma act_cat r s : act (r ++ s) = act r + act s.
Proof. by apply/funext => x; rewrite /act big_cat. Qed.

Lemma act_scale c r : act (rscale c r) = c *: act r.
Proof.
apply/funext => x; rewrite scalrfctE /act big_map /= scaler_sumr.
by apply: eq_bigr => p _; rewrite !scalerA mulrC.
Qed.

(** [F f]: the maps [U -> U] with a representation. *)
Definition finrank : {pred U -> U} := fun g => `[< exists r, g = act r >].

Lemma finrank_closed : subsemimod_closed finrank.
Proof.
split; first split.
- by apply/asboolP; exists [::]; apply/funext => x; rewrite /act big_nil.
- move=> g h /asboolP[r Hg] /asboolP[s Hh].
  by apply/asboolP; exists (r ++ s); rewrite Hg Hh act_cat.
- move=> c g /asboolP[r Hg].
  by apply/asboolP; exists (rscale c r); rewrite Hg act_scale.
Qed.

HB.instance Definition _ := GRing.isSubmodClosed.Build C (U -> U) finrank
  finrank_closed.

Record F := MkF { F_val :> U -> U; _ : F_val \in finrank }.

HB.instance Definition _ := [isSub for F_val].
HB.instance Definition _ := [Choice of F by <:].
HB.instance Definition _ := [SubChoice_isSubLmodule of F by <:].

Lemma rep_of_ex (A : F) : exists r, F_val A = act r.
Proof. by case: A => g /= Hg; have /asboolP := Hg. Qed.

(** A representation of [A], chosen once and for all. *)
Definition rep_of (A : F) : rep := projT1 (cid (rep_of_ex A)).

Lemma rep_ofP (A : F) : F_val A = act (rep_of A).
Proof. exact: projT2 (cid (rep_of_ex A)). Qed.

(** The lifted product on representations. *)
Definition hsr (r s : rep) : C :=
  \sum_(p <- r) \sum_(q <- s) f p.1 q.1 * f q.2 p.2.

Definition lift (A B : F) : C := hsr (rep_of A) (rep_of B).

End Lift.

(** ** 3. The lift of an inner product is an inner product *)

Section LiftInnerProduct.

Variables (U : lmodType C) (f : inner_product U).

Implicit Types (r s : rep U).

(** Summing over [s] first leaves [act s], so [hsr r s] depends on [s]
    only through the map it represents. *)
Lemma hsrE r s : hsr f r s = \sum_(p <- r) f p.1 (act f s p.2).
Proof.
apply: eq_bigr => p _; rewrite /act ip_sumr; apply: eq_bigr => q _.
by rewrite ipZr mulrC.
Qed.

Lemma hsrC r s : hsr f r s = (hsr f s r)^*.
Proof.
rewrite /hsr exchange_big rmorph_sum; apply: eq_bigr => q _.
rewrite rmorph_sum; apply: eq_bigr => p _.
by rewrite rmorphM /= -!ip_conj.
Qed.

Lemma hsr_actr r s s' : act f s = act f s' -> hsr f r s = hsr f r s'.
Proof. by move=> E; rewrite !hsrE E. Qed.

Lemma hsr_actl r r' s : act f r = act f r' -> hsr f r s = hsr f r' s.
Proof. by move=> E; rewrite hsrC (hsr_actr _ E) -hsrC. Qed.

(** Any representations may be used to compute [lift f]. *)
Lemma liftE (A B : F f) r s :
  F_val A = act f r -> F_val B = act f s -> lift A B = hsr f r s.
Proof.
move=> HA HB; rewrite /lift (@hsr_actl _ r); last by rewrite -rep_ofP.
by apply: hsr_actr; rewrite -rep_ofP.
Qed.

Lemma hsr_catl r r' s : hsr f (r ++ r') s = hsr f r s + hsr f r' s.
Proof. by rewrite /hsr big_cat. Qed.

Lemma hsr_catr r s s' : hsr f r (s ++ s') = hsr f r s + hsr f r s'.
Proof. by rewrite hsrC hsr_catl rmorphD /= -!hsrC. Qed.

Lemma hsr_scaler c r s : hsr f r (rscale c s) = c * hsr f r s.
Proof.
rewrite /hsr mulr_sumr; apply: eq_bigr => p _.
rewrite big_map mulr_sumr; apply: eq_bigr => q _.
by rewrite ipZr mulrA.
Qed.

Lemma hsr_scalel c r s : hsr f (rscale c r) s = c^* * hsr f r s.
Proof. by rewrite hsrC hsr_scaler rmorphM /= -hsrC. Qed.

(** [hsr f r r] is [Tr(G K)] for the Gram matrices [G] of the [a_i] and
    [K] of the [a'_i], which are positive semidefinite. *)
Definition gram n (g : 'I_n -> U) : 'M[C]_n := \matrix_(i, j) f (g i) (g j).

Lemma gram_herm n (g : 'I_n -> U) : gram g \is hermsymmx.
Proof.
apply/is_hermitianmxP; rewrite expr0 scale1r.
by apply/matrixP => i j; rewrite !mxE -ip_conj.
Qed.

Lemma gram_psd n (g : 'I_n -> U) : psdmx (gram g).
Proof.
move=> v; set w := \sum_i (v ord0 i)^* *: g i.
have -> : (v *m gram g *m v^t*) ord0 ord0 = f w w.
  rewrite mxE /w ip_sumr; apply: eq_bigr => j _.
  rewrite !mxE ip_suml mulr_suml; apply: eq_bigr => i _.
  by rewrite !mxE ipZl ipZr conjCK; ring.
exact: ip_ge0.
Qed.

Lemma hsr_ge0 r : 0 <= hsr f r r.
Proof.
have -> : hsr f r r =
    \tr (gram (fun i : 'I_(size r) => (nth (0, 0) r i).1) *m
         gram (fun i : 'I_(size r) => (nth (0, 0) r i).2)).
  rewrite /hsr /mxtrace (big_nth (0, 0)) big_mkord; apply: eq_bigr => i _.
  rewrite (big_nth (0, 0)) big_mkord mxE; apply: eq_bigr => j _.
  by rewrite !mxE.
by apply: psd_trace_mul_ge0; [exact: gram_psd | exact: gram_herm | exact: gram_psd].
Qed.

(** If [hsr f r r = 0], then [act f r = 0]. For [y = act f r x] and
    [c = 1 + f x x], the value at [c r] extended by [|-y><x|] is
    [-(f y y (2 + f x x))], so [f y y = 0]. *)
Lemma hsr_eq0 r : hsr f r r = 0 -> act f r = 0.
Proof.
move=> Hr; apply/funext => x; set y := act f r x.
set c := 1 + f x x; set rc := rscale c r; set q := [:: (- y, x)].
have Hc : c^* = c by rewrite rmorphD /= conjC1 ip_self_conj.
have Hcc : hsr f rc rc = 0 by rewrite hsr_scalel hsr_scaler Hr !mulr0.
have Hqc : hsr f q rc = - (c * f y y).
  by rewrite hsrE big_seq1 /= act_scale scalrfctE -/y ipZr ipNl mulrN.
have Hcq : hsr f rc q = - (c * f y y).
  by rewrite hsrC Hqc rmorphN rmorphM /= Hc ip_self_conj.
have Hqq : hsr f q q = f y y * f x x.
  by rewrite /hsr !big_seq1 /= ipNl ipNr opprK.
have := hsr_ge0 (rc ++ q).
have -> : hsr f (rc ++ q) (rc ++ q) = - (f y y * (2 + f x x)).
  by rewrite hsr_catl !hsr_catr Hcc Hcq Hqc Hqq /c; ring.
rewrite oppr_ge0 pmulr_lle0; last by rewrite ltr_wpDr ?ip_ge0 ?ltr0n.
move=> Hy; apply: (@ip_eq0 _ f y); apply/eqP.
by rewrite eq_le Hy ip_ge0.
Qed.

Lemma lift_conj (A B : F f) : lift A B = (lift B A)^*.
Proof. exact: hsrC. Qed.

Lemma lift_linear (A B B' : F f) a b :
  lift A (a *: B + b *: B') = a * lift A B + b * lift A B'.
Proof.
rewrite (@liftE _ _ (rep_of A) (rscale a (rep_of B) ++ rscale b (rep_of B'))).
- by rewrite hsr_catr !hsr_scaler.
- exact: rep_ofP.
- by rewrite /= act_cat !act_scale -!rep_ofP.
Qed.

Lemma lift_ge0 (A : F f) : 0 <= lift A A.
Proof. exact: hsr_ge0. Qed.

Lemma lift_eq0 (A : F f) : lift A A = 0 -> A = 0.
Proof.
move=> H0; apply/val_inj; rewrite /= rep_ofP.
exact: hsr_eq0.
Qed.

(** The theorem: [lift f] is an inner product on [F f]. *)
Definition lift_ip : inner_product (F f) :=
  InnerProduct lift_conj lift_linear lift_ge0 lift_eq0.

End LiftInnerProduct.
