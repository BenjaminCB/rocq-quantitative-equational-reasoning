(* ============================================================
   Proposition 3.5: the theory of pseudometric spaces is not
   compact.

   Over the empty signature, [pseudometric_theory] collects the
   three quantitative equations whose models are exactly the
   pseudometrics (reflexivity/self-distance-zero, symmetry, and the
   triangle inequality, each stated in its own small finite
   context).  The judgement [forall(B,d_B). 0 =_0 0'] on the "unit
   interval with two zeros" is a *semantic* consequence of the
   theory -- in any pseudometric, two points within [2*eps] of a
   common point for every [eps>0] are at distance [0] -- but has no
   *finite* proof.

   The non-provability is witnessed by the relational structure
   [tz_structure] (the paper's [(C,{R_eps})]): it is the two-zeros
   carrier with [R_eps] relating [0] and [0'] for every [eps>0] but
   not at [eps=0].  It models every finitary rule (that is
   [derives_fin_sound_rel], CompactTheory.v) and every axiom of the
   theory ([tz_models]) yet refutes [0 =_0 0'], so finite soundness
   forbids a finite proof.
   ============================================================ *)

From mathcomp Require Import all_boot all_order all_algebra.
From mathcomp Require Import all_classical reals.
From mathcomp.algebra_tactics Require Import lra.

From Template Require Import Signature FuzzyRelation FRelDeduction CompactTheory.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.

Local Open Scope ring_scope.

Section Pseudometric.
Context {R : realType}.

(** The three contexts the theory's axioms live in: the one-point
    discrete context (reflexivity), the two-point context carrying a
    single off-diagonal distance [eps] (symmetry), and the
    three-point context carrying [e1] then [e2] along a path
    (triangle inequality). *)
Definition pm_discrete_space : fuzzy_space R.
Proof.
refine {| fcarrier := 'I_1; frel := fun _ _ => 1 |}.
by move => i j; rewrite ler01 lexx.
Defined.

Definition pm_sym_rel (eps : R) (a b : 'I_2) : R :=
  match nat_of_ord a, nat_of_ord b with
  | 0%N, 1%N => eps
  | _, _ => 1
  end.

Definition pm_sym_space (eps : R) (Heps : (0 <= eps <= 1)%R) : fuzzy_space R.
Proof.
refine {| fcarrier := 'I_2; frel := pm_sym_rel eps |}.
move => i j; rewrite /pm_sym_rel.
case: (nat_of_ord i) => [|i']; case: (nat_of_ord j) => [|[|j']] /=;
  try by rewrite ler01 lexx.
exact: Heps.
Defined.

Definition pm_tri_rel (e1 e2 : R) (a b : 'I_3) : R :=
  match nat_of_ord a, nat_of_ord b with
  | 0%N, 1%N => e1
  | 1%N, 2%N => e2
  | _, _ => 1
  end.

Definition pm_tri_space (e1 e2 : R)
    (H1 : (0 <= e1 <= 1)%R) (H2 : (0 <= e2 <= 1)%R) : fuzzy_space R.
Proof.
refine {| fcarrier := 'I_3; frel := pm_tri_rel e1 e2 |}.
move => i j; rewrite /pm_tri_rel.
case: (nat_of_ord i) => [|[|i']]; case: (nat_of_ord j) => [|[|[|j']]] /=;
  try by rewrite ler01 lexx.
- exact: H1.
- exact: H2.
Defined.

Inductive pseudometric_theory : fuzzy_theory R empty_signature :=
  | PM_Refl :
      @pseudometric_theory pm_discrete_space
        (QEqJ 0 (Var (inord 0)) (Var (inord 0)))
  | PM_Sym (eps : R) (Heps : (0 <= eps <= 1)%R) :
      @pseudometric_theory (pm_sym_space Heps)
        (QEqJ eps (Var (inord 1)) (Var (inord 0)))
  | PM_Tri (e1 e2 : R) (H1 : (0 <= e1 <= 1)%R) (H2 : (0 <= e2 <= 1)%R) :
      @pseudometric_theory (pm_tri_space H1 H2)
        (QEqJ ((Num.min 1 (e1 + e2))%R) (Var (inord 0)) (Var (inord 2))).

(** The paper's countermodel carrier: two distinguished zeros [TZa],
    [TZb] and a copy of the half-open interval [(0,1]]. *)
Variant two_zeros : Type :=
  | TZa : two_zeros
  | TZb : two_zeros
  | TZpt : {x : R | (0 < x <= 1)%R} -> two_zeros.

Definition tz_dist (u v : two_zeros) : R :=
  match u, v with
  | TZa, TZa => 0
  | TZb, TZb => 0
  | TZa, TZb | TZb, TZa => 1
  | TZa, TZpt x | TZpt x, TZa => sval x
  | TZb, TZpt x | TZpt x, TZb => sval x
  | TZpt x, TZpt y => (`|sval x - sval y|)%R
  end.

Lemma tz_dist_range (u v : two_zeros) : (0 <= tz_dist u v <= 1)%R.
Proof.
case: u => [||[x /= /andP [Hx0 Hx1]]]; case: v => [||[y /= /andP [Hy0 Hy1]]] /=;
  try (by rewrite lexx ler01); try (by rewrite ler01 lexx);
  try (by apply/andP; split; [exact: ltW | done]).
apply/andP; split; first exact: normr_ge0.
rewrite ler_norml; lra.
Qed.

Definition tz_space : fuzzy_space R :=
  {| fcarrier := two_zeros; frel := tz_dist; frel_range := tz_dist_range |}.

(** [tz_rel eps u v]: "[u] and [v] are within [eps]" in the
    countermodel.  Below [1] it demands the obvious distance bound,
    crucially relating [TZa]/[TZb] whenever [eps>0] but never at
    [eps=0] -- the one place the triangle inequality is allowed to
    fail. *)
Definition tz_rel0 (e : R) (u v : two_zeros) : Prop :=
  match u, v with
  | TZa, TZa => True
  | TZb, TZb => True
  | TZa, TZb | TZb, TZa => (0 < e)%R
  | TZa, TZpt x | TZpt x, TZa => (sval x <= e)%R
  | TZb, TZpt x | TZpt x, TZb => (sval x <= e)%R
  | TZpt x, TZpt y => (`|sval x - sval y| <= e)%R
  end.

Definition tz_rel (e : R) (u v : two_zeros) : Prop :=
  (1 <= e)%R \/ ((0 <= e)%R /\ tz_rel0 e u v).

Lemma tz_rel_up (e1 e2 : R) (u v : two_zeros) :
  (e1 <= e2)%R -> tz_rel e1 u v -> tz_rel e2 u v.
Proof.
move => He [H1 | [He1 Hr]]; first by left; apply: le_trans H1 He.
right; split; first exact: le_trans He1 He.
case: u Hr => [||[x Px]]; case: v => [||[y Py]] //=;
  try exact: lt_le_trans; try exact: le_trans.
all: by move => H; lra.
Qed.

Lemma tz_rel_top (u v : two_zeros) : tz_rel 1 u v.
Proof. by left; rewrite lexx. Qed.

Lemma tz_rel_ge0 (e : R) (u v : two_zeros) : tz_rel e u v -> (0 <= e)%R.
Proof. case => [H1 | [He _]] //. exact: le_trans ler01 H1. Qed.

Lemma tz_rel_sym (e : R) (u v : two_zeros) : tz_rel e u v -> tz_rel e v u.
Proof.
case => [H1 | [He Hr]]; first by left.
right; split => //.
case: u Hr => [||[x Px]]; case: v => [||[y Py]] //=.
by rewrite distrC.
Qed.

Lemma tz_rel_refl (e : R) (u : two_zeros) : (0 <= e)%R -> tz_rel e u u.
Proof.
move => He; right; split => //.
case: u => [||[x Px]] //=.
by rewrite subrr normr0.
Qed.

Lemma tz_rel_tri (e1 e2 : R) (u v w : two_zeros) :
  tz_rel e1 u v -> tz_rel e2 v w ->
  tz_rel ((Num.min 1 (e1 + e2))%R) u w.
Proof.
move => Hr1 Hr2.
have He1 := tz_rel_ge0 Hr1.
have He2 := tz_rel_ge0 Hr2.
case: (leP 1 (e1 + e2)%R) => Hsum.
  exact: tz_rel_top.
case: Hr1 => [H1 | [_ Hr1]]; first by (exfalso; lra).
case: Hr2 => [H1 | [_ Hr2]]; first by (exfalso; lra).
right; split; first lra.
case: u Hr1 => [||[x /= /andP [Hx0 Hx1]]];
  case: v Hr2 => [||[z /= /andP [Hz0 Hz1]]];
  case: w => [||[y /= /andP [Hy0 Hy1]]] //= Hr2 Hr1;
  rewrite ?ler_norml in Hr1 Hr2 *;
  try lra.
Qed.

Definition tz_structure : @frel_structure R empty_signature :=
  {| fs_carrier := two_zeros;
     fs_ops := (fun f => match f with end) : algebra_ops empty_signature two_zeros;
     fs_rel := tz_rel;
     fs_up := tz_rel_up;
     fs_top := tz_rel_top |}.

(** The countermodel satisfies every axiom of the theory (reading
    each off the corresponding [tz_rel] closure property). *)
Lemma tz_models : rel_models tz_structure pseudometric_theory.
Proof.
move => X phi Hphi.
case: Hphi => [ | eps Heps | e1 e2 H1 H2] rho Hrho /=.
- apply: tz_rel_refl; exact: lexx.
- have Hcond := Hrho (inord 0) (inord 1).
  rewrite /= /pm_sym_rel !inordK //= in Hcond.
  exact: tz_rel_sym Hcond.
- have Hc1 := Hrho (inord 0) (inord 1).
  have Hc2 := Hrho (inord 1) (inord 2).
  rewrite /= /pm_tri_rel !inordK //= in Hc1 Hc2.
  exact: tz_rel_tri Hc1 Hc2.
Qed.

(** [E |= forall(tz_space). 0 =_0 0'] : in any genuine pseudometric
    model, [0] and [0'] are at distance [0], because for every
    [delta>0] the midpoint [e := delta/2] gives a path witnessing
    distance [<= delta] via the triangle-inequality axiom, and an
    infimum of upper bounds over all [delta>0] is [<= 0]. *)
Lemma pseudometric_consequence :
  semantic_consequence pseudometric_theory
    (X := tz_space) (QEqJ 0 (Var TZa) (Var TZb)).
Proof.
move => M Hmod rho /=.
apply: le_of_all_strict_upper_bounds => delta Hdelta.
pose e : R := if (delta < 2)%R then (delta / 2)%R else 1.
have He0 : (0 < e)%R by rewrite /e; case: ifP => _; lra.
have He1 : (e <= 1)%R by rewrite /e; case: ifP => Hc; lra.
have Hemin : (Num.min 1 (e + e) <= delta)%R.
  rewrite ge_min; apply/orP.
  rewrite /e; case: ifP => Hc; [right | left]; lra.
have Hebool : (0 < e <= 1)%R by apply/andP; split.
have Herange : (0 <= e <= 1)%R by apply/andP; split => //; exact: ltW.
pose ppt : two_zeros := TZpt (exist _ e Hebool).
have Hnexp : frel_nonexpansive (pm_tri_space Herange Herange) (fa_space M)
    (fun i : 'I_3 => match nat_of_ord i with
                     | 0%N => rho TZa
                     | 1%N => rho ppt
                     | _ => rho TZb
                     end).
  move => i j; rewrite /= /pm_tri_rel.
  case: (nat_of_ord i) => [|[|i']]; case: (nat_of_ord j) => [|[|[|j']]] /=;
    try (exact: (andP (frel_range (fa_space M) _ _)).2).
  - exact: (interpretation_nexp rho TZa ppt).
  - exact: (interpretation_nexp rho ppt TZb).
pose rho3 := @Build_interpretation R empty_signature
  (pm_tri_space Herange Herange) M _ Hnexp.
have Hsat := Hmod _ _ (PM_Tri Herange Herange) rho3.
rewrite /= !inordK //= in Hsat.
exact: le_trans Hsat Hemin.
Qed.

Theorem pseudometric_not_compact : ~ is_compact_theory pseudometric_theory.
Proof.
move => Hc.
have Hder := Hc tz_space _ pseudometric_consequence.
have Hsat := derives_fin_sound_rel tz_models Hder.
have Hid : @rel_interp R empty_signature tz_structure tz_space (fun u : two_zeros => u).
  move => x y; rewrite /=.
  case: x; case: y => //=; try exact: tz_rel_top;
    try (by apply: tz_rel_refl; exact: lexx).
  - move => [y Py]; right; split => /=; first by case/andP: Py => ? ?; exact: ltW.
    exact: lexx.
  - move => [y Py]; right; split => /=; first by case/andP: Py => ? ?; exact: ltW.
    exact: lexx.
  - move => [x Px]; right; split => /=; first by case/andP: Px => ? ?; exact: ltW.
    exact: lexx.
  - move => [x Px]; right; split => /=; first by case/andP: Px => ? ?; exact: ltW.
    exact: lexx.
  - move => [y Py] [x Px]; right; split => /=; first exact: normr_ge0.
    exact: lexx.
have := Hsat (fun u : two_zeros => u) Hid.
rewrite /=.
case => [H1 | [_ H0]].
- by move: H1; rewrite ler10.
- by move: H0; rewrite /tz_rel0 ltxx.
Qed.

End Pseudometric.
