(** * Sound and complete rules for contexts that leave entries open

    The rules in context of [DensityContext.v] are complete for contexts
    that give every inner product ([DensityContextCompleteness.v]) and not
    for contexts that leave entries open ([DensityContextIncompleteness.v]):
    a derivation never learns an inner product that [Γ] does not give,
    while [Γ ⊨ φ] asks for [φ] under every value it can take. We add the
    reasoning by cases that is missing.

    - A conditional judgment [<a|b> = c ⇒ φ] ([XCond]) holds under [ι]
      when [φ] holds whenever [<⟦a⟧|⟦b⟧> = c]. The judgments are those of
      [DensityContext.v] ([XBase]) under a list of conditions.
    - Every rule of [crules] holds under conditions (BASE and UNDER), a
      condition can be assumed (ASSUME) and added (WEAKEN), and SPLIT
      reasons by cases on the value of an inner product: from
      [<a|b> = c ⇒ φ] for every [c ∈ ℂ], infer [φ].
    - Two rules close the cases that have no models: NEQ, from two values
      of one inner product, and GRAM, from the inner products of a family
      of kets whose matrix is not positive semidefinite.

    The rules are sound in every dimension ([xsound]), and complete for
    every context over finitely many variables ([xcomplete]), for every
    judgment, conditional or not. The proof splits on every entry
    [<x|y>], [x, y ∈ X]. A case whose values contradict [Γ] or are not a
    Gram matrix closes by NEQ or GRAM. Otherwise the case gives every
    inner product, its values [Γ'] are positive semidefinite, the spanning
    model of [Γ'] is a model of [Γ], and the judgment is derivable from
    [Γ'] by Theorem 8 ([gram_complete_at]) and moves under the conditions
    of the case by cut ([xd_cut]).

    SPLIT has a premise for each [c ∈ ℂ], so the rules are infinitary.
    The context [<x|x> = 1, <y|y> = 1] of [DensityContextIncompleteness.v]
    now derives [[x] =_{1/2} [y]] ([xunits_half]), by SPLIT on [<x|y>]
    and DIRAC in each case. *)

From QOT Require Import Prelude Tensor QuantumStates PSD SymAsym Cost.
From QOT Require Import QuantumOptimalTransport LayeredGraphs GraphOperations.
From QOT Require Import GraphCost GraphOptimality.
From mathcomp Require Import boolp classical_sets.
From mathcomp.algebra_tactics Require Import ring lra.
From Stdlib Require Import Logic.FunctionalExtensionality.
From Template Require Import Signature QuantitativeTheory.
From Template Require Import DensityTerms DensitySoundness.
From Template Require Import DensityContext DensityContextBasis.
From Template Require Import DensityContextCompleteness.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Local Open Scope ring_scope.

(** ** Conditional judgments *)

Inductive xjudg (X : Type) :=
| XBase of judg X                              (** [φ] *)
| XCond of kterm X & kterm X & C & xjudg X.    (** [<a|b> = c ⇒ φ] *)

Fixpoint xjsubst (X Y : Type) (theta : X -> kterm Y) (phi : xjudg X) : xjudg Y :=
  match phi with
  | XBase psi => XBase (jsubst theta psi)
  | XCond a b c psi =>
      XCond (subst_term theta a) (subst_term theta b) c (xjsubst theta psi)
  end.

Lemma xjsubst_var X (phi : xjudg X) : xjsubst Var phi = phi.
Proof. by elim: phi => [psi | a b c psi IH] /=; rewrite ?jsubst_var ?subst_term_var ?IH. Qed.

Lemma xjsubst_comp X Y Z (theta : Y -> kterm Z) (sigma : X -> kterm Y)
    (phi : xjudg X) :
  xjsubst theta (xjsubst sigma phi) =
  xjsubst (fun x => subst_term theta (sigma x)) phi.
Proof.
by elim: phi => [psi | a b c psi IH] /=; rewrite ?jsubst_comp ?subst_term_comp ?IH.
Qed.

(** The language: as [dlang], with conditional judgments. *)
Definition xlang : language :=
  @Language C kterm (fun X => @Var ket_sig X) (fun X Y => @subst_term ket_sig X Y)
    xjudg xjsubst (fun X c a b => XBase (IpJ a b c))
    (fun X Y theta x => erefl) xjsubst_var xjsubst_comp
    (fun X Y theta c a b => erefl).

Notation xctx := (context xlang).

(** ** Models *)

Fixpoint xsat n X (rho : X -> 'cV[C]_n) (phi : xjudg X) : Prop :=
  match phi with
  | XBase psi => dsat rho psi
  | XCond a b c psi => cdot (kev rho a) (kev rho b) = c -> xsat rho psi
  end.

Lemma xsat_subst n X Y (rho : Y -> 'cV[C]_n) (theta : X -> kterm Y)
    (phi : xjudg X) :
  xsat rho (xjsubst theta phi) <-> xsat (fun x => kev rho (theta x)) phi.
Proof.
elim: phi => [psi | a b c psi IH] /=; first exact: dsat_subst.
by rewrite !kev_subst; split=> H E; apply/IH; exact: H.
Qed.

(** The model in dimension [n]. *)
Definition xmodel (n : nat) : model xlang :=
  @Model xlang 'cV[C]_n (fun u v c => cdot u v = c)
    (fun X => @kev n X) (fun X => @xsat n X)
    (fun X rho x => erefl) (@xsat_subst n)
    (fun X rho c a b => iff_refl _).

(** [Γ ⊨ φ]: every model of [Γ], in every dimension, satisfies [φ]. *)
Definition xconsequence (G : xctx) (phi : xjudg (cvar G)) : Prop :=
  consequence xmodel G phi.

Arguments xconsequence : clear implicits.

(** ** The rules *)

(** The premises [φ_i] of a rule, as [φ_i] and as [<a|b> = c ⇒ φ_i]. *)
Definition xbaseP X (P : judg X -> Prop) (psi : xjudg X) : Prop :=
  exists2 psi', P psi' & psi = XBase psi'.

Definition xcondP X (a b : kterm X) (c : C) (P : xjudg X -> Prop)
    (psi : xjudg X) : Prop :=
  exists2 psi', P psi' & psi = XCond a b c psi'.

(** BASE: the rules of [crules]; UNDER: every rule under a condition;
    ASSUME and WEAKEN; SPLIT, by cases on the value of [<a|b>]; NEQ and
    GRAM, from inner products that no model has. *)
Inductive xrule (X : Type) : (xjudg X -> Prop) -> xjudg X -> Prop :=
| XR_Base P phi : crule P phi -> xrule (xbaseP P) (XBase phi)
| XR_Under a b c P phi : xrule P phi -> xrule (xcondP a b c P) (XCond a b c phi)
| XR_Assume a b c : xrule (fun _ => False) (XCond a b c (XBase (IpJ a b c)))
| XR_Weaken a b c phi : xrule (eq phi) (XCond a b c phi)
| XR_Split a b phi : xrule (fun psi => exists c, psi = XCond a b c phi) phi
| XR_Neq a b c c' phi :
    c != c' ->
    xrule (fun psi => psi = XBase (IpJ a b c) \/ psi = XBase (IpJ a b c')) phi
| XR_Gram m (u : 'I_m -> kterm X) (M : 'M[C]_m) phi :
    ~ (M \is hermsymmx /\ psdmx M) ->
    xrule (fun psi => exists i j, psi = XBase (IpJ (u i) (u j) (M i j))) phi.

Definition xrules : theory xlang := fun X => @xrule X.

(** [Γ ⊢ φ]. *)
Notation xderives G phi := (derives xrules G phi).

(** ** Soundness *)

(** The inner products of a family of vectors form a positive
    semidefinite matrix. *)
Lemma gram_psd n m (u : 'I_m -> 'cV[C]_n) :
  let M := \matrix_(i, j) cdot (u i) (u j) in M \is hermsymmx /\ psdmx M.
Proof.
pose V : 'M[C]_(n, m) := \matrix_(k, j) u j k ord0.
have -> : \matrix_(i, j) cdot (u i) (u j) = V^t* *m V.
  apply/matrixP => i j; rewrite !mxE /cdot !mxE.
  by apply: eq_bigr => k _; rewrite !mxE.
move=> M; split; first by rewrite herm_eq /M trmxC_mul trmxCK.
move=> v; rewrite /M mulmxA -[v *m V^t* *m V *m v^t*]mulmxA.
have -> : V *m v^t* = (v *m V^t*)^t* by rewrite trmxC_mul trmxCK.
rewrite !mxE; apply: sumr_ge0 => k _; rewrite !mxE; exact: mul_conjC_ge0.
Qed.

Lemma xrule_sound_at n X (rho : X -> 'cV[C]_n) P phi :
  xrule P phi -> (forall psi, P psi -> xsat rho psi) -> xsat rho phi.
Proof.
elim=> {P phi}.
- move=> P phi HR H /=; apply: crule_sound_at HR _ => psi Hpsi.
  by apply: (H (XBase psi)); exists psi.
- move=> a b c P phi _ IH H /= E; apply: IH => psi Hpsi.
  by apply: (H (XCond a b c psi)) E; exists psi.
- by move=> a b c _ /=.
- by move=> a b c phi H _; exact: H.
- move=> a b phi H.
  by apply: (H (XCond a b (cdot (kev rho a) (kev rho b)) phi)) => //; eexists.
- move=> a b c c' phi /eqP neq H; exfalso; apply: neq.
  by have /= <- := H _ (or_introl erefl); exact: H _ (or_intror erefl).
- move=> m u M phi HM H; exfalso; apply: HM.
  have -> : M = \matrix_(i, j) cdot (kev rho (u i)) (kev rho (u j)).
    apply/matrixP => i j; rewrite mxE; symmetry.
    by apply: (H (XBase (IpJ (u i) (u j) (M i j)))); exists i, j.
  exact: gram_psd.
Qed.

Lemma xrules_sound n : models (xmodel n) xrules.
Proof.
move=> G P phi HR Hprem rho.
by apply: xrule_sound_at HR _ => psi /Hprem; apply.
Qed.

(** Every model of [Γ], in every dimension, satisfies what is derivable
    from [Γ]. *)
Theorem xsound (G : xctx) (phi : xjudg (cvar G)) :
  xderives G phi -> xconsequence G phi.
Proof. exact: derives_consequence xrules_sound. Qed.

(** ** Derived rules under a list of conditions *)

(** [D ⇒ φ], for a list [D] of conditions [<a|b> = c]. *)
Definition wrap X (D : seq (kterm X * kterm X * C)) (phi : xjudg X) : xjudg X :=
  foldr (fun d psi => XCond d.1.1 d.1.2 d.2 psi) phi D.

Lemma wrap_cat X (D1 D2 : seq (kterm X * kterm X * C)) phi :
  wrap (D1 ++ D2) phi = wrap D1 (wrap D2 phi).
Proof. by rewrite /wrap foldr_cat. Qed.

Lemma wrap_cons X (d : kterm X * kterm X * C) D phi :
  wrap (d :: D) phi = XCond d.1.1 d.1.2 d.2 (wrap D phi).
Proof. by []. Qed.

Section XDerived.

Variable G : xctx.

Local Notation X := (cvar G).

Implicit Types (a b : kterm X) (D : seq (kterm X * kterm X * C)).

Lemma xd_rule (P : xjudg X -> Prop) (phi : xjudg X) :
  xrule P phi -> (forall psi, P psi -> xderives G psi) -> xderives G phi.
Proof. by move=> HR HP; exact: (@D_Rule _ xrules G P phi HR HP). Qed.

(** A rule under the conditions [D], by UNDER. *)
Fixpoint liftP D (P : xjudg X -> Prop) : xjudg X -> Prop :=
  if D is d :: D' then xcondP d.1.1 d.1.2 d.2 (liftP D' P) else P.

Lemma xrule_wrap D P phi : xrule P phi -> xrule (liftP D P) (wrap D phi).
Proof. by elim: D => //= d D IH H; exact: XR_Under (IH H). Qed.

Lemma liftP_wrap D P psi : liftP D P psi -> exists2 psi', P psi' & psi = wrap D psi'.
Proof.
elim: D psi => [|d D IH] psi /=; first by exists psi.
by case=> psi1 /IH [psi' Hp ->] ->; exists psi'.
Qed.

Lemma xd_under D P phi :
  xrule P phi -> (forall psi, P psi -> xderives G (wrap D psi)) ->
  xderives G (wrap D phi).
Proof.
move=> HR H; apply: xd_rule (xrule_wrap D HR) _ => psi /liftP_wrap [psi' Hp ->].
exact: H.
Qed.

(** Conditions are added inside by WEAKEN. *)
Lemma xd_weaken D1 D2 phi :
  xderives G (wrap D1 phi) -> xderives G (wrap D1 (wrap D2 phi)).
Proof.
elim: D2 => [|d D2 IH] // H; rewrite wrap_cons.
by apply: (xd_under (D := D1) (XR_Weaken d.1.1 d.1.2 d.2 (wrap D2 phi))) => _ <-; exact: IH.
Qed.

(** A condition in the list is assumed, by ASSUME. *)
Lemma xd_assume D1 D2 a b c :
  xderives G (wrap (D1 ++ (a, b, c) :: D2) (XBase (IpJ a b c))).
Proof.
rewrite -cat1s catA wrap_cat; apply: xd_weaken.
by rewrite wrap_cat; apply: xd_under (XR_Assume a b c) _.
Qed.

(** HYP under conditions. *)
Lemma xd_hyp D (x y : X) c :
  chyp G x y c -> xderives G (wrap D (XBase (IpJ (kvar x) (kvar y) c))).
Proof. by move=> H; apply: (xd_weaken (D1 := [::]) D); exact: (@D_Hyp _ xrules G x y c H). Qed.

(** The rules of [crules] under conditions, by BASE and UNDER. *)
Lemma xd_base D P phi :
  crule P phi -> (forall psi, P psi -> xderives G (wrap D (XBase psi))) ->
  xderives G (wrap D (XBase phi)).
Proof. by move=> HR H; apply: xd_under (XR_Base HR) _ => _ [psi Hp ->]; exact: H. Qed.

(** Cut: a derivation from a context [H] moves under the conditions [D],
    along [θ], when the image of every hypothesis of [H] is derivable
    there. *)
Lemma xd_cut D (H : ctx) (theta : cvar H -> kterm X) (psi : judg (cvar H)) :
  (forall y y' c, chyp H y y' c ->
     xderives G (wrap D (XBase (IpJ (theta y) (theta y') c)))) ->
  cderives H psi -> xderives G (wrap D (XBase (jsubst theta psi))).
Proof.
move=> Hh; elim=> [y y' c Hc | P psi0 HR _ IH]; first exact: Hh.
have [P' HR' HP'] := crule_subst theta HR.
by apply: xd_base HR' _ => psi' /HP' [psi1 Hp ->]; exact: IH.
Qed.

Lemma xd_split D a b phi :
  (forall c, xderives G (wrap D (XCond a b c phi))) -> xderives G (wrap D phi).
Proof. by move=> H; apply: xd_under (XR_Split a b phi) _ => _ [c ->]; exact: H. Qed.

Lemma xd_neq D a b c c' phi : c != c' ->
  xderives G (wrap D (XBase (IpJ a b c))) ->
  xderives G (wrap D (XBase (IpJ a b c'))) -> xderives G (wrap D phi).
Proof. by move=> neq H H'; apply: xd_under (XR_Neq a b phi neq) _ => _ [-> | ->]. Qed.

Lemma xd_gram D m (u : 'I_m -> kterm X) (M : 'M[C]_m) phi :
  ~ (M \is hermsymmx /\ psdmx M) ->
  (forall i j, xderives G (wrap D (XBase (IpJ (u i) (u j) (M i j))))) ->
  xderives G (wrap D phi).
Proof. by move=> HM H; apply: xd_under (XR_Gram u phi HM) _ => _ [i [j ->]]. Qed.

End XDerived.

(** The rules extend [crules]: a context of [dlang] is a context of
    [xlang], and a derivation by [crules] is a derivation by BASE. *)
Definition xctx_of (G : ctx) : xctx := @Context xlang (cvar G) (chyp G).

Lemma cderives_x (G : ctx) (phi : judg (cvar G)) :
  cderives G phi -> xderives (xctx_of G) (XBase phi).
Proof.
move=> H; rewrite -[phi]jsubst_var.
apply: (xd_cut (G := xctx_of G) (D := [::]) (theta := Var)) H => y y' c Hc.
exact: (xd_hyp (G := xctx_of G) [::] Hc).
Qed.

(** ** Completeness *)

Section Completeness.

Variables (X : finType) (hyp : X -> X -> C -> Prop).

(** A context over finitely many variables. *)
Definition fin_ctx : xctx := @Context xlang X hyp.

Local Notation G := fin_ctx.

Implicit Types (D : seq (kterm X * kterm X * C)) (g : X -> X -> C).

(** The conditions [<x|y> = g x y] for the pairs of [l]. *)
Definition conds (l : seq (X * X)) g : seq (kterm X * kterm X * C) :=
  [seq (kvar p.1, kvar p.2, g p.1 p.2) | p <- l].

(** SPLIT on every pair of [l]: [φ] is derivable under [D] when it is
    derivable under [D] and [<x|y> = g x y], [(x, y) ∈ l], for every [g]. *)
Lemma split_all D (l : seq (X * X)) (phi : xjudg X) : uniq l ->
  (forall g, xderives G (wrap D (wrap (conds l g) phi))) ->
  xderives G (wrap D phi).
Proof.
elim: l D => [|[x0 y0] l IH] D /=; first by move=> _ H; exact: H (fun _ _ => 0).
case/andP=> pl Hu H; apply: (xd_split (G := G) (D := D) (a := kvar x0) (b := kvar y0)) => c.
rewrite -[XCond _ _ _ _]/(wrap [:: (kvar x0, kvar y0, c)] phi) -wrap_cat.
apply: IH Hu _ => g; rewrite wrap_cat.
pose g' x y := if (x, y) == (x0, y0) then c else g x y.
have Hl : conds l g' = conds l g.
  rewrite /conds; apply/eq_in_map => -[x y] /= Hxy; rewrite /g'.
  by case: eqP => // Exy; rewrite -Exy Hxy in pl.
by have := H g'; rewrite /= /g' eqxx -/(g' _ _) Hl.
Qed.

Variable g : X -> X -> C.

Local Notation m := #|X|.

(** The matrix of the case [g], over the indices ['I_#|X|]. *)
Definition gmx : 'M[C]_m := \matrix_(i, j) g (enum_val i) (enum_val j).

(** [D] contains the conditions of the case [g]. *)
Definition full D :=
  forall x y, xderives G (wrap D (XBase (IpJ (kvar x) (kvar y) (g x y)))).

Lemma in_split (T : eqType) (s : seq T) z :
  z \in s -> exists s1 s2, s = s1 ++ z :: s2.
Proof.
elim: s => // w s IH; rewrite inE => /orP [/eqP -> | /IH [s1 [s2 ->]]].
  by exists [::], s.
by exists (w :: s1), s2.
Qed.

Lemma full_conds : full (conds (enum {: X * X}) g).
Proof.
move=> x y; have : (x, y) \in enum {: X * X} by rewrite mem_enum.
case/in_split => l1 [l2 ->]; rewrite /conds map_cat /=.
exact: (xd_assume (G := G)).
Qed.

Lemma full_cat D E : full D -> full (D ++ E).
Proof. by move=> H x y; rewrite wrap_cat; apply: xd_weaken. Qed.

(** [x ↦ e_x] moves terms over ['I_#|X|] back to terms over [X]. *)
Definition back (i : 'I_m) : kterm X := kvar (enum_val i).
Definition forth (x : X) : kterm 'I_m := kvar (enum_rank x).

Lemma back_forth_term (a : kterm X) : subst_term back (subst_term forth a) = a.
Proof.
rewrite subst_term_comp (eq_subst_term (sigma' := Var)) ?subst_term_var //.
by move=> x; rewrite /subst_comp /= /back enum_rankK.
Qed.

Lemma back_forth (psi : judg X) : jsubst back (jsubst forth psi) = psi.
Proof.
rewrite jsubst_comp.
have -> : (fun x => subst_term back (forth x)) = Var.
  by apply: functional_extensionality => x; rewrite /= /back enum_rankK.
exact: jsubst_var.
Qed.

(** A case whose values are positive semidefinite and agree with [Γ]. *)
Hypotheses (g_herm : gmx \is hermsymmx) (g_psd : psdmx gmx)
  (g_hyp : forall x y c, hyp x y c -> c = g x y).

(** Its spanning model is a model of [Γ]. *)
Definition gi (x : X) := gvec gmx (enum_rank x).

Lemma gi_preserves : preserves (G := G) (M := xmodel #|gpos gmx|) gi.
Proof.
move=> x y c /g_hyp ->; rewrite /= /gi.
have := @interp_preserves _ _ _ (gmodel g_herm g_psd) (enum_rank x) (enum_rank y)
  (gmx (enum_rank x) (enum_rank y)) erefl.
by rewrite /= /gmx mxE !enum_rankK.
Qed.

Definition gint := Interpretation gi_preserves.

Lemma kev_gi (a : kterm X) : kev gi a = kev (gvec gmx) (subst_term forth a).
Proof. by rewrite kev_subst. Qed.

(** The hypotheses of the context [Γ'] of the case hold under [D]. *)
Lemma full_gram D : full D -> forall i j c, chyp (gram_ctx gmx) i j c ->
  xderives G (wrap D (XBase (IpJ (back i) (back j) c))).
Proof. by move=> HD i j c /= ->; rewrite /gmx mxE; exact: HD. Qed.

(** Under conditions [D] of the case, every judgment that holds in its
    spanning model is derivable. *)
Lemma reduce (phi : xjudg X) D : full D -> xsat gi phi -> xderives G (wrap D phi).
Proof.
elim: phi D => [psi | a b c phi IH] D HD /=.
- (* Theorem 8 for the context of the case, and cut *)
  move=> Hpsi; rewrite -[psi]back_forth; apply: xd_cut (full_gram HD) _.
  by apply: (gram_complete_at g_herm g_psd); apply/dsat_subst.
- (* a condition that holds in the spanning model is assumed; one that
     does not contradicts the value derivable by Theorem 8, by NEQ *)
  rewrite -[XCond _ _ _ _]/(wrap [:: (a, b, c)] phi) -wrap_cat => Hphi.
  have HD' := full_cat [:: (a, b, c)] HD.
  case: (eqVneq (cdot (kev gi a) (kev gi b)) c) => [E | neq].
    by apply: IH HD' (Hphi E).
  apply: (xd_neq (G := G)) neq _ (xd_assume (G := G) D [::] a b c).
  have := xd_cut (full_gram HD')
    (gram_ip (gmodel g_herm g_psd) (subst_term forth a) (subst_term forth b)).
  by rewrite /= !back_forth_term -!kev_gi.
Qed.

End Completeness.

(** Every judgment that holds in every model of a context over finitely
    many variables is derivable from it. *)
Theorem xcomplete (X : finType) (hyp : X -> X -> C -> Prop) (phi : xjudg X) :
  xconsequence (fin_ctx hyp) phi -> xderives (fin_ctx hyp) phi.
Proof.
move=> Hphi; apply: (split_all (D := [::]) (enum_uniq {: X * X})) => g.
have HD := @full_conds X hyp g; set D := conds _ g in HD *.
rewrite [wrap [::] _]/=.
(* NEQ: the case contradicts a hypothesis of [Γ] *)
case: (pselect (exists x y c, hyp x y c /\ c != g x y)) => [[x [y [c [Hc neq]]]] | Hcons].
  exact: (xd_neq (G := fin_ctx hyp)) neq (xd_hyp (G := fin_ctx hyp) D Hc) (HD x y).
(* GRAM: the values of the case are not a Gram matrix *)
case: (pselect (gmx g \is hermsymmx /\ psdmx (gmx g))) => [[Hh Hp] | Hgram]; last first.
  apply: (xd_gram (G := fin_ctx hyp) (D := D) (u := @back X) phi Hgram) => i j.
  by rewrite /gmx mxE; exact: HD.
(* otherwise the spanning model of the case is a model of [Γ] *)
have Hhyp x y c : hyp x y c -> c = g x y.
  move=> Hc; apply/eqP; apply/negPn/negP => neq; apply: Hcons.
  by exists x, y, c.
have H := Hphi _ (gint Hh Hp Hhyp).
by apply: (reduce (hyp := hyp) Hh Hp HD); exact: H.
Qed.

Corollary xcompleteP (X : finType) (hyp : X -> X -> C -> Prop) (phi : xjudg X) :
  xderives (fin_ctx hyp) phi <-> xconsequence (fin_ctx hyp) phi.
Proof. by split; [exact: xsound | exact: xcomplete]. Qed.

(** ** Example *)

(** [<x|x> = 1, <y|y> = 1 ⊢ [x] =_{1/2} [y]]: SPLIT on [<x|y> = c], and in
    each case DIRAC gives the index [1/2 (1 - |c|^2) <= 1/2]. *)
Definition xctx_units : xctx := @Context xlang xy (fun a b c => a = b /\ c = 1).

Example xunits_half :
  xderives xctx_units (XBase (SQEqJ (2^-1)%R (sket x) (sket y))).
Proof.
apply: (xd_split (G := xctx_units) (D := [::]) (a := x) (b := y)) => c.
rewrite -[XCond _ _ _ _]/(wrap [:: (x, y, c)] (XBase (SQEqJ (2^-1)%R (sket x) (sket y)))).
have le : dirac_idx c <= 2^-1.
  rewrite dirac_idxE -[X in (_ <= X)%R]mulr1 ler_wpM2l ?invr_ge0 ?ler0n //.
  by rewrite lerBlDr lerDl nsq_ge0.
apply: (xd_base (G := xctx_units) (CR_Max (sket x) (sket y) le)) => _ <-.
apply: (xd_base (G := xctx_units) (CR_Dirac x y c)) => _ [-> | -> | ->].
- exact: xd_hyp.
- exact: xd_hyp.
- exact: (xd_assume (G := xctx_units) [::] [::]).
Qed.
