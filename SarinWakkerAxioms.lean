/-!
# Non-Separable Rationality: Cardinality Phase Transitions, Order-Theoretic Duality,
# and Minimal Axiomatizations of Ambiguous Choice

A complete, self-contained, zero-dependency Lean 4 formalization accompanying our paper
*Non-Separable Rationality: Cardinality Phase Transitions, Order-Theoretic Duality,
and Minimal Axiomatizations of Ambiguous Choice*. All 32 audited top-level theorems
compile with exit code 0, zero errors, zero warnings, and zero `sorryAx`, depending
solely on Lean's three standard logical axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Table of Contents (32 Audited Theorems)

1. **Model-Independent Global Monotonicity & P3 Redundancy at `|C/~| ≥ 3`** (Theorem 1):
   - `SWSpace.P3a_from_preorder_P4_P5three_P7step3`: Global weak monotonicity (`P3a`)
     from Preorder + `P4` + `P5_ThreeConseq` + `P7_Step3` (zero completeness, zero `P2`, zero `P6`).
   - `SWSpace.P3b_strict_from_preorder_P2_P4_P5three_P7step3`: Strict-form `P3b` adding `P2`
     (still zero completeness and zero `P6`).
   - `SWSpace.P3_redundant_in_SW92`: Full `P3` redundancy in Sarin & Wakker (1992, Theorem 3.1).

2. **Sub-Threshold Characterization & Non-Redundancy at `|C/~| = 2`** (Theorem 2 & Example 1):
   - `SWSpace.two_conseq_prob_calibrated_suff`: Full sufficiency of probability-calibrated
     set functions `v : A → [0, 1]` (zero monotonicity on `A \ A^ua`) for `{P1, P2, P4, P5, P6, P7}`.
   - `SWSpace.two_conseq_qual_prob_and_fine_on_UA`: Qualitative probability and fineness on `A^ua`
     from `{P1, P2, P5, P6, P7}` at `|C/~| = 2` (necessity core).
   - `P3_not_redundant_two_conseq`: Explicit polynomial non-monotonic capacity `ψ(x, y)` on
     `Bool × (Nat → Bool)` satisfying `{P1, P2, P4, P5, P6, P7}` while violating `P3a`.

3. **Granular Completeness–Connectedness–Transitivity Duality & Savage + P6 Resolution** (Theorem 3):
   - `SWSpace.Savage_P3_of_complete_no_trans` & `SWSpace.Savage_P3_of_constComplete_no_trans`:
     Hartmann (2020) sharpened to *consequence completeness* alone (zero act completeness, zero transitivity).
   - `SWSpace.Savage_P3b_strict_of_preorder_connected`: *Consequence connectedness* + transitivity
     eliminates completeness entirely in Savage (1954).
   - `countermodel_Savage_drop_Complete_breaks_P3b` (CM10, finite 2-state) &
     `countermodel_Savage_with_P6_drop_Complete_breaks_P3b` (**CM11**, atomless coin space with
     **full Savage P6 restored**, plus `P2^Sav, P4^Sav, P4*, P5_ge3, P7^Sav, P7^Sav_Cond, P3a`,
     breaking both verbatim and strict-form `P3b^Sav`).
   - `countermodel_drop_P1_Trans_breaks_P3` (CM9): 27-act finite cycle proving transitivity is
     indispensable for CEU P3 redundancy (5,832 triples exhaustively kernel-checked).

4. **Cross-Model Taxonomy: Machina–Schmeidler (1992) & Gilboa (1987)** (Theorems 4–5 & Remark 1):
   - `SWSpace.MS_P3_of_constComplete_indiffSub`: Unconditional strict-premise `P3a` from
     `P1_Refl + P4* + P7^Sav`, and full `P3` under `P1_ConstComplete + IndiffSub`.
   - `countermodel_MS_indiffSub_independent` (CM12): Strict independence of `IndiffSub` from
     `P1 + P4* + P5 + P7^Sav + P7^Sav_Cond`.
   - `SWSpace.Gilboa_P2_com_tautology_on_bool` & `P3_not_redundant_two_conseq_with_Gilboa_P2com`:
     6-pair mutually comonotonic STP (`Gilboa_P2_com`) is a tautology at `|C/~| = 2`, giving
     Gilboa (1987) the exact same `|C/~| = 3` phase transition as Sarin & Wakker (1992).
   - `gilboa_5pair_comonotonic_STP_fails_for_unanimity_CEU` (Remark 1): Standard monotone
     unanimity CEU satisfies full 6-pair `Gilboa_P2_com` yet violates 5-pair (and hence 4-pair)
     comonotonic STP on `f = (2,0), g = (1,0), h = (0,1), h' = (0,2)`.

5. **Minimality of `S_6` & Weakened Dominance Recovery** (Theorems 6–7, Proposition 1):
   - Six independence countermodels (`countermodel_drop_P1`, `P2`, `P4`, `P5`, `P6`, `P7`: CM1–CM6).
   - Act-level nontriviality `P5w` (`P5w_implies_P5_under_P1_P7`) & two sharp CEU boundaries (CM7, CM8).
   - Telescoping P6–P2 recovery under strict-premise `P7w` (`ePref_ge_empty_of_P7w`,
     `ePref_le_univ_of_P7w`, `P7_for_UA_target_of_P7w`, `P3_UA_of_P7w`,
     `P7_and_P3_of_P7w_and_uaEquiv`, `P7_of_P7w_and_orderDense`).

Zero external dependencies, zero `sorry`s, zero custom axioms.
-/

namespace SarinWakkerAxioms

/-! ## Part I: Exact Abstract Framework of Sarin & Wakker (1992, Section 2–3) -/

/-- Pointwise splicing of two acts `f` on `A` and `g` on `Aᶜ`. -/
noncomputable def spliceFn {S C : Type} (f : S → C) (A : S → Prop) (g : S → C) : S → C :=
  fun s => @ite C (A s) (Classical.propDecidable (A s)) (f s) (g s)

/-- A Sarin–Wakker decision structure `(S, A, A_ua, C, F, F_ua)` with exact measurability closure. -/
structure SWSpace where
  S : Type
  s0 : S
  C : Type
  isEvent : (S → Prop) → Prop
  isUAEvent : (S → Prop) → Prop
  ua_sub : ∀ A, isUAEvent A → isEvent A
  ua_empty : isUAEvent (fun _ => False)
  ua_univ : isUAEvent (fun _ => True)
  ua_compl : ∀ A, isUAEvent A → isUAEvent (fun s => ¬ A s)
  ua_inter : ∀ A B, isUAEvent A → isUAEvent B → isUAEvent (fun s => A s ∧ B s)
  ua_union : ∀ A B, isUAEvent A → isUAEvent B → isUAEvent (fun s => A s ∨ B s)
  ev_compl : ∀ A, isEvent A → isEvent (fun s => ¬ A s)
  ev_inter : ∀ A B, isEvent A → isEvent B → isEvent (fun s => A s ∧ B s)
  ev_union : ∀ A B, isEvent A → isEvent B → isEvent (fun s => A s ∨ B s)
  isAct : (S → C) → Prop
  isUAAct : (S → C) → Prop
  uaAct_sub : ∀ f, isUAAct f → isAct f
  const_uaAct : ∀ α : C, isUAAct (fun _ => α)
  splice_act : ∀ f g A, isAct f → isAct g → isEvent A → isAct (spliceFn f A g)
  splice_uaAct : ∀ f g A, isUAAct f → isUAAct g → isUAEvent A → isUAAct (spliceFn f A g)

namespace SWSpace

variable (W : SWSpace)

def constAct (α : W.C) : W.S → W.C := fun _ => α

noncomputable abbrev splice (f : W.S → W.C) (A : W.S → Prop) (g : W.S → W.C) : W.S → W.C :=
  spliceFn f A g

theorem splice_pos (f g : W.S → W.C) (A : W.S → Prop) {s : W.S} (h : A s) :
    W.splice f A g s = f s := by
  unfold splice spliceFn; exact if_pos h

theorem splice_neg (f g : W.S → W.C) (A : W.S → Prop) {s : W.S} (h : ¬ A s) :
    W.splice f A g s = g s := by
  unfold splice spliceFn; exact if_neg h

theorem isAct_splice {f g A} (hf : W.isAct f) (hg : W.isAct g) (hA : W.isEvent A) :
    W.isAct (W.splice f A g) := W.splice_act f g A hf hg hA

theorem isUAAct_splice {f g A} (hf : W.isUAAct f) (hg : W.isUAAct g) (hA : W.isUAEvent A) :
    W.isUAAct (W.splice f A g) := W.splice_uaAct f g A hf hg hA

theorem ev_empty : W.isEvent (fun _ => False) := W.ua_sub _ W.ua_empty
theorem ev_univ : W.isEvent (fun _ => True) := W.ua_sub _ W.ua_univ
theorem const_act (α : W.C) : W.isAct (W.constAct α) := W.uaAct_sub _ (W.const_uaAct α)

theorem splice_eq_left {f g : W.S → W.C} : W.splice f (fun _ => True) g = f := by
  funext s; exact W.splice_pos f g (fun _ => True) trivial

theorem splice_eq_right {f g : W.S → W.C} : W.splice f (fun _ => False) g = g := by
  funext s; exact W.splice_neg f g (fun _ => False) (fun h => h)

/-- Preference relation on acts `S → C`. -/
abbrev Pref := (W.S → W.C) → (W.S → W.C) → Prop

def strict (R : W.Pref) (f g : W.S → W.C) : Prop := R f g ∧ ¬ R g f
def indiff (R : W.Pref) (f g : W.S → W.C) : Prop := R f g ∧ R g f

/-- Induced preference on consequences via constant acts (Sarin & Wakker, 1992, p. 1259). -/
def cPref (R : W.Pref) (α β : W.C) : Prop := R (W.constAct α) (W.constAct β)
def cStrict (R : W.Pref) (α β : W.C) : Prop := W.strict R (W.constAct α) (W.constAct β)

/-- Cumulative consequence sets (upward-closed subsets of `C`, p. 1259). -/
def IsCumSet (R : W.Pref) (E : W.C → Prop) : Prop :=
  ∀ α β : W.C, E α → W.cPref R β α → E β

/-- Induced qualitative likelihood relation `A ≽_ℓ B` on events (p. 1259). -/
def ePref (R : W.Pref) (A B : W.S → Prop) : Prop :=
  ∃ α β : W.C, W.cStrict R α β ∧
    R (W.splice (W.constAct α) A (W.constAct β)) (W.splice (W.constAct α) B (W.constAct β))

/-- Null unambiguous event (p. 1259): `f A h ~ g A h` for all `f, g, h ∈ F_ua`. -/
def IsNullUA (R : W.Pref) (A : W.S → Prop) : Prop :=
  ∀ f g h, W.isUAAct f → W.isUAAct g → W.isUAAct h →
    W.indiff R (W.splice f A h) (W.splice g A h)

/-- `f`-convex event (Gilboa, 1987; Sarin & Wakker, 1992, p. 1261). -/
def IsFConvex (R : W.Pref) (f : W.S → W.C) (A : W.S → Prop) : Prop :=
  ∀ s s' s'' : W.S, A s → A s'' →
    W.cPref R (f s) (f s') → W.cPref R (f s') (f s'') → A s'

/-- An act has at most 3 consequence values (step act with ≤ 3 outcomes). -/
def AtMost3Vals (f : W.S → W.C) : Prop :=
  ∃ a b c : W.C, ∀ s : W.S, f s = a ∨ f s = b ∨ f s = c

/-! ### Verbatim Formalization of Sarin & Wakker's (1992, p. 1261) Postulates P1–P7 -/

def P1_Refl (R : W.Pref) : Prop :=
  ∀ f, W.isAct f → R f f

def P1_Trans (R : W.Pref) : Prop :=
  ∀ f g h, W.isAct f → W.isAct g → W.isAct h → R f g → R g h → R f h

def P1_Complete (R : W.Pref) : Prop :=
  ∀ f g, W.isAct f → W.isAct g → R f g ∨ R g f

def P1_WeakOrder (R : W.Pref) : Prop :=
  W.P1_Complete R ∧ W.P1_Trans R

theorem P1_refl_of_complete {R : W.Pref} (hc : W.P1_Complete R) : W.P1_Refl R := fun f hf =>
  match hc f f hf hf with | Or.inl h => h | Or.inr h => h

/-- Postulate P2 (Sure-Thing Principle for Unambiguous Acts, p. 1261). -/
def P2_UnambigSTP (R : W.Pref) : Prop :=
  ∀ A f g h h',
    W.isUAAct (W.splice f A h) → W.isUAAct (W.splice g A h) →
    W.isUAAct (W.splice f A h') → W.isUAAct (W.splice g A h') →
    (R (W.splice f A h) (W.splice g A h) ↔ R (W.splice f A h') (W.splice g A h'))

/-- Postulate P3, Sentence 1 (Global Weak Eventwise Monotonicity, p. 1261). -/
def P3a_WeakMono (R : W.Pref) : Prop :=
  ∀ A f α β, W.isEvent A → W.isAct f → W.cPref R α β →
    R (W.splice (W.constAct α) A f) (W.splice (W.constAct β) A f)

/-- Postulate P3, Sentence 2 (Strict Unambiguous Monotonicity on Non-Null Events, p. 1261). -/
def P3b_StrictUAMono (R : W.Pref) : Prop :=
  ∀ A f α β, W.isUAEvent A → ¬ W.IsNullUA R A → W.isUAAct f →
    R (W.splice (W.constAct α) A f) (W.splice (W.constAct β) A f) → W.cPref R α β

/-- Contrapositive strict form of P3b (`α ≻ β → α A f ≻ β A f`), equivalent to `P3b_StrictUAMono` under Completeness. -/
def P3b_StrictForm (R : W.Pref) : Prop :=
  ∀ A f α β, W.isUAEvent A → ¬ W.IsNullUA R A → W.isUAAct f →
    W.cStrict R α β → W.strict R (W.splice (W.constAct α) A f) (W.splice (W.constAct β) A f)

/-- Sentence 1 of P3 restricted to unambiguous events and unambiguous acts. -/
def P3a_UAMono (R : W.Pref) : Prop :=
  ∀ A f α β, W.isUAEvent A → W.isUAAct f → W.cPref R α β →
    R (W.splice (W.constAct α) A f) (W.splice (W.constAct β) A f)

/-- Full Postulate P3 (both sentences of Sarin & Wakker, 1992, p. 1261). -/
def P3_Full (R : W.Pref) : Prop := W.P3a_WeakMono R ∧ W.P3b_StrictUAMono R

/-- Measurability compatibility: cumulative sets pull back to events (and UA events for UA acts). -/
def CumMeasurable (R : W.Pref) : Prop :=
  (∀ f E, W.isAct f → W.IsCumSet R E → W.isEvent (fun s => E (f s))) ∧
  (∀ f E, W.isUAAct f → W.IsCumSet R E → W.isUAEvent (fun s => E (f s)))

/-- Postulate P4 (Cumulative Dominance, p. 1261). -/
def P4_CumDom (R : W.Pref) : Prop :=
  ∀ f g, W.isAct f → W.isAct g →
    (∀ E, W.IsCumSet R E → W.ePref R (fun s => E (f s)) (fun s => E (g s))) →
    R f g

/-- Postulate P5 (Nontriviality, p. 1261). -/
def P5_Nontriv (R : W.Pref) : Prop :=
  ∃ α β : W.C, W.cStrict R α β

/-- Three strictly ordered consequences (Observation 3.4 richness condition, p. 1263). -/
def P5_ThreeConseq (R : W.Pref) : Prop :=
  ∃ α β γ : W.C, W.cStrict R α β ∧ W.cStrict R β γ

/-- Weakened P5w (Act-level Nontriviality, cf. Frahm & Hartmann, 2025). -/
def P5w_ActNontriv (R : W.Pref) : Prop :=
  ∃ f g, W.isAct f ∧ W.isAct g ∧ W.strict R f g

/-- Finite partition of `S` into unambiguous events. -/
def IsUAPartition (m : Nat) (P : Fin m → W.S → Prop) : Prop :=
  (∀ j, W.isUAEvent (P j)) ∧
  (∀ s : W.S, ∃ j : Fin m, P j s) ∧
  (∀ j k s, P j s → P k s → j = k)

/-- Postulate P6 (Fineness of the Unambiguous Events, p. 1261). -/
def P6_Fineness (R : W.Pref) : Prop :=
  ∀ (α : W.C) f g, W.isUAAct f → W.isAct g →
    (W.strict R f g → ∃ (m : Nat) (P : Fin m → W.S → Prop), W.IsUAPartition m P ∧
      ∀ j, W.strict R (W.splice (W.constAct α) (P j) f) g) ∧
    (W.strict R g f → ∃ (m : Nat) (P : Fin m → W.S → Prop), W.IsUAPartition m P ∧
      ∀ j, W.strict R g (W.splice (W.constAct α) (P j) f))

/-- Postulate P7 (Gilboa–Sarin–Wakker Dominance, p. 1261). -/
def P7_GSW (R : W.Pref) : Prop :=
  ∀ f g A, W.isAct f → W.isAct g → W.isEvent A → (∃ s, A s) → W.IsFConvex R f A →
    ((∀ s, A s → R (W.splice (W.constAct (f s)) A f) g) → R f g) ∧
    ((∀ s, A s → R g (W.splice (W.constAct (f s)) A f)) → R g f)

/-- Weakened P7 restricted to acts with at most 3 consequence values. -/
def P7_Step3 (R : W.Pref) : Prop :=
  ∀ f g A, W.isAct f → W.AtMost3Vals f → W.isAct g → W.isEvent A → (∃ s, A s) → W.IsFConvex R f A →
    ((∀ s, A s → R (W.splice (W.constAct (f s)) A f) g) → R f g) ∧
    ((∀ s, A s → R g (W.splice (W.constAct (f s)) A f)) → R g f)

/-- Weakened P7w (Strict-Premise Gilboa–Sarin–Wakker Dominance). -/
def P7w_StrictGSW (R : W.Pref) : Prop :=
  ∀ f g A, W.isAct f → W.isAct g → W.isEvent A → (∃ s, A s) → W.IsFConvex R f A →
    ((∀ s, A s → W.strict R (W.splice (W.constAct (f s)) A f) g) → R f g) ∧
    ((∀ s, A s → W.strict R g (W.splice (W.constAct (f s)) A f)) → R g f)

theorem P7_implies_P7_Step3 {R : W.Pref} (h7 : W.P7_GSW R) : W.P7_Step3 R :=
  fun f g A hf _ hg hA hne hconv => h7 f g A hf hg hA hne hconv

theorem P7_implies_P7w {R : W.Pref} (h7 : W.P7_GSW R) : W.P7w_StrictGSW R :=
  fun f g A hf hg hA hne hconv =>
    ⟨fun hall => (h7 f g A hf hg hA hne hconv).1 (fun s hs => (hall s hs).1),
     fun hall => (h7 f g A hf hg hA hne hconv).2 (fun s hs => (hall s hs).1)⟩

theorem P5_implies_P5w {R : W.Pref} (h5 : W.P5_Nontriv R) : W.P5w_ActNontriv R :=
  let ⟨α, β, hst⟩ := h5
  ⟨W.constAct α, W.constAct β, W.const_act α, W.const_act β, hst⟩

/-! ## Part II: Stage 1A — Redundancy of Postulate P3 (Without Completeness or P6!) -/

theorem cStrict_trans {R : W.Pref} (htr : W.P1_Trans R) {α β γ : W.C}
    (h1 : W.cStrict R α β) (h2 : W.cStrict R β γ) : W.cStrict R α γ :=
  ⟨htr _ _ _ (W.const_act α) (W.const_act β) (W.const_act γ) h1.1 h2.1,
   fun hga => h1.2 (htr _ _ _ (W.const_act β) (W.const_act γ) (W.const_act α) h2.1 hga)⟩

theorem ePref_refl {R : W.Pref} (hrefl : W.P1_Refl R) (h5 : W.P5_Nontriv R)
    {A : W.S → Prop} (hA : W.isEvent A) : W.ePref R A A := by
  let ⟨α, β, hst⟩ := h5
  exact ⟨α, β, hst, hrefl _ (W.splice_act _ _ A (W.const_act α) (W.const_act β) hA)⟩

/-- Consistency of `ePref` (Savage's P4) follows directly from `P1_Refl + P4 + P5`. -/
theorem ePref_to_bet {R : W.Pref} (hrefl : W.P1_Refl R) (h4 : W.P4_CumDom R) (h5 : W.P5_Nontriv R)
    {A B : W.S → Prop} (hA : W.isEvent A) (hB : W.isEvent B) (hAB : W.ePref R A B)
    {α β : W.C} (hαβ : W.cStrict R α β) :
    R (W.splice (W.constAct α) A (W.constAct β)) (W.splice (W.constAct α) B (W.constAct β)) := by
  apply h4
  · exact W.splice_act _ _ A (W.const_act α) (W.const_act β) hA
  · exact W.splice_act _ _ B (W.const_act α) (W.const_act β) hB
  · intro E hE
    by_cases hα : E α
    · by_cases hβ : E β
      · have h1 : (fun s => E (W.splice (W.constAct α) A (W.constAct β) s)) = (fun _ => True) := by
          funext s; apply propext; constructor
          · intro _; trivial
          · intro _; by_cases hs : A s
            · rw [W.splice_pos _ _ _ hs]; exact hα
            · rw [W.splice_neg _ _ _ hs]; exact hβ
        have h2 : (fun s => E (W.splice (W.constAct α) B (W.constAct β) s)) = (fun _ => True) := by
          funext s; apply propext; constructor
          · intro _; trivial
          · intro _; by_cases hs : B s
            · rw [W.splice_pos _ _ _ hs]; exact hα
            · rw [W.splice_neg _ _ _ hs]; exact hβ
        rw [h1, h2]; exact W.ePref_refl hrefl h5 W.ev_univ
      · have h1 : (fun s => E (W.splice (W.constAct α) A (W.constAct β) s)) = A := by
          funext s; apply propext; constructor
          · intro hs; apply Classical.byContradiction; intro hna
            rw [W.splice_neg _ _ _ hna] at hs; exact hβ hs
          · intro hs; rw [W.splice_pos _ _ _ hs]; exact hα
        have h2 : (fun s => E (W.splice (W.constAct α) B (W.constAct β) s)) = B := by
          funext s; apply propext; constructor
          · intro hs; apply Classical.byContradiction; intro hnb
            rw [W.splice_neg _ _ _ hnb] at hs; exact hβ hs
          · intro hs; rw [W.splice_pos _ _ _ hs]; exact hα
        rw [h1, h2]; exact hAB
    · have hβ : ¬ E β := fun h => hα (hE β α h hαβ.1)
      have h1 : (fun s => E (W.splice (W.constAct α) A (W.constAct β) s)) = (fun _ => False) := by
        funext s; apply propext; constructor
        · intro hs; by_cases ha : A s
          · rw [W.splice_pos _ _ _ ha] at hs; exact hα hs
          · rw [W.splice_neg _ _ _ ha] at hs; exact hβ hs
        · intro h; exact False.elim h
      have h2 : (fun s => E (W.splice (W.constAct α) B (W.constAct β) s)) = (fun _ => False) := by
        funext s; apply propext; constructor
        · intro hs; by_cases hb : B s
          · rw [W.splice_pos _ _ _ hb] at hs; exact hα hs
          · rw [W.splice_neg _ _ _ hb] at hs; exact hβ hs
        · intro h; exact False.elim h
      rw [h1, h2]; exact W.ePref_refl hrefl h5 W.ev_empty

theorem ePref_trans {R : W.Pref} (hrefl : W.P1_Refl R) (htr : W.P1_Trans R)
    (h4 : W.P4_CumDom R) (h5 : W.P5_Nontriv R)
    {A B C : W.S → Prop} (hA : W.isEvent A) (hB : W.isEvent B) (hC : W.isEvent C)
    (h1 : W.ePref R A B) (h2 : W.ePref R B C) : W.ePref R A C := by
  let ⟨α, β, hst⟩ := h5
  have b1 := W.ePref_to_bet hrefl h4 h5 hA hB h1 hst
  have b2 := W.ePref_to_bet hrefl h4 h5 hB hC h2 hst
  exact ⟨α, β, hst, htr _ _ _
    (W.splice_act _ _ A (W.const_act α) (W.const_act β) hA)
    (W.splice_act _ _ B (W.const_act α) (W.const_act β) hB)
    (W.splice_act _ _ C (W.const_act α) (W.const_act β) hC) b1 b2⟩

/-- Bounds `C ≽_ℓ ∅` and `S ≽_ℓ D` from `P1_Refl + P5 + P7_Step3` (on `A = S`). -/
theorem ePref_ge_empty {R : W.Pref} (hrefl : W.P1_Refl R) (h5 : W.P5_Nontriv R)
    (h7 : W.P7_Step3 R) {C : W.S → Prop} (hC : W.isEvent C) :
    W.ePref R C (fun _ => False) := by
  let ⟨α, γ, hαγ⟩ := h5
  let f := W.splice (W.constAct α) C (W.constAct γ)
  have hf : W.isAct f := W.splice_act _ _ C (W.const_act α) (W.const_act γ) hC
  have h3 : W.AtMost3Vals f := ⟨α, γ, γ, fun s => by
    by_cases hs : C s
    · left; exact W.splice_pos _ _ _ hs
    · right; left; exact W.splice_neg _ _ _ hs⟩
  have hres : R f (W.constAct γ) :=
    (h7 f (W.constAct γ) (fun _ => True) hf h3 (W.const_act γ) W.ev_univ ⟨W.s0, trivial⟩
      (fun _ _ _ _ _ _ _ => trivial)).1 (fun s _ => by
        rw [W.splice_eq_left]; dsimp only [f]
        by_cases hs : C s
        · rw [W.splice_pos _ _ _ hs]; exact hαγ.1
        · rw [W.splice_neg _ _ _ hs]; exact hrefl _ (W.const_act γ))
  refine ⟨α, γ, hαγ, ?_⟩
  rw [W.splice_eq_right]; exact hres

theorem ePref_le_univ {R : W.Pref} (hrefl : W.P1_Refl R) (h5 : W.P5_Nontriv R)
    (h7 : W.P7_Step3 R) {D : W.S → Prop} (hD : W.isEvent D) :
    W.ePref R (fun _ => True) D := by
  let ⟨α, γ, hαγ⟩ := h5
  let f := W.splice (W.constAct α) D (W.constAct γ)
  have hf : W.isAct f := W.splice_act _ _ D (W.const_act α) (W.const_act γ) hD
  have h3 : W.AtMost3Vals f := ⟨α, γ, γ, fun s => by
    by_cases hs : D s
    · left; exact W.splice_pos _ _ _ hs
    · right; left; exact W.splice_neg _ _ _ hs⟩
  have hres : R (W.constAct α) f :=
    (h7 f (W.constAct α) (fun _ => True) hf h3 (W.const_act α) W.ev_univ ⟨W.s0, trivial⟩
      (fun _ _ _ _ _ _ _ => trivial)).2 (fun s _ => by
        rw [W.splice_eq_left]; dsimp only [f]
        by_cases hs : D s
        · rw [W.splice_pos _ _ _ hs]; exact hrefl _ (W.const_act α)
        · rw [W.splice_neg _ _ _ hs]; exact hαγ.1)
  refine ⟨α, γ, hαγ, ?_⟩
  rw [W.splice_eq_left]; exact hres

/--
**Core Three-Tier Sandwich Lemma**:
Under `P1_Refl + P1_Trans + P4 + P5_ThreeConseq + P7_Step3` (NO Completeness, NO P2, NO P6!),
the qualitative likelihood relation `ePref` is monotonic with respect to set inclusion:
`D ⊆ C → C ≽_ℓ D`.
-/
theorem ePref_mono_of_three_conseq {R : W.Pref}
    (hrefl : W.P1_Refl R) (htr : W.P1_Trans R) (h4 : W.P4_CumDom R)
    (h53 : W.P5_ThreeConseq R) (h7 : W.P7_Step3 R)
    {D C : W.S → Prop} (hD : W.isEvent D) (hC : W.isEvent C) (hsub : ∀ s, D s → C s) :
    W.ePref R C D := by
  let ⟨α, β, γ, hαβ, hβγ⟩ := h53
  have hαγ : W.cStrict R α γ := W.cStrict_trans htr hαβ hβγ
  have h5 : W.P5_Nontriv R := ⟨α, γ, hαγ⟩
  -- Edge cases: D empty or C \ D empty (so C = D)
  by_cases hDne : ∃ s, D s
  · by_cases hDiff : ∃ s, C s ∧ ¬ D s
    · -- Main case: both `C` and `S \ D` are nonempty!
      -- Define three-tier act `f`: `α` on `D`, `β` on `C \ D`, `γ` on `S \ C`.
      let f := W.splice (W.constAct α) D (W.splice (W.constAct β) C (W.constAct γ))
      have hf : W.isAct f := W.splice_act _ _ D (W.const_act α)
        (W.splice_act _ _ C (W.const_act β) (W.const_act γ) hC) hD
      have h3 : W.AtMost3Vals f := ⟨α, β, γ, fun s => by
        dsimp only [f]
        by_cases hd : D s
        · left; exact W.splice_pos _ _ _ hd
        · rw [W.splice_neg _ _ _ hd]
          by_cases hc : C s
          · right; left; exact W.splice_pos _ _ _ hc
          · right; right; exact W.splice_neg _ _ _ hc⟩
      let gD := W.splice (W.constAct α) D (W.constAct γ)
      let gC := W.splice (W.constAct α) C (W.constAct γ)
      have hgD : W.isAct gD := W.splice_act _ _ D (W.const_act α) (W.const_act γ) hD
      have hgC : W.isAct gC := W.splice_act _ _ C (W.const_act α) (W.const_act γ) hC
      -- Step 1: P7(i) on `A1 = S \ D` gives `R f gD`.
      have hA1 : W.isEvent (fun s => ¬ D s) := W.ev_compl D hD
      have hA1_ne : ∃ s, ¬ D s := let ⟨s, _, hnd⟩ := hDiff; ⟨s, hnd⟩
      have hA1_conv : W.IsFConvex R f (fun s => ¬ D s) := by
        intro s s' _ hns _ hle _ hd'
        have hfs_le_β : W.cPref R β (f s) := by
          dsimp only [f]; rw [W.splice_neg _ _ _ hns]
          by_cases hc : C s
          · rw [W.splice_pos _ _ _ hc]; exact hrefl _ (W.const_act β)
          · rw [W.splice_neg _ _ _ hc]; exact hβγ.1
        have hfs'_eq : f s' = α := W.splice_pos _ _ _ hd'
        rw [hfs'_eq] at hle
        exact hαβ.2 (htr _ _ _ (W.const_act β) (W.const_act (f s)) (W.const_act α) hfs_le_β hle)
      have hstep1 : R f gD :=
        (h7 f gD (fun s => ¬ D s) hf h3 hgD hA1 hA1_ne hA1_conv).1 (fun s hns => by
          by_cases hc : C s
          · -- `f s = β`, so `splice (const β) (S \ D) f = α D β`, and `α D β ≽ α D γ` by P4 + `S ≽_ℓ D`!
            have hfs : f s = β := by
              dsimp only [f]; rw [W.splice_neg _ _ _ hns, W.splice_pos _ _ _ hc]; rfl
            have heq : W.splice (W.constAct (f s)) (fun t => ¬ D t) f =
                W.splice (W.constAct α) D (W.constAct β) := by
              funext t
              by_cases hdt : D t
              · rw [W.splice_neg _ _ _ (fun h => h hdt), W.splice_pos _ _ _ hdt]
                exact W.splice_pos _ _ _ hdt
              · rw [W.splice_pos _ _ _ hdt, W.splice_neg _ _ _ hdt, hfs]
            rw [heq]
            apply h4 (W.splice (W.constAct α) D (W.constAct β)) gD
              (W.isAct_splice (W.const_act α) (W.const_act β) hD) hgD
            intro E hE
            by_cases hαE : E α
            · by_cases hβE : E β
              · by_cases hγE : E γ
                · have e1 : (fun t => E (W.splice (W.constAct α) D (W.constAct β) t)) = (fun _ => True) := by
                    funext t; apply propext; constructor
                    · intro _; trivial
                    · intro _; by_cases hdt : D t
                      · rw [W.splice_pos _ _ _ hdt]; exact hαE
                      · rw [W.splice_neg _ _ _ hdt]; exact hβE
                  have e2 : (fun t => E (gD t)) = (fun _ => True) := by
                    funext t; apply propext; constructor
                    · intro _; trivial
                    · intro _; dsimp only [gD]; by_cases hdt : D t
                      · rw [W.splice_pos _ _ _ hdt]; exact hαE
                      · rw [W.splice_neg _ _ _ hdt]; exact hγE
                  rw [e1, e2]; exact W.ePref_refl hrefl h5 W.ev_univ
                · have e1 : (fun t => E (W.splice (W.constAct α) D (W.constAct β) t)) = (fun _ => True) := by
                    funext t; apply propext; constructor
                    · intro _; trivial
                    · intro _; by_cases hdt : D t
                      · rw [W.splice_pos _ _ _ hdt]; exact hαE
                      · rw [W.splice_neg _ _ _ hdt]; exact hβE
                  have e2 : (fun t => E (gD t)) = D := by
                    funext t; apply propext; constructor
                    · intro ht; apply Classical.byContradiction; intro hndt
                      dsimp only [gD] at ht; rw [W.splice_neg _ _ _ hndt] at ht; exact hγE ht
                    · intro hdt; dsimp only [gD]; rw [W.splice_pos _ _ _ hdt]; exact hαE
                  rw [e1, e2]; exact W.ePref_le_univ hrefl h5 h7 hD
              · have hγE : ¬ E γ := fun h => hβE (hE γ β h hβγ.1)
                have e1 : (fun t => E (W.splice (W.constAct α) D (W.constAct β) t)) = D := by
                  funext t; apply propext; constructor
                  · intro ht; apply Classical.byContradiction; intro hndt
                    rw [W.splice_neg _ _ _ hndt] at ht; exact hβE ht
                  · intro hdt; rw [W.splice_pos _ _ _ hdt]; exact hαE
                have e2 : (fun t => E (gD t)) = D := by
                  funext t; apply propext; constructor
                  · intro ht; apply Classical.byContradiction; intro hndt
                    dsimp only [gD] at ht; rw [W.splice_neg _ _ _ hndt] at ht; exact hγE ht
                  · intro hdt; dsimp only [gD]; rw [W.splice_pos _ _ _ hdt]; exact hαE
                rw [e1, e2]; exact W.ePref_refl hrefl h5 hD
            · have hβE : ¬ E β := fun h => hαE (hE β α h hαβ.1)
              have hγE : ¬ E γ := fun h => hαE (hE γ α h hαγ.1)
              have e1 : (fun t => E (W.splice (W.constAct α) D (W.constAct β) t)) = (fun _ => False) := by
                funext t; apply propext; constructor
                · intro ht; by_cases hdt : D t
                  · rw [W.splice_pos _ _ _ hdt] at ht; exact hαE ht
                  · rw [W.splice_neg _ _ _ hdt] at ht; exact hβE ht
                · intro h; exact False.elim h
              have e2 : (fun t => E (gD t)) = (fun _ => False) := by
                funext t; apply propext; constructor
                · intro ht; dsimp only [gD] at ht; by_cases hdt : D t
                  · rw [W.splice_pos _ _ _ hdt] at ht; exact hαE ht
                  · rw [W.splice_neg _ _ _ hdt] at ht; exact hγE ht
                · intro h; exact False.elim h
              rw [e1, e2]; exact W.ePref_refl hrefl h5 W.ev_empty
          · -- `f s = γ`, so `splice (const γ) (S \ D) f = gD`!
            have hfs : f s = γ := by
              dsimp only [f]; rw [W.splice_neg _ _ _ hns, W.splice_neg _ _ _ hc]; rfl
            have heq : W.splice (W.constAct (f s)) (fun t => ¬ D t) f = gD := by
              funext t; dsimp only [gD]
              by_cases hdt : D t
              · rw [W.splice_neg _ _ _ (fun h => h hdt), W.splice_pos _ _ _ hdt]
                dsimp only [f]; exact W.splice_pos _ _ _ hdt
              · rw [W.splice_pos _ _ _ hdt, W.splice_neg _ _ _ hdt, hfs]
            rw [heq]; exact hrefl gD hgD)
      -- Step 2: P7(ii) on `A2 = C` gives `R gC f`.
      have hC_ne : ∃ s, C s := let ⟨s, hd⟩ := hDne; ⟨s, hsub s hd⟩
      have hA2_conv : W.IsFConvex R f C := by
        intro _ s' s'' _ hcs'' _ hle
        apply Classical.byContradiction; intro hncs'
        have hβ_le_fs'' : W.cPref R (f s'') β := by
          dsimp only [f]; by_cases hd'' : D s''
          · rw [W.splice_pos _ _ _ hd'']; exact hαβ.1
          · rw [W.splice_neg _ _ _ hd'', W.splice_pos _ _ _ hcs'']; exact hrefl _ (W.const_act β)
        have hfs'_eq : f s' = γ := by
          dsimp only [f]
          have hnds' : ¬ D s' := fun hd' => hncs' (hsub s' hd')
          rw [W.splice_neg _ _ _ hnds', W.splice_neg _ _ _ hncs']; rfl
        rw [hfs'_eq] at hle
        exact hβγ.2 (htr _ _ _ (W.const_act γ) (W.const_act (f s'')) (W.const_act β) hle hβ_le_fs'')
      have hstep2 : R gC f :=
        (h7 f gC C hf h3 hgC hC hC_ne hA2_conv).2 (fun s hcs => by
          by_cases hds : D s
          · -- `f s = α`, so `splice (const α) C f = gC`!
            have hfs : f s = α := W.splice_pos _ _ _ hds
            have heq : W.splice (W.constAct (f s)) C f = gC := by
              funext t; dsimp only [gC]
              by_cases hct : C t
              · rw [W.splice_pos _ _ _ hct, W.splice_pos _ _ _ hct, hfs]
              · have hndt : ¬ D t := fun hdt => hct (hsub t hdt)
                rw [W.splice_neg _ _ _ hct, W.splice_neg _ _ _ hct]
                dsimp only [f]; rw [W.splice_neg _ _ _ hndt, W.splice_neg _ _ _ hct]
            rw [heq]; exact hrefl gC hgC
          · -- `f s = β`, so `splice (const β) C f = β C γ`, and `α C γ ≽ β C γ` by P4 + `C ≽_ℓ ∅`!
            have hfs : f s = β := by
              dsimp only [f]; rw [W.splice_neg _ _ _ hds, W.splice_pos _ _ _ hcs]; rfl
            have heq : W.splice (W.constAct (f s)) C f =
                W.splice (W.constAct β) C (W.constAct γ) := by
              funext t
              by_cases hct : C t
              · rw [W.splice_pos _ _ _ hct, W.splice_pos _ _ _ hct, hfs]
              · have hndt : ¬ D t := fun hdt => hct (hsub t hdt)
                rw [W.splice_neg _ _ _ hct, W.splice_neg _ _ _ hct]
                dsimp only [f]; rw [W.splice_neg _ _ _ hndt, W.splice_neg _ _ _ hct]
            rw [heq]
            apply h4 gC (W.splice (W.constAct β) C (W.constAct γ)) hgC
              (W.isAct_splice (W.const_act β) (W.const_act γ) hC)
            intro E hE
            by_cases hαE : E α
            · by_cases hβE : E β
              · by_cases hγE : E γ
                · have e1 : (fun t => E (gC t)) = (fun _ => True) := by
                    funext t; apply propext; constructor
                    · intro _; trivial
                    · intro _; dsimp only [gC]; by_cases hct : C t
                      · rw [W.splice_pos _ _ _ hct]; exact hαE
                      · rw [W.splice_neg _ _ _ hct]; exact hγE
                  have e2 : (fun t => E (W.splice (W.constAct β) C (W.constAct γ) t)) = (fun _ => True) := by
                    funext t; apply propext; constructor
                    · intro _; trivial
                    · intro _; by_cases hct : C t
                      · rw [W.splice_pos _ _ _ hct]; exact hβE
                      · rw [W.splice_neg _ _ _ hct]; exact hγE
                  rw [e1, e2]; exact W.ePref_refl hrefl h5 W.ev_univ
                · have e1 : (fun t => E (gC t)) = C := by
                    funext t; apply propext; constructor
                    · intro ht; apply Classical.byContradiction; intro hnct
                      dsimp only [gC] at ht; rw [W.splice_neg _ _ _ hnct] at ht; exact hγE ht
                    · intro hct; dsimp only [gC]; rw [W.splice_pos _ _ _ hct]; exact hαE
                  have e2 : (fun t => E (W.splice (W.constAct β) C (W.constAct γ) t)) = C := by
                    funext t; apply propext; constructor
                    · intro ht; apply Classical.byContradiction; intro hnct
                      rw [W.splice_neg _ _ _ hnct] at ht; exact hγE ht
                    · intro hct; rw [W.splice_pos _ _ _ hct]; exact hβE
                  rw [e1, e2]; exact W.ePref_refl hrefl h5 hC
              · have hγE : ¬ E γ := fun h => hβE (hE γ β h hβγ.1)
                have e1 : (fun t => E (gC t)) = C := by
                  funext t; apply propext; constructor
                  · intro ht; apply Classical.byContradiction; intro hnct
                    dsimp only [gC] at ht; rw [W.splice_neg _ _ _ hnct] at ht; exact hγE ht
                  · intro hct; dsimp only [gC]; rw [W.splice_pos _ _ _ hct]; exact hαE
                have e2 : (fun t => E (W.splice (W.constAct β) C (W.constAct γ) t)) = (fun _ => False) := by
                  funext t; apply propext; constructor
                  · intro ht; by_cases hct : C t
                    · rw [W.splice_pos _ _ _ hct] at ht; exact hβE ht
                    · rw [W.splice_neg _ _ _ hct] at ht; exact hγE ht
                  · intro h; exact False.elim h
                rw [e1, e2]; exact W.ePref_ge_empty hrefl h5 h7 hC
            · have hβE : ¬ E β := fun h => hαE (hE β α h hαβ.1)
              have hγE : ¬ E γ := fun h => hαE (hE γ α h hαγ.1)
              have e1 : (fun t => E (gC t)) = (fun _ => False) := by
                funext t; apply propext; constructor
                · intro ht; dsimp only [gC] at ht; by_cases hct : C t
                  · rw [W.splice_pos _ _ _ hct] at ht; exact hαE ht
                  · rw [W.splice_neg _ _ _ hct] at ht; exact hγE ht
                · intro h; exact False.elim h
              have e2 : (fun t => E (W.splice (W.constAct β) C (W.constAct γ) t)) = (fun _ => False) := by
                funext t; apply propext; constructor
                · intro ht; by_cases hct : C t
                  · rw [W.splice_pos _ _ _ hct] at ht; exact hβE ht
                  · rw [W.splice_neg _ _ _ hct] at ht; exact hγE ht
                · intro h; exact False.elim h
              rw [e1, e2]; exact W.ePref_refl hrefl h5 W.ev_empty)
      -- Step 3: Transitivity chains `gC ≽ f ≽ gD`!
      exact ⟨α, γ, hαγ, htr gC f gD hgC hf hgD hstep2 hstep1⟩
    · -- `C \ D` is empty, so `C = D`!
      have heq : C = D := by
        funext s; apply propext; constructor
        · intro hc; apply Classical.byContradiction; intro hnd; exact hDiff ⟨s, hc, hnd⟩
        · exact hsub s
      rw [heq]; exact W.ePref_refl hrefl h5 hD
  · -- `D` is empty!
    have heq : D = (fun _ => False) := by
      funext s; apply propext; exact ⟨fun hd => hDne ⟨s, hd⟩, fun h => False.elim h⟩
    rw [heq]; exact W.ePref_ge_empty hrefl h5 h7 hC

/--
**Theorem 1A (Sentence 1 of P3 Redundancy — Without Completeness, P2, or P6!)**:
`P1_Refl + P1_Trans + CumMeasurable + P4 + P5_ThreeConseq + P7_Step3` implies `P3a_WeakMono`.
-/
theorem P3a_from_preorder_P4_P5three_P7step3 {R : W.Pref}
    (hrefl : W.P1_Refl R) (htr : W.P1_Trans R) (hmeas : W.CumMeasurable R)
    (h4 : W.P4_CumDom R) (h53 : W.P5_ThreeConseq R) (h7 : W.P7_Step3 R) :
    W.P3a_WeakMono R := by
  intro A f α β hA hf hαβ
  have hf1 : W.isAct (W.splice (W.constAct α) A f) := W.splice_act _ _ A (W.const_act α) hf hA
  have hf2 : W.isAct (W.splice (W.constAct β) A f) := W.splice_act _ _ A (W.const_act β) hf hA
  apply h4 _ _ hf1 hf2
  intro E hE
  apply W.ePref_mono_of_three_conseq hrefl htr h4 h53 h7
    (hmeas.1 _ E hf2 hE) (hmeas.1 _ E hf1 hE)
  intro s hs
  by_cases ha : A s
  · rw [W.splice_pos _ _ _ ha] at hs ⊢; exact hE β α hs hαβ
  · rw [W.splice_neg _ _ _ ha] at hs ⊢; exact hs

/--
**Helper Lemma for P3b**:
If `ePref` is monotonic on unambiguous events (`D ⊆ C → C ≽_ℓ D` for `D, C ∈ A_ua`),
then `P1_Refl + P1_Trans + CumMeasurable + P2 + P4 + P5` implies `P3b_StrictForm`
(and under `P1_Complete`, verbatim `P3b_StrictUAMono`).
-/
theorem P3b_strict_from_uaMono {R : W.Pref}
    (hrefl : W.P1_Refl R) (htr : W.P1_Trans R) (hmeas : W.CumMeasurable R)
    (h2 : W.P2_UnambigSTP R) (h4 : W.P4_CumDom R) (h5 : W.P5_Nontriv R)
    (hmonoUA : ∀ D C, W.isUAEvent D → W.isUAEvent C → (∀ s, D s → C s) → W.ePref R C D) :
    W.P3b_StrictForm R := by
  intro A f α β hAua hnonnull hfua hαβ
  have hAev : W.isEvent A := W.ua_sub A hAua
  have hαAf_ua : W.isUAAct (W.splice (W.constAct α) A f) :=
    W.splice_uaAct _ _ A (W.const_uaAct α) hfua hAua
  have hβAf_ua : W.isUAAct (W.splice (W.constAct β) A f) :=
    W.splice_uaAct _ _ A (W.const_uaAct β) hfua hAua
  have hαAβ_ua : W.isUAAct (W.splice (W.constAct α) A (W.constAct β)) :=
    W.splice_uaAct _ _ A (W.const_uaAct α) (W.const_uaAct β) hAua
  have hβAβ_ua : W.isUAAct (W.splice (W.constAct β) A (W.constAct β)) :=
    W.splice_uaAct _ _ A (W.const_uaAct β) (W.const_uaAct β) hAua
  have hweak : R (W.splice (W.constAct α) A f) (W.splice (W.constAct β) A f) := by
    apply h4 _ _ (W.uaAct_sub _ hαAf_ua) (W.uaAct_sub _ hβAf_ua)
    intro E hE
    apply hmonoUA _ _ (hmeas.2 _ E hβAf_ua hE) (hmeas.2 _ E hαAf_ua hE)
    intro s hs
    by_cases ha : A s
    · rw [W.splice_pos _ _ _ ha] at hs ⊢; exact hE β α hs hαβ.1
    · rw [W.splice_neg _ _ _ ha] at hs ⊢; exact hs
  refine ⟨hweak, fun hrev => hnonnull ?_⟩
  -- From `β A f ≽ α A f`, P2 gives `β A β ≽ α A β`, i.e., `∅ ≽_ℓ A`.
  have hβ_ge_αAβ : R (W.splice (W.constAct β) A (W.constAct β))
      (W.splice (W.constAct α) A (W.constAct β)) :=
    (h2 A (W.constAct β) (W.constAct α) f (W.constAct β) hβAf_ua hαAf_ua hβAβ_ua hαAβ_ua).1 hrev
  have hβAβ_eq : W.splice (W.constAct β) A (W.constAct β) =
      W.splice (W.constAct α) (fun _ => False) (W.constAct β) := by
    funext s
    rw [W.splice_neg (W.constAct α) (W.constAct β) (fun _ => False) (fun h => h)]
    by_cases ha : A s
    · rw [W.splice_pos _ _ _ ha]
    · rw [W.splice_neg _ _ _ ha]
  rw [hβAβ_eq] at hβ_ge_αAβ
  have hempty_ge_A : W.ePref R (fun _ => False) A := ⟨α, β, hαβ, hβ_ge_αAβ⟩
  -- Helper: any `g1 A h ≽ g2 A h` for unambiguous `g1, g2, h`.
  have hdir : ∀ g1 g2 h, W.isUAAct g1 → W.isUAAct g2 → W.isUAAct h →
      R (W.splice g1 A h) (W.splice g2 A h) := by
    intro g1 g2 h hg1 hg2 hh
    have h1ua : W.isUAAct (W.splice g1 A h) := W.isUAAct_splice hg1 hh hAua
    have h2ua : W.isUAAct (W.splice g2 A h) := W.isUAAct_splice hg2 hh hAua
    apply h4 _ _ (W.uaAct_sub _ h1ua) (W.uaAct_sub _ h2ua)
    intro E hE
    let E1 : W.S → Prop := fun s => A s ∧ E (g1 s)
    let E2 : W.S → Prop := fun s => A s ∧ E (g2 s)
    let B : W.S → Prop := fun s => ¬ A s ∧ E (h s)
    have hE1_ua : W.isUAEvent E1 := W.ua_inter A _ hAua (hmeas.2 g1 E hg1 hE)
    have hE2_ua : W.isUAEvent E2 := W.ua_inter A _ hAua (hmeas.2 g2 E hg2 hE)
    have hB_ua : W.isUAEvent B := W.ua_inter _ _ (W.ua_compl A hAua) (hmeas.2 h E hh hE)
    have hE1B_eq : (fun s => E (W.splice g1 A h s)) = (fun s => E1 s ∨ B s) := by
      funext s; apply propext; constructor
      · intro hs; by_cases ha : A s
        · rw [W.splice_pos _ _ _ ha] at hs; exact Or.inl ⟨ha, hs⟩
        · rw [W.splice_neg _ _ _ ha] at hs; exact Or.inr ⟨ha, hs⟩
      · intro hdisj; cases hdisj with
        | inl h1 => rw [W.splice_pos _ _ _ h1.1]; exact h1.2
        | inr h2 => rw [W.splice_neg _ _ _ h2.1]; exact h2.2
    have hE2B_eq : (fun s => E (W.splice g2 A h s)) = (fun s => E2 s ∨ B s) := by
      funext s; apply propext; constructor
      · intro hs; by_cases ha : A s
        · rw [W.splice_pos _ _ _ ha] at hs; exact Or.inl ⟨ha, hs⟩
        · rw [W.splice_neg _ _ _ ha] at hs; exact Or.inr ⟨ha, hs⟩
      · intro hdisj; cases hdisj with
        | inl h1 => rw [W.splice_pos _ _ _ h1.1]; exact h1.2
        | inr h2 => rw [W.splice_neg _ _ _ h2.1]; exact h2.2
    rw [hE1B_eq, hE2B_eq]
    have hE1B_ua : W.isUAEvent (fun s => E1 s ∨ B s) := W.ua_union E1 B hE1_ua hB_ua
    have hE2B_ua : W.isUAEvent (fun s => E2 s ∨ B s) := W.ua_union E2 B hE2_ua hB_ua
    -- Step A: `E1 ∨ B ≽_ℓ B` by monotonicity.
    have hpart1 : W.ePref R (fun s => E1 s ∨ B s) B :=
      hmonoUA B (fun s => E1 s ∨ B s) hB_ua hE1B_ua (fun _ hb => Or.inr hb)
    -- Step B: `∅ ≽_ℓ A ≽_ℓ E2`, so `∅ ≽_ℓ E2`, hence by P2 `B ≽_ℓ E2 ∨ B`.
    have hA_ge_E2 : W.ePref R A E2 := hmonoUA E2 A hE2_ua hAua (fun _ he2 => he2.1)
    have hempty_ge_E2 : W.ePref R (fun _ => False) E2 :=
      W.ePref_trans hrefl htr h4 h5 W.ev_empty hAev (W.ua_sub _ hE2_ua) hempty_ge_A hA_ge_E2
    have hbet_E2 : R (W.splice (W.constAct α) (fun _ => False) (W.constAct β))
        (W.splice (W.constAct α) E2 (W.constAct β)) :=
      W.ePref_to_bet hrefl h4 h5 W.ev_empty (W.ua_sub _ hE2_ua) hempty_ge_E2 hαβ
    have hβE2β_eq : W.splice (W.constAct β) E2 (W.constAct β) =
        W.splice (W.constAct α) (fun _ => False) (W.constAct β) := by
      funext s; rw [W.splice_neg (W.constAct α) (W.constAct β) (fun _ => False) (fun h => h)]
      by_cases he : E2 s
      · rw [W.splice_pos _ _ _ he]
      · rw [W.splice_neg _ _ _ he]
    rw [← hβE2β_eq] at hbet_E2
    let h' := W.splice (W.constAct α) B (W.constAct β)
    have hh'_ua : W.isUAAct h' := W.splice_uaAct _ _ B (W.const_uaAct α) (W.const_uaAct β) hB_ua
    have hP2_B := (h2 E2 (W.constAct β) (W.constAct α) (W.constAct β) h'
      (W.splice_uaAct _ _ E2 (W.const_uaAct β) (W.const_uaAct β) hE2_ua)
      (W.splice_uaAct _ _ E2 (W.const_uaAct α) (W.const_uaAct β) hE2_ua)
      (W.splice_uaAct _ _ E2 (W.const_uaAct β) hh'_ua hE2_ua)
      (W.splice_uaAct _ _ E2 (W.const_uaAct α) hh'_ua hE2_ua)).1 hbet_E2
    have hleft_eq : W.splice (W.constAct β) E2 h' = W.splice (W.constAct α) B (W.constAct β) := by
      funext s; by_cases he2 : E2 s
      · have hnb : ¬ B s := fun hb => hb.1 he2.1
        rw [W.splice_pos _ _ _ he2, W.splice_neg _ _ _ hnb]
      · rw [W.splice_neg _ _ _ he2]
    have hright_eq : W.splice (W.constAct α) E2 h' =
        W.splice (W.constAct α) (fun t => E2 t ∨ B t) (W.constAct β) := by
      funext s; by_cases he2 : E2 s
      · rw [W.splice_pos _ _ _ he2, W.splice_pos _ _ _ (Or.inl he2)]
      · rw [W.splice_neg _ _ _ he2]
        dsimp only [h']
        by_cases hb : B s
        · rw [W.splice_pos _ _ _ hb, W.splice_pos _ _ _ (Or.inr hb)]
        · rw [W.splice_neg _ _ _ hb, W.splice_neg _ _ _ (fun h => match h with
            | Or.inl h1 => he2 h1 | Or.inr h2 => hb h2)]
    rw [hleft_eq, hright_eq] at hP2_B
    have hpart2 : W.ePref R B (fun s => E2 s ∨ B s) := ⟨α, β, hαβ, hP2_B⟩
    exact W.ePref_trans hrefl htr h4 h5 (W.ua_sub _ hE1B_ua) (W.ua_sub _ hB_ua) (W.ua_sub _ hE2B_ua)
      hpart1 hpart2
  intro g1 g2 h hg1 hg2 hh
  exact ⟨hdir g1 g2 h hg1 hg2 hh, hdir g2 g1 h hg2 hg1 hh⟩

theorem P3b_from_strictForm {R : W.Pref} (hcomp : W.P1_Complete R) (hstr : W.P3b_StrictForm R) :
    W.P3b_StrictUAMono R := by
  intro A f α β hAua hnonnull hfua hbet
  apply Classical.byContradiction; intro hnot
  have hβα : W.cPref R β α := match hcomp _ _ (W.const_act α) (W.const_act β) with
    | Or.inl h => False.elim (hnot h)
    | Or.inr h => h
  exact (hstr A f β α hAua hnonnull hfua ⟨hβα, hnot⟩).2 hbet

/--
**Theorem 1A (Sentence 2, Contrapositive Strict Form — NO Completeness, NO P6!)**:
`P1_Refl + P1_Trans + CumMeasurable + P2 + P4 + P5_ThreeConseq + P7_Step3` implies `P3b_StrictForm`.
-/
theorem P3b_strict_from_preorder_P2_P4_P5three_P7step3 {R : W.Pref}
    (hrefl : W.P1_Refl R) (htr : W.P1_Trans R) (hmeas : W.CumMeasurable R)
    (h2 : W.P2_UnambigSTP R) (h4 : W.P4_CumDom R)
    (h53 : W.P5_ThreeConseq R) (h7 : W.P7_Step3 R) :
    W.P3b_StrictForm R := by
  let ⟨α, β, γ, hαβ, hβγ⟩ := h53
  have h5 : W.P5_Nontriv R := ⟨α, γ, W.cStrict_trans htr hαβ hβγ⟩
  exact W.P3b_strict_from_uaMono hrefl htr hmeas h2 h4 h5
    (fun D C hD hC hsub => W.ePref_mono_of_three_conseq hrefl htr h4 h53 h7
      (W.ua_sub D hD) (W.ua_sub C hC) hsub)

/--
**Theorem 1 (Full Redundancy of Postulate P3 in Sarin & Wakker 1992 when `|C/~| ≥ 3`)**:
In Sarin & Wakker's (1992, Theorem 3.1) axiomatization, full Postulate P3 (both sentences)
is logically redundant whenever there are at least three strictly ordered consequences —
requiring neither P6 nor infinite-range P7.
-/
theorem P3_redundant_in_SW92 {R : W.Pref}
    (h1 : W.P1_WeakOrder R) (hmeas : W.CumMeasurable R)
    (h2 : W.P2_UnambigSTP R) (h4 : W.P4_CumDom R)
    (h53 : W.P5_ThreeConseq R) (h7 : W.P7_GSW R) :
    W.P3_Full R := by
  have hrefl := W.P1_refl_of_complete h1.1
  have h7s := W.P7_implies_P7_Step3 h7
  exact ⟨W.P3a_from_preorder_P4_P5three_P7step3 hrefl h1.2 hmeas h4 h53 h7s,
         W.P3b_from_strictForm h1.1
           (W.P3b_strict_from_preorder_P2_P4_P5three_P7step3 hrefl h1.2 hmeas h2 h4 h53 h7s)⟩

/-! ## Part III: Stage 3 — Genuine Weakenings (`P5w` and `P7w`) and Recovery Theorems -/

/--
**Theorem 5A (Weakening P5 to Act-Level Nontriviality `P5w`)**:
Under `P1` and `P7` (on `A = S` only!), act-level nontriviality `P5w` recovers
consequence-level nontriviality `P5` (paralleling Frahm & Hartmann, 2025, Observation 1).
-/
theorem P5w_implies_P5_under_P1_P7 {R : W.Pref}
    (h1 : W.P1_WeakOrder R) (h7 : W.P7_GSW R) (h5w : W.P5w_ActNontriv R) :
    W.P5_Nontriv R := by
  let ⟨f, g, hf, hg, hfg⟩ := h5w
  apply Classical.byContradiction; intro hnot5
  have hall_indiff : ∀ α β : W.C, W.cPref R α β := by
    intro α β
    match h1.1 _ _ (W.const_act α) (W.const_act β) with
    | Or.inl h => exact h
    | Or.inr hba =>
      apply Classical.byContradiction; intro hnab
      exact hnot5 ⟨β, α, hba, hnab⟩
  let α0 : W.C := f W.s0
  have hg_ge : R g (W.constAct α0) :=
    (h7 g (W.constAct α0) (fun _ => True) hg (W.const_act α0) W.ev_univ ⟨W.s0, trivial⟩
      (fun _ _ _ _ _ _ _ => trivial)).1 (fun s _ => by
        rw [W.splice_eq_left]; exact hall_indiff (g s) α0)
  have hα0_ge : R (W.constAct α0) f :=
    (h7 f (W.constAct α0) (fun _ => True) hf (W.const_act α0) W.ev_univ ⟨W.s0, trivial⟩
      (fun _ _ _ _ _ _ _ => trivial)).2 (fun s _ => by
        rw [W.splice_eq_left]; exact hall_indiff α0 (f s))
  exact hfg.2 (h1.2 g (W.constAct α0) f hg (W.const_act α0) hf hg_ge hα0_ge)

/-! ### Stage 3B: `P6 + P2` Interpolation and Full Recovery under Strict-Premise `P7w` -/

/-- Prefix union `U_k = ⋃_{i < k} P_i` of a finite unambiguous partition. -/
def prefUnion {m : Nat} (P : Fin m → W.S → Prop) (k : Nat) : W.S → Prop :=
  fun s => ∃ i : Fin m, i.val < k ∧ P i s

theorem prefUnion_ua {m : Nat} (P : Fin m → W.S → Prop) (hP : ∀ j, W.isUAEvent (P j)) :
    ∀ k : Nat, W.isUAEvent (W.prefUnion P k)
  | 0 => by
    have heq : W.prefUnion P 0 = (fun _ => False) := by
      funext s; apply propext; exact ⟨fun ⟨i, hi, _⟩ => Nat.not_lt_zero i.val hi, False.elim⟩
    rw [heq]; exact W.ua_empty
  | k + 1 => by
    by_cases hk : k < m
    · have heq : W.prefUnion P (k + 1) = (fun s => W.prefUnion P k s ∨ P ⟨k, hk⟩ s) := by
        funext s; apply propext; constructor
        · intro ⟨i, hi, hpi⟩
          by_cases hlt : i.val < k
          · exact Or.inl ⟨i, hlt, hpi⟩
          · have heqi : i = ⟨k, hk⟩ := Fin.ext (by change i.val = k; omega)
            rw [heqi] at hpi; exact Or.inr hpi
        · intro h; cases h with
          | inl h1 => let ⟨i, hi, hpi⟩ := h1; exact ⟨i, by omega, hpi⟩
          | inr h2 => exact ⟨⟨k, hk⟩, Nat.lt_succ_self k, h2⟩
      rw [heq]; exact W.ua_union _ _ (prefUnion_ua P hP k) (hP ⟨k, hk⟩)
    · have heq : W.prefUnion P (k + 1) = W.prefUnion P k := by
        funext s; apply propext; constructor
        · intro ⟨i, hi, hpi⟩; have := i.isLt; exact ⟨i, by omega, hpi⟩
        · intro ⟨i, hi, hpi⟩; exact ⟨i, by omega, hpi⟩
      rw [heq]; exact prefUnion_ua P hP k

/-- Telescoping descent lemma for a weak order on a finite chain of acts. -/
theorem chain_exists_strict_drop {R : W.Pref} (h1 : W.P1_WeakOrder R)
    (a : Nat → W.S → W.C) (ha : ∀ k, W.isAct (a k)) :
    ∀ m : Nat, W.strict R (a 0) (a m) → ∃ k : Nat, k < m ∧ W.strict R (a k) (a (k + 1))
  | 0, hst => False.elim (hst.2 (W.P1_refl_of_complete h1.1 _ (ha 0)))
  | m + 1, hst => by
    by_cases hstep : R (a (m + 1)) (a m)
    · have h0m : W.strict R (a 0) (a m) := by
        constructor
        · match h1.1 _ _ (ha 0) (ha m) with
          | Or.inl h => exact h
          | Or.inr hm0 => exact False.elim (hst.2 (h1.2 _ _ _ (ha (m + 1)) (ha m) (ha 0) hstep hm0))
        · intro hm0; exact hst.2 (h1.2 _ _ _ (ha (m + 1)) (ha m) (ha 0) hstep hm0)
      let ⟨k, hkm, hkstr⟩ := chain_exists_strict_drop h1 a ha m h0m
      exact ⟨k, by omega, hkstr⟩
    · have hdir : R (a m) (a (m + 1)) := match h1.1 _ _ (ha m) (ha (m + 1)) with
        | Or.inl h => h | Or.inr h => False.elim (hstep h)
      exact ⟨m, Nat.lt_succ_self m, hdir, hstep⟩

/--
**`P6 + P2` Downward Interpolation Lemma**:
Under `P1 + P2 + P6`, if `g ∈ F_ua`, `f ∈ F`, `g ≻ f`, and `g ≻ δ` for some consequence `δ`,
then there exists an unambiguous act `h ∈ F_ua` strictly between `g` and `f` (`g ≻ h ≻ f`).
-/
theorem P6_P2_interp_down {R : W.Pref}
    (h1 : W.P1_WeakOrder R) (h2 : W.P2_UnambigSTP R) (h6 : W.P6_Fineness R)
    {g f : W.S → W.C} {δ : W.C}
    (hg : W.isUAAct g) (hf : W.isAct f)
    (hgf : W.strict R g f) (hgδ : W.strict R g (W.constAct δ)) :
    ∃ h, W.isUAAct h ∧ W.strict R g h ∧ W.strict R h f := by
  let ⟨m, P, hP, hPstr⟩ := (h6 δ g f hg hf).1 hgf
  let a : Nat → W.S → W.C := fun k => W.splice (W.constAct δ) (W.prefUnion P k) g
  have ha_ua : ∀ k, W.isUAAct (a k) := fun k =>
    W.splice_uaAct _ _ (W.prefUnion P k) (W.const_uaAct δ) hg (W.prefUnion_ua P hP.1 k)
  have ha0 : a 0 = g := by
    funext s; dsimp only [a]
    rw [W.splice_neg _ _ _ (fun ⟨i, hi, _⟩ => Nat.not_lt_zero i.val hi)]
  have ham : a m = W.constAct δ := by
    funext s; dsimp only [a]
    let ⟨j, hj⟩ := hP.2.1 s
    rw [W.splice_pos _ _ _ ⟨j, j.isLt, hj⟩]
  have hst0m : W.strict R (a 0) (a m) := by rw [ha0, ham]; exact hgδ
  let ⟨k, hkm, hdrop⟩ := W.chain_exists_strict_drop h1 a (fun k => W.uaAct_sub _ (ha_ua k)) m hst0m
  let j : Fin m := ⟨k, hkm⟩
  let h := W.splice (W.constAct δ) (P j) g
  have hh_ua : W.isUAAct h := W.splice_uaAct _ _ (P j) (W.const_uaAct δ) hg (hP.1 j)
  -- Express `a k` and `a (k+1)` as splices on `P j` with outside part `a k`!
  have hak_eq : a k = W.splice g (P j) (a k) := by
    funext s; by_cases hp : P j s
    · rw [W.splice_pos _ _ _ hp]; dsimp only [a]
      rw [W.splice_neg _ _ _ (fun ⟨i, hi, hpi⟩ => by
        have hij : i = j := hP.2.2 i j s hpi hp
        rw [hij] at hi; exact Nat.lt_irrefl k hi)]
    · rw [W.splice_neg _ _ _ hp]
  have hak1_eq : a (k + 1) = W.splice (W.constAct δ) (P j) (a k) := by
    funext s; by_cases hp : P j s
    · rw [W.splice_pos _ _ _ hp]; dsimp only [a]
      rw [W.splice_pos _ _ _ ⟨j, Nat.lt_succ_self k, hp⟩]
    · rw [W.splice_neg _ _ _ hp]; dsimp only [a]
      by_cases hu : W.prefUnion P k s
      · let ⟨i, hi, hpi⟩ := hu
        rw [W.splice_pos _ _ _ ⟨i, by omega, hpi⟩, W.splice_pos _ _ _ ⟨i, hi, hpi⟩]
      · have hu1 : ¬ W.prefUnion P (k + 1) s := by
          intro ⟨i, hi, hpi⟩
          by_cases hlt : i.val < k
          · exact hu ⟨i, hlt, hpi⟩
          · have hij : i = j := Fin.ext (by change i.val = k; omega)
            rw [hij] at hpi; exact hp hpi
        rw [W.splice_neg _ _ _ hu1, W.splice_neg _ _ _ hu]
  have hg_eq : g = W.splice g (P j) g := by
    funext s; by_cases hp : P j s
    · rw [W.splice_pos _ _ _ hp]
    · rw [W.splice_neg _ _ _ hp]
  have h1_ua : W.isUAAct (W.splice g (P j) (a k)) := by rw [← hak_eq]; exact ha_ua k
  have h2_ua : W.isUAAct (W.splice (W.constAct δ) (P j) (a k)) := by rw [← hak1_eq]; exact ha_ua (k + 1)
  have h3_ua : W.isUAAct (W.splice g (P j) g) := by rw [← hg_eq]; exact hg
  have hgh : W.strict R g h := by
    constructor
    · rw [hg_eq]; exact (h2 (P j) g (W.constAct δ) (a k) g h1_ua h2_ua h3_ua hh_ua).1
        (by rw [← hak_eq, ← hak1_eq]; exact hdrop.1)
    · intro hhg; exact hdrop.2 (by
        rw [hak_eq, hak1_eq]
        exact (h2 (P j) (W.constAct δ) g (a k) g h2_ua h1_ua hh_ua h3_ua).2
          (by rw [← hg_eq]; exact hhg))
  exact ⟨h, hh_ua, hgh, hPstr j⟩

/--
**`P6 + P2` Upward Interpolation Lemma**:
Under `P1 + P2 + P6`, if `g ∈ F_ua`, `f ∈ F`, `f ≻ g`, and `δ ≻ g` for some consequence `δ`,
then there exists an unambiguous act `h ∈ F_ua` strictly between `f` and `g` (`f ≻ h ≻ g`).
-/
theorem P6_P2_interp_up {R : W.Pref}
    (h1 : W.P1_WeakOrder R) (h2 : W.P2_UnambigSTP R) (h6 : W.P6_Fineness R)
    {g f : W.S → W.C} {δ : W.C}
    (hg : W.isUAAct g) (hf : W.isAct f)
    (hfg : W.strict R f g) (hδg : W.strict R (W.constAct δ) g) :
    ∃ h, W.isUAAct h ∧ W.strict R f h ∧ W.strict R h g := by
  let ⟨m, P, hP, hPstr⟩ := (h6 δ g f hg hf).2 hfg
  -- Reverse chain: `b k = splice g (prefUnion P k) (constAct δ)` goes from `constAct δ` down to `g`!
  let b : Nat → W.S → W.C := fun k => W.splice g (W.prefUnion P k) (W.constAct δ)
  have hb_ua : ∀ k, W.isUAAct (b k) := fun k =>
    W.splice_uaAct _ _ (W.prefUnion P k) hg (W.const_uaAct δ) (W.prefUnion_ua P hP.1 k)
  have hb0 : b 0 = W.constAct δ := by
    funext s; dsimp only [b]
    rw [W.splice_neg _ _ _ (fun ⟨i, hi, _⟩ => Nat.not_lt_zero i.val hi)]
  have hbm : b m = g := by
    funext s; dsimp only [b]
    let ⟨j, hj⟩ := hP.2.1 s
    rw [W.splice_pos _ _ _ ⟨j, j.isLt, hj⟩]
  have hst0m : W.strict R (b 0) (b m) := by rw [hb0, hbm]; exact hδg
  let ⟨k, hkm, hdrop⟩ := W.chain_exists_strict_drop h1 b (fun k => W.uaAct_sub _ (hb_ua k)) m hst0m
  let j : Fin m := ⟨k, hkm⟩
  let h := W.splice (W.constAct δ) (P j) g
  have hh_ua : W.isUAAct h := W.splice_uaAct _ _ (P j) (W.const_uaAct δ) hg (hP.1 j)
  have hbk_eq : b k = W.splice (W.constAct δ) (P j) (b k) := by
    funext s; by_cases hp : P j s
    · rw [W.splice_pos _ _ _ hp]; dsimp only [b]
      rw [W.splice_neg _ _ _ (fun ⟨i, hi, hpi⟩ => by
        have hij : i = j := hP.2.2 i j s hpi hp
        rw [hij] at hi; exact Nat.lt_irrefl k hi)]
    · rw [W.splice_neg _ _ _ hp]
  have hbk1_eq : b (k + 1) = W.splice g (P j) (b k) := by
    funext s; by_cases hp : P j s
    · rw [W.splice_pos _ _ _ hp]; dsimp only [b]
      rw [W.splice_pos _ _ _ ⟨j, Nat.lt_succ_self k, hp⟩]
    · rw [W.splice_neg _ _ _ hp]; dsimp only [b]
      by_cases hu : W.prefUnion P k s
      · let ⟨i, hi, hpi⟩ := hu
        rw [W.splice_pos _ _ _ ⟨i, by omega, hpi⟩, W.splice_pos _ _ _ ⟨i, hi, hpi⟩]
      · have hu1 : ¬ W.prefUnion P (k + 1) s := by
          intro ⟨i, hi, hpi⟩
          by_cases hlt : i.val < k
          · exact hu ⟨i, hlt, hpi⟩
          · have hij : i = j := Fin.ext (by change i.val = k; omega)
            rw [hij] at hpi; exact hp hpi
        rw [W.splice_neg _ _ _ hu1, W.splice_neg _ _ _ hu]
  have hg_eq : g = W.splice g (P j) g := by
    funext s; by_cases hp : P j s
    · rw [W.splice_pos _ _ _ hp]
    · rw [W.splice_neg _ _ _ hp]
  have h1_ua : W.isUAAct (W.splice (W.constAct δ) (P j) (b k)) := by rw [← hbk_eq]; exact hb_ua k
  have h2_ua : W.isUAAct (W.splice g (P j) (b k)) := by rw [← hbk1_eq]; exact hb_ua (k + 1)
  have h3_ua : W.isUAAct (W.splice g (P j) g) := by rw [← hg_eq]; exact hg
  have hhg : W.strict R h g := by
    constructor
    · rw [hg_eq]; exact (h2 (P j) (W.constAct δ) g (b k) g h1_ua h2_ua hh_ua h3_ua).1
        (by rw [← hbk_eq, ← hbk1_eq]; exact hdrop.1)
    · intro hgh; exact hdrop.2 (by
        rw [hbk_eq, hbk1_eq]
        exact (h2 (P j) g (W.constAct δ) (b k) g h2_ua h1_ua h3_ua hh_ua).2
          (by rw [← hg_eq]; exact hgh))
  exact ⟨h, hh_ua, hPstr j, hhg⟩

/--
**Theorem 6A (Event Bounds from Strict-Premise `P7w` — Without `P3` or `P4`!)**:
`P1 + P2 + P5_ThreeConseq + P6 + P7w` implies `C ≽_ℓ ∅` and `S ≽_ℓ D` for all events `C, D ∈ A`.
-/
theorem ePref_ge_empty_of_P7w {R : W.Pref}
    (h1 : W.P1_WeakOrder R) (h2 : W.P2_UnambigSTP R)
    (h53 : W.P5_ThreeConseq R) (h6 : W.P6_Fineness R) (h7w : W.P7w_StrictGSW R)
    {C : W.S → Prop} (hC : W.isEvent C) :
    W.ePref R C (fun _ => False) := by
  let ⟨α, β, γ, hαβ, hβγ⟩ := h53
  let f := W.splice (W.constAct α) C (W.constAct β)
  have hf : W.isAct f := W.splice_act _ _ C (W.const_act α) (W.const_act β) hC
  have hres : R f (W.constAct β) := by
    apply Classical.byContradiction; intro hnot
    have hβf : W.strict R (W.constAct β) f :=
      ⟨match h1.1 _ _ (W.const_act β) hf with | Or.inl h => h | Or.inr h => False.elim (hnot h), hnot⟩
    let ⟨h, hh_ua, hβh, hhf⟩ := W.P6_P2_interp_down h1 h2 h6 (W.const_uaAct β) hf hβf hβγ
    have hh_act : W.isAct h := W.uaAct_sub h hh_ua
    have hαh : W.strict R (W.constAct α) h :=
      ⟨h1.2 _ _ _ (W.const_act α) (W.const_act β) hh_act hαβ.1 hβh.1,
       fun hhα => hαβ.2 (h1.2 _ _ _ (W.const_act β) hh_act (W.const_act α) hβh.1 hhα)⟩
    have hfh : R f h :=
      (h7w f h (fun _ => True) hf hh_act W.ev_univ ⟨W.s0, trivial⟩
        (fun _ _ _ _ _ _ _ => trivial)).1 (fun s _ => by
          rw [W.splice_eq_left]; dsimp only [f]
          by_cases hc : C s
          · rw [W.splice_pos _ _ _ hc]; exact hαh
          · rw [W.splice_neg _ _ _ hc]; exact hβh)
    exact hhf.2 hfh
  refine ⟨α, β, hαβ, ?_⟩
  rw [W.splice_eq_right]; exact hres

theorem ePref_le_univ_of_P7w {R : W.Pref}
    (h1 : W.P1_WeakOrder R) (h2 : W.P2_UnambigSTP R)
    (h53 : W.P5_ThreeConseq R) (h6 : W.P6_Fineness R) (h7w : W.P7w_StrictGSW R)
    {D : W.S → Prop} (hD : W.isEvent D) :
    W.ePref R (fun _ => True) D := by
  let ⟨α, β, γ, hαβ, hβγ⟩ := h53
  let f := W.splice (W.constAct β) D (W.constAct γ)
  have hf : W.isAct f := W.splice_act _ _ D (W.const_act β) (W.const_act γ) hD
  have hres : R (W.constAct β) f := by
    apply Classical.byContradiction; intro hnot
    have hfβ : W.strict R f (W.constAct β) :=
      ⟨match h1.1 _ _ hf (W.const_act β) with | Or.inl h => h | Or.inr h => False.elim (hnot h), hnot⟩
    let ⟨h, hh_ua, hfh, hhβ⟩ := W.P6_P2_interp_up h1 h2 h6 (W.const_uaAct β) hf hfβ hαβ
    have hh_act : W.isAct h := W.uaAct_sub h hh_ua
    have hhγ : W.strict R h (W.constAct γ) :=
      ⟨h1.2 _ _ _ hh_act (W.const_act β) (W.const_act γ) hhβ.1 hβγ.1,
       fun hγh => hβγ.2 (h1.2 _ _ _ (W.const_act γ) hh_act (W.const_act β) hγh hhβ.1)⟩
    have hhf : R h f :=
      (h7w f h (fun _ => True) hf hh_act W.ev_univ ⟨W.s0, trivial⟩
        (fun _ _ _ _ _ _ _ => trivial)).2 (fun s _ => by
          rw [W.splice_eq_left]; dsimp only [f]
          by_cases hd : D s
          · rw [W.splice_pos _ _ _ hd]; exact hhβ
          · rw [W.splice_neg _ _ _ hd]; exact hhγ)
    exact hfh.2 hhf
  refine ⟨β, γ, hβγ, ?_⟩
  rw [W.splice_eq_left]; exact hres

/--
**Theorem 6B (Full P7 for Unambiguously Equivalent Targets from Strict-Premise `P7w`)**:
Under `{P1, P2, P4, P5_ThreeConseq, P6, P7w}`, FULL weak-premise `P7` holds for EVERY act `f ∈ F`
(even infinite-range acts!), EVERY nonempty `f`-convex `A ∈ A`, and EVERY comparison act `g ∈ F`
that admits an unambiguous equivalent `g_ua ∈ F_ua` (in particular, every `g ∈ F_ua`).
-/
theorem P7_for_UA_equiv_of_P7w {R : W.Pref}
    (h1 : W.P1_WeakOrder R) (hmeas : W.CumMeasurable R)
    (h2 : W.P2_UnambigSTP R) (h4 : W.P4_CumDom R)
    (h53 : W.P5_ThreeConseq R) (h6 : W.P6_Fineness R) (h7w : W.P7w_StrictGSW R)
    {f g g_ua : W.S → W.C} {A : W.S → Prop}
    (hf : W.isAct f) (hg : W.isAct g) (hgua : W.isUAAct g_ua) (hequiv : W.indiff R g g_ua)
    (hA : W.isEvent A) (hne : ∃ s, A s) (hconv : W.IsFConvex R f A) :
    ((∀ s, A s → R (W.splice (W.constAct (f s)) A f) g) → R f g) ∧
    ((∀ s, A s → R g (W.splice (W.constAct (f s)) A f)) → R g f) := by
  have hrefl := W.P1_refl_of_complete h1.1
  let ⟨α0, β0, γ0, hαβ0, hβγ0⟩ := h53
  have h5 : W.P5_Nontriv R := ⟨α0, γ0, W.cStrict_trans h1.2 hαβ0 hβγ0⟩
  have hgua_act : W.isAct g_ua := W.uaAct_sub g_ua hgua
  constructor
  · -- Part (i): `∀ s ∈ A, f(s) A f ≽ g → f ≽ g`.
    intro hall
    apply Classical.byContradiction; intro hnot
    have hgf : W.strict R g f :=
      ⟨match h1.1 _ _ hg hf with | Or.inl h => h | Or.inr h => False.elim (hnot h), hnot⟩
    have hguaf : W.strict R g_ua f :=
      ⟨h1.2 _ _ _ hgua_act hg hf hequiv.2 hgf.1,
       fun hfgua => hgf.2 (h1.2 _ _ _ hf hgua_act hg hfgua hequiv.2)⟩
    by_cases hbelow : ∃ δ : W.C, W.strict R g_ua (W.constAct δ)
    · -- Case 1: `g_ua ≻ δ` → interpolate `h ∈ F_ua` with `g_ua ≻ h ≻ f`!
      let ⟨δ, hδ⟩ := hbelow
      let ⟨h, hh_ua, hguah, hhf⟩ := W.P6_P2_interp_down h1 h2 h6 hgua hf hguaf hδ
      have hh_act := W.uaAct_sub h hh_ua
      have hfh : R f h := (h7w f h A hf hh_act hA hne hconv).1 (fun s hs => by
        have hfs_act := W.splice_act _ _ A (W.const_act (f s)) hf hA
        have h1' : R (W.splice (W.constAct (f s)) A f) g_ua :=
          h1.2 _ _ _ hfs_act hg hgua_act (hall s hs) hequiv.1
        exact ⟨h1.2 _ _ _ hfs_act hgua_act hh_act h1' hguah.1,
               fun hhfs => hguah.2 (h1.2 _ _ _ hh_act hfs_act hgua_act hhfs h1')⟩)
      exact hhf.2 hfh
    · -- Case 2: `∀ δ, constAct δ ≽ g_ua`.
      have hall_ge' : ∀ δ : W.C, R (W.constAct δ) g_ua := by
        intro δ; apply Classical.byContradiction; intro hn
        have h' : R g_ua (W.constAct δ) := match h1.1 _ _ hgua_act (W.const_act δ) with
          | Or.inl h => h | Or.inr h => False.elim (hn h)
        exact hbelow ⟨δ, h', hn⟩
      by_cases hmin : ∃ δ : W.C, R g_ua (W.constAct δ)
      · -- Subcase 2a: `δ` is a minimum consequence (`∀ c, c ≽ δ`) and `δ ~ g_ua`.
        let ⟨δ, hδ⟩ := hmin
        have hfδ : R f (W.constAct δ) := by
          apply h4 _ _ hf (W.const_act δ)
          intro E hE
          by_cases hδE : E δ
          · have e1 : (fun s => E (f s)) = (fun _ => True) := by
              funext s; apply propext; constructor
              · intro _; trivial
              · intro _; exact hE δ (f s) hδE (h1.2 _ _ _ (W.const_act (f s)) hgua_act (W.const_act δ) (hall_ge' (f s)) hδ)
            have e2 : (fun s => E (W.constAct δ s)) = (fun _ => True) := by
              funext s; apply propext; exact ⟨fun _ => trivial, fun _ => hδE⟩
            rw [e1, e2]; exact W.ePref_refl hrefl h5 W.ev_univ
          · have e2 : (fun s => E (W.constAct δ s)) = (fun _ => False) := by
              funext s; apply propext; exact ⟨fun h => hδE h, False.elim⟩
            rw [e2]; exact W.ePref_ge_empty_of_P7w h1 h2 h53 h6 h7w (hmeas.1 f E hf hE)
        exact hnot (h1.2 f (W.constAct δ) g hf (W.const_act δ) hg hfδ
          (h1.2 _ _ _ (W.const_act δ) hgua_act hg (hall_ge' δ) hequiv.2))
      · -- Subcase 2b: every consequence is strictly preferred to `g_ua` → `P7w(i)` on `A = S`!
        have hfgua : R f g_ua :=
          (h7w f g_ua (fun _ => True) hf hgua_act W.ev_univ ⟨W.s0, trivial⟩
            (fun _ _ _ _ _ _ _ => trivial)).1 (fun s _ => by
              rw [W.splice_eq_left]
              exact ⟨hall_ge' (f s), fun h => hmin ⟨f s, h⟩⟩)
        exact hnot (h1.2 f g_ua g hf hgua_act hg hfgua hequiv.2)
  · -- Part (ii): `∀ s ∈ A, g ≽ f(s) A f → g ≽ f`.
    intro hall
    apply Classical.byContradiction; intro hnot
    have hfg : W.strict R f g :=
      ⟨match h1.1 _ _ hf hg with | Or.inl h => h | Or.inr h => False.elim (hnot h), hnot⟩
    have hfgua : W.strict R f g_ua :=
      ⟨h1.2 _ _ _ hf hg hgua_act hfg.1 hequiv.1,
       fun hguaf => hfg.2 (h1.2 _ _ _ hg hgua_act hf hequiv.1 hguaf)⟩
    by_cases habove : ∃ δ : W.C, W.strict R (W.constAct δ) g_ua
    · -- Case 1: `δ ≻ g_ua` → interpolate `h ∈ F_ua` with `f ≻ h ≻ g_ua`!
      let ⟨δ, hδ⟩ := habove
      let ⟨h, hh_ua, hfh, hhgua⟩ := W.P6_P2_interp_up h1 h2 h6 hgua hf hfgua hδ
      have hh_act := W.uaAct_sub h hh_ua
      have hhf : R h f := (h7w f h A hf hh_act hA hne hconv).2 (fun s hs => by
        have hfs_act := W.splice_act _ _ A (W.const_act (f s)) hf hA
        have h1' : R g_ua (W.splice (W.constAct (f s)) A f) :=
          h1.2 _ _ _ hgua_act hg hfs_act hequiv.2 (hall s hs)
        exact ⟨h1.2 _ _ _ hh_act hgua_act hfs_act hhgua.1 h1',
               fun hfs_h => hhgua.2 (h1.2 _ _ _ hgua_act hfs_act hh_act h1' hfs_h)⟩)
      exact hfh.2 hhf
    · -- Case 2: `∀ δ, g_ua ≽ constAct δ`.
      have hall_le : ∀ δ : W.C, R g_ua (W.constAct δ) := by
        intro δ; apply Classical.byContradiction; intro hn
        have h' : R (W.constAct δ) g_ua := match h1.1 _ _ (W.const_act δ) hgua_act with
          | Or.inl h => h | Or.inr h => False.elim (hn h)
        exact habove ⟨δ, h', hn⟩
      by_cases hmax : ∃ δ : W.C, R (W.constAct δ) g_ua
      · -- Subcase 2a: `δ` is a maximum consequence (`∀ c, δ ≽ c`) and `δ ~ g_ua`.
        let ⟨δ, hδ⟩ := hmax
        have hδf : R (W.constAct δ) f := by
          apply h4 _ _ (W.const_act δ) hf
          intro E hE
          by_cases hδE : E δ
          · have e1 : (fun s => E (W.constAct δ s)) = (fun _ => True) := by
              funext s; apply propext; exact ⟨fun _ => trivial, fun _ => hδE⟩
            rw [e1]; exact W.ePref_le_univ_of_P7w h1 h2 h53 h6 h7w (hmeas.1 f E hf hE)
          · have e1 : (fun s => E (W.constAct δ s)) = (fun _ => False) := by
              funext s; apply propext; exact ⟨fun h => hδE h, False.elim⟩
            have e2 : (fun s => E (f s)) = (fun _ => False) := by
              funext s; apply propext; constructor
              · intro hfs; exact hδE (hE (f s) δ hfs
                  (h1.2 _ _ _ (W.const_act δ) hgua_act (W.const_act (f s)) hδ (hall_le (f s))))
              · exact False.elim
            rw [e1, e2]; exact W.ePref_refl hrefl h5 W.ev_empty
        exact hnot (h1.2 g (W.constAct δ) f hg (W.const_act δ) hf
          (h1.2 _ _ _ hg hgua_act (W.const_act δ) hequiv.1 (hall_le δ)) hδf)
      · -- Subcase 2b: `g_ua` is strictly preferred to every consequence → `P7w(ii)` on `A = S`!
        have hguaf : R g_ua f :=
          (h7w f g_ua (fun _ => True) hf hgua_act W.ev_univ ⟨W.s0, trivial⟩
            (fun _ _ _ _ _ _ _ => trivial)).2 (fun s _ => by
              rw [W.splice_eq_left]
              exact ⟨hall_le (f s), fun h => hmax ⟨f s, h⟩⟩)
        exact hnot (h1.2 g g_ua f hg hgua_act hf hequiv.1 hguaf)

/-- Corollary: Under `{P1, P2, P4, P5_ThreeConseq, P6, P7w}`, full `P7` holds whenever `g ∈ F_ua`. -/
theorem P7_for_UA_target_of_P7w {R : W.Pref}
    (h1 : W.P1_WeakOrder R) (hmeas : W.CumMeasurable R)
    (h2 : W.P2_UnambigSTP R) (h4 : W.P4_CumDom R)
    (h53 : W.P5_ThreeConseq R) (h6 : W.P6_Fineness R) (h7w : W.P7w_StrictGSW R)
    {f g : W.S → W.C} {A : W.S → Prop}
    (hf : W.isAct f) (hg : W.isUAAct g)
    (hA : W.isEvent A) (hne : ∃ s, A s) (hconv : W.IsFConvex R f A) :
    ((∀ s, A s → R (W.splice (W.constAct (f s)) A f) g) → R f g) ∧
    ((∀ s, A s → R g (W.splice (W.constAct (f s)) A f)) → R g f) := by
  have hrefl := W.P1_refl_of_complete h1.1
  exact W.P7_for_UA_equiv_of_P7w h1 hmeas h2 h4 h53 h6 h7w hf (W.uaAct_sub g hg) hg
    ⟨hrefl g (W.uaAct_sub g hg), hrefl g (W.uaAct_sub g hg)⟩ hA hne hconv

/--
**Theorem 6C (Unambiguous Monotonicity & Full `P3` on `F_ua` from `P7w` Alone!)**:
`{P1, P2, P4, P5_ThreeConseq, P6, P7w}` unconditionally proves `D ⊆ C → C ≽_ℓ D` for all
unambiguous events `D, C ∈ A_ua`, and hence both `P3a_UAMono` and verbatim `P3b_StrictUAMono`!
-/
theorem ePref_mono_UA_of_P7w {R : W.Pref}
    (h1 : W.P1_WeakOrder R) (hmeas : W.CumMeasurable R)
    (h2 : W.P2_UnambigSTP R) (h4 : W.P4_CumDom R)
    (h53 : W.P5_ThreeConseq R) (h6 : W.P6_Fineness R) (h7w : W.P7w_StrictGSW R)
    {D C : W.S → Prop} (hD : W.isUAEvent D) (hC : W.isUAEvent C) (hsub : ∀ s, D s → C s) :
    W.ePref R C D := by
  have hrefl := W.P1_refl_of_complete h1.1
  let ⟨α, β, γ, hαβ, hβγ⟩ := h53
  have hαγ : W.cStrict R α γ := W.cStrict_trans h1.2 hαβ hβγ
  have h5 : W.P5_Nontriv R := ⟨α, γ, hαγ⟩
  -- Same Three-Tier Sandwich, but using `P7_for_UA_target_of_P7w` since `gD, gC ∈ F_ua`!
  by_cases hDne : ∃ s, D s
  · by_cases hDiff : ∃ s, C s ∧ ¬ D s
    · let f := W.splice (W.constAct α) D (W.splice (W.constAct β) C (W.constAct γ))
      have hf : W.isAct f := W.splice_act _ _ D (W.const_act α)
        (W.splice_act _ _ C (W.const_act β) (W.const_act γ) (W.ua_sub C hC)) (W.ua_sub D hD)
      let gD := W.splice (W.constAct α) D (W.constAct γ)
      let gC := W.splice (W.constAct α) C (W.constAct γ)
      have hgD_ua : W.isUAAct gD := W.splice_uaAct _ _ D (W.const_uaAct α) (W.const_uaAct γ) hD
      have hgC_ua : W.isUAAct gC := W.splice_uaAct _ _ C (W.const_uaAct α) (W.const_uaAct γ) hC
      have hA1 : W.isEvent (fun s => ¬ D s) := W.ev_compl D (W.ua_sub D hD)
      have hA1_ne : ∃ s, ¬ D s := let ⟨s, _, hnd⟩ := hDiff; ⟨s, hnd⟩
      have hA1_conv : W.IsFConvex R f (fun s => ¬ D s) := by
        intro s s' _ hns _ hle _ hd'
        have hfs_le_β : W.cPref R β (f s) := by
          dsimp only [f]; rw [W.splice_neg _ _ _ hns]
          by_cases hc : C s
          · rw [W.splice_pos _ _ _ hc]; exact hrefl _ (W.const_act β)
          · rw [W.splice_neg _ _ _ hc]; exact hβγ.1
        have hfs'_eq : f s' = α := W.splice_pos _ _ _ hd'
        rw [hfs'_eq] at hle
        exact hαβ.2 (h1.2 _ _ _ (W.const_act β) (W.const_act (f s)) (W.const_act α) hfs_le_β hle)
      have hstep1 : R f gD :=
        (W.P7_for_UA_target_of_P7w h1 hmeas h2 h4 h53 h6 h7w hf hgD_ua hA1 hA1_ne hA1_conv).1
        (fun s hns => by
          by_cases hc : C s
          · have hfs : f s = β := by dsimp only [f]; rw [W.splice_neg _ _ _ hns, W.splice_pos _ _ _ hc]; rfl
            have heq : W.splice (W.constAct (f s)) (fun t => ¬ D t) f =
                W.splice (W.constAct α) D (W.constAct β) := by
              funext t; by_cases hdt : D t
              · rw [W.splice_neg _ _ _ (fun h => h hdt), W.splice_pos _ _ _ hdt]
                exact W.splice_pos _ _ _ hdt
              · rw [W.splice_pos _ _ _ hdt, W.splice_neg _ _ _ hdt, hfs]
            rw [heq]
            apply h4 (W.splice (W.constAct α) D (W.constAct β)) gD
              (W.isAct_splice (W.const_act α) (W.const_act β) (W.ua_sub D hD))
              (W.uaAct_sub gD hgD_ua)
            intro E hE
            by_cases hαE : E α
            · by_cases hβE : E β
              · by_cases hγE : E γ
                · have e1 : (fun t => E (W.splice (W.constAct α) D (W.constAct β) t)) = (fun _ => True) := by
                    funext t; apply propext; constructor
                    · intro _; trivial
                    · intro _; by_cases hdt : D t
                      · rw [W.splice_pos _ _ _ hdt]; exact hαE
                      · rw [W.splice_neg _ _ _ hdt]; exact hβE
                  have e2 : (fun t => E (gD t)) = (fun _ => True) := by
                    funext t; apply propext; constructor
                    · intro _; trivial
                    · intro _; dsimp only [gD]; by_cases hdt : D t
                      · rw [W.splice_pos _ _ _ hdt]; exact hαE
                      · rw [W.splice_neg _ _ _ hdt]; exact hγE
                  rw [e1, e2]; exact W.ePref_refl hrefl h5 W.ev_univ
                · have e1 : (fun t => E (W.splice (W.constAct α) D (W.constAct β) t)) = (fun _ => True) := by
                    funext t; apply propext; constructor
                    · intro _; trivial
                    · intro _; by_cases hdt : D t
                      · rw [W.splice_pos _ _ _ hdt]; exact hαE
                      · rw [W.splice_neg _ _ _ hdt]; exact hβE
                  have e2 : (fun t => E (gD t)) = D := by
                    funext t; apply propext; constructor
                    · intro ht; apply Classical.byContradiction; intro hndt
                      dsimp only [gD] at ht; rw [W.splice_neg _ _ _ hndt] at ht; exact hγE ht
                    · intro hdt; dsimp only [gD]; rw [W.splice_pos _ _ _ hdt]; exact hαE
                  rw [e1, e2]; exact W.ePref_le_univ_of_P7w h1 h2 h53 h6 h7w (W.ua_sub D hD)
              · have hγE : ¬ E γ := fun h => hβE (hE γ β h hβγ.1)
                have e1 : (fun t => E (W.splice (W.constAct α) D (W.constAct β) t)) = D := by
                  funext t; apply propext; constructor
                  · intro ht; apply Classical.byContradiction; intro hndt
                    rw [W.splice_neg _ _ _ hndt] at ht; exact hβE ht
                  · intro hdt; rw [W.splice_pos _ _ _ hdt]; exact hαE
                have e2 : (fun t => E (gD t)) = D := by
                  funext t; apply propext; constructor
                  · intro ht; apply Classical.byContradiction; intro hndt
                    dsimp only [gD] at ht; rw [W.splice_neg _ _ _ hndt] at ht; exact hγE ht
                  · intro hdt; dsimp only [gD]; rw [W.splice_pos _ _ _ hdt]; exact hαE
                rw [e1, e2]; exact W.ePref_refl hrefl h5 (W.ua_sub D hD)
            · have hβE : ¬ E β := fun h => hαE (hE β α h hαβ.1)
              have hγE : ¬ E γ := fun h => hαE (hE γ α h hαγ.1)
              have e1 : (fun t => E (W.splice (W.constAct α) D (W.constAct β) t)) = (fun _ => False) := by
                funext t; apply propext; constructor
                · intro ht; by_cases hdt : D t
                  · rw [W.splice_pos _ _ _ hdt] at ht; exact hαE ht
                  · rw [W.splice_neg _ _ _ hdt] at ht; exact hβE ht
                · exact False.elim
              have e2 : (fun t => E (gD t)) = (fun _ => False) := by
                funext t; apply propext; constructor
                · intro ht; dsimp only [gD] at ht; by_cases hdt : D t
                  · rw [W.splice_pos _ _ _ hdt] at ht; exact hαE ht
                  · rw [W.splice_neg _ _ _ hdt] at ht; exact hγE ht
                · exact False.elim
              rw [e1, e2]; exact W.ePref_refl hrefl h5 W.ev_empty
          · have hfs : f s = γ := by dsimp only [f]; rw [W.splice_neg _ _ _ hns, W.splice_neg _ _ _ hc]; rfl
            have heq : W.splice (W.constAct (f s)) (fun t => ¬ D t) f = gD := by
              funext t; dsimp only [gD]; by_cases hdt : D t
              · rw [W.splice_neg _ _ _ (fun h => h hdt), W.splice_pos _ _ _ hdt]
                dsimp only [f]; exact W.splice_pos _ _ _ hdt
              · rw [W.splice_pos _ _ _ hdt, W.splice_neg _ _ _ hdt, hfs]
            rw [heq]; exact hrefl gD (W.uaAct_sub gD hgD_ua))
      have hC_ne : ∃ s, C s := let ⟨s, hd⟩ := hDne; ⟨s, hsub s hd⟩
      have hA2_conv : W.IsFConvex R f C := by
        intro _ s' s'' _ hcs'' _ hle
        apply Classical.byContradiction; intro hncs'
        have hβ_le_fs'' : W.cPref R (f s'') β := by
          dsimp only [f]; by_cases hd'' : D s''
          · rw [W.splice_pos _ _ _ hd'']; exact hαβ.1
          · rw [W.splice_neg _ _ _ hd'', W.splice_pos _ _ _ hcs'']; exact hrefl _ (W.const_act β)
        have hfs'_eq : f s' = γ := by
          dsimp only [f]; have hnds' : ¬ D s' := fun hd' => hncs' (hsub s' hd')
          rw [W.splice_neg _ _ _ hnds', W.splice_neg _ _ _ hncs']; rfl
        rw [hfs'_eq] at hle
        exact hβγ.2 (h1.2 _ _ _ (W.const_act γ) (W.const_act (f s'')) (W.const_act β) hle hβ_le_fs'')
      have hstep2 : R gC f :=
        (W.P7_for_UA_target_of_P7w h1 hmeas h2 h4 h53 h6 h7w hf hgC_ua (W.ua_sub C hC) hC_ne hA2_conv).2
        (fun s hcs => by
          by_cases hds : D s
          · have hfs : f s = α := W.splice_pos _ _ _ hds
            have heq : W.splice (W.constAct (f s)) C f = gC := by
              funext t; dsimp only [gC]; by_cases hct : C t
              · rw [W.splice_pos _ _ _ hct, W.splice_pos _ _ _ hct, hfs]
              · have hndt : ¬ D t := fun hdt => hct (hsub t hdt)
                rw [W.splice_neg _ _ _ hct, W.splice_neg _ _ _ hct]
                dsimp only [f]; rw [W.splice_neg _ _ _ hndt, W.splice_neg _ _ _ hct]
            rw [heq]; exact hrefl gC (W.uaAct_sub gC hgC_ua)
          · have hfs : f s = β := by dsimp only [f]; rw [W.splice_neg _ _ _ hds, W.splice_pos _ _ _ hcs]; rfl
            have heq : W.splice (W.constAct (f s)) C f = W.splice (W.constAct β) C (W.constAct γ) := by
              funext t; by_cases hct : C t
              · rw [W.splice_pos _ _ _ hct, W.splice_pos _ _ _ hct, hfs]
              · have hndt : ¬ D t := fun hdt => hct (hsub t hdt)
                rw [W.splice_neg _ _ _ hct, W.splice_neg _ _ _ hct]
                dsimp only [f]; rw [W.splice_neg _ _ _ hndt, W.splice_neg _ _ _ hct]
            rw [heq]
            apply h4 gC (W.splice (W.constAct β) C (W.constAct γ)) (W.uaAct_sub gC hgC_ua)
              (W.isAct_splice (W.const_act β) (W.const_act γ) (W.ua_sub C hC))
            intro E hE
            by_cases hαE : E α
            · by_cases hβE : E β
              · by_cases hγE : E γ
                · have e1 : (fun t => E (gC t)) = (fun _ => True) := by
                    funext t; apply propext; constructor
                    · intro _; trivial
                    · intro _; dsimp only [gC]; by_cases hct : C t
                      · rw [W.splice_pos _ _ _ hct]; exact hαE
                      · rw [W.splice_neg _ _ _ hct]; exact hγE
                  have e2 : (fun t => E (W.splice (W.constAct β) C (W.constAct γ) t)) = (fun _ => True) := by
                    funext t; apply propext; constructor
                    · intro _; trivial
                    · intro _; by_cases hct : C t
                      · rw [W.splice_pos _ _ _ hct]; exact hβE
                      · rw [W.splice_neg _ _ _ hct]; exact hγE
                  rw [e1, e2]; exact W.ePref_refl hrefl h5 W.ev_univ
                · have e1 : (fun t => E (gC t)) = C := by
                    funext t; apply propext; constructor
                    · intro ht; apply Classical.byContradiction; intro hnct
                      dsimp only [gC] at ht; rw [W.splice_neg _ _ _ hnct] at ht; exact hγE ht
                    · intro hct; dsimp only [gC]; rw [W.splice_pos _ _ _ hct]; exact hαE
                  have e2 : (fun t => E (W.splice (W.constAct β) C (W.constAct γ) t)) = C := by
                    funext t; apply propext; constructor
                    · intro ht; apply Classical.byContradiction; intro hnct
                      rw [W.splice_neg _ _ _ hnct] at ht; exact hγE ht
                    · intro hct; rw [W.splice_pos _ _ _ hct]; exact hβE
                  rw [e1, e2]; exact W.ePref_refl hrefl h5 (W.ua_sub C hC)
              · have hγE : ¬ E γ := fun h => hβE (hE γ β h hβγ.1)
                have e1 : (fun t => E (gC t)) = C := by
                  funext t; apply propext; constructor
                  · intro ht; apply Classical.byContradiction; intro hnct
                    dsimp only [gC] at ht; rw [W.splice_neg _ _ _ hnct] at ht; exact hγE ht
                  · intro hct; dsimp only [gC]; rw [W.splice_pos _ _ _ hct]; exact hαE
                have e2 : (fun t => E (W.splice (W.constAct β) C (W.constAct γ) t)) = (fun _ => False) := by
                  funext t; apply propext; constructor
                  · intro ht; by_cases hct : C t
                    · rw [W.splice_pos _ _ _ hct] at ht; exact hβE ht
                    · rw [W.splice_neg _ _ _ hct] at ht; exact hγE ht
                  · exact False.elim
                rw [e1, e2]; exact W.ePref_ge_empty_of_P7w h1 h2 h53 h6 h7w (W.ua_sub C hC)
            · have hβE : ¬ E β := fun h => hαE (hE β α h hαβ.1)
              have hγE : ¬ E γ := fun h => hαE (hE γ α h hαγ.1)
              have e1 : (fun t => E (gC t)) = (fun _ => False) := by
                funext t; apply propext; constructor
                · intro ht; dsimp only [gC] at ht; by_cases hct : C t
                  · rw [W.splice_pos _ _ _ hct] at ht; exact hαE ht
                  · rw [W.splice_neg _ _ _ hct] at ht; exact hγE ht
                · exact False.elim
              have e2 : (fun t => E (W.splice (W.constAct β) C (W.constAct γ) t)) = (fun _ => False) := by
                funext t; apply propext; constructor
                · intro ht; by_cases hct : C t
                  · rw [W.splice_pos _ _ _ hct] at ht; exact hβE ht
                  · rw [W.splice_neg _ _ _ hct] at ht; exact hγE ht
                · exact False.elim
              rw [e1, e2]; exact W.ePref_refl hrefl h5 W.ev_empty)
      exact ⟨α, γ, hαγ, h1.2 gC f gD (W.uaAct_sub gC hgC_ua) hf (W.uaAct_sub gD hgD_ua) hstep2 hstep1⟩
    · have heq : C = D := by
        funext s; apply propext; constructor
        · intro hc; apply Classical.byContradiction; intro hnd; exact hDiff ⟨s, hc, hnd⟩
        · exact hsub s
      rw [heq]; exact W.ePref_refl hrefl h5 (W.ua_sub D hD)
  · have heq : D = (fun _ => False) := by
      funext s; apply propext; exact ⟨fun hd => hDne ⟨s, hd⟩, False.elim⟩
    rw [heq]; exact W.ePref_ge_empty_of_P7w h1 h2 h53 h6 h7w (W.ua_sub C hC)

theorem P3_UA_of_P7w {R : W.Pref}
    (h1 : W.P1_WeakOrder R) (hmeas : W.CumMeasurable R)
    (h2 : W.P2_UnambigSTP R) (h4 : W.P4_CumDom R)
    (h53 : W.P5_ThreeConseq R) (h6 : W.P6_Fineness R) (h7w : W.P7w_StrictGSW R) :
    W.P3a_UAMono R ∧ W.P3b_StrictUAMono R := by
  have hrefl := W.P1_refl_of_complete h1.1
  let ⟨α, β, γ, hαβ, hβγ⟩ := h53
  have h5 : W.P5_Nontriv R := ⟨α, γ, W.cStrict_trans h1.2 hαβ hβγ⟩
  have hmonoUA : ∀ D C, W.isUAEvent D → W.isUAEvent C → (∀ s, D s → C s) → W.ePref R C D :=
    fun D C hD hC hsub => W.ePref_mono_UA_of_P7w h1 hmeas h2 h4 h53 h6 h7w hD hC hsub
  constructor
  · intro A f α' β' hAua hfua hαβ'
    have h1ua : W.isUAAct (W.splice (W.constAct α') A f) := W.isUAAct_splice (W.const_uaAct α') hfua hAua
    have h2ua : W.isUAAct (W.splice (W.constAct β') A f) := W.isUAAct_splice (W.const_uaAct β') hfua hAua
    apply h4 _ _ (W.uaAct_sub _ h1ua) (W.uaAct_sub _ h2ua)
    intro E hE
    apply hmonoUA _ _ (hmeas.2 _ E h2ua hE) (hmeas.2 _ E h1ua hE)
    intro s hs; by_cases ha : A s
    · rw [W.splice_pos _ _ _ ha] at hs ⊢; exact hE β' α' hs hαβ'
    · rw [W.splice_neg _ _ _ ha] at hs ⊢; exact hs
  · exact W.P3b_from_strictForm h1.1 (W.P3b_strict_from_uaMono hrefl h1.2 hmeas h2 h4 h5 hmonoUA)

/--
**Theorem 6D (Full `P7` and `P3` from `P7w` under Unambiguous Equivalence or Order-Density)**:
1. Whenever every act admits an unambiguous equivalent (Lemma A.1–A.2 of Sarin & Wakker 1992),
   `{P1, P2, P4, P5_ThreeConseq, P6, P7w}` recovers FULL `P7` and FULL `P3`!
2. Independently, whenever `(F, ≽)` is order-dense, `P1 + P7w` alone recovers FULL `P7`!
-/
theorem P7_and_P3_of_P7w_and_uaEquiv {R : W.Pref}
    (h1 : W.P1_WeakOrder R) (hmeas : W.CumMeasurable R)
    (h2 : W.P2_UnambigSTP R) (h4 : W.P4_CumDom R)
    (h53 : W.P5_ThreeConseq R) (h6 : W.P6_Fineness R) (h7w : W.P7w_StrictGSW R)
    (huaEq : ∀ g, W.isAct g → ∃ g_ua, W.isUAAct g_ua ∧ W.indiff R g g_ua) :
    W.P7_GSW R ∧ W.P3_Full R := by
  have h7 : W.P7_GSW R := fun f g A hf hg hA hne hconv =>
    let ⟨g_ua, hgua, heq⟩ := huaEq g hg
    W.P7_for_UA_equiv_of_P7w h1 hmeas h2 h4 h53 h6 h7w hf hg hgua heq hA hne hconv
  exact ⟨h7, W.P3_redundant_in_SW92 h1 hmeas h2 h4 h53 h7⟩

def OrderDense (R : W.Pref) : Prop :=
  ∀ f g, W.isAct f → W.isAct g → W.strict R f g →
    ∃ h, W.isAct h ∧ W.strict R f h ∧ W.strict R h g

theorem P7_of_P7w_and_orderDense {R : W.Pref}
    (h1 : W.P1_WeakOrder R) (hdense : W.OrderDense R) (h7w : W.P7w_StrictGSW R) :
    W.P7_GSW R := by
  intro f g A hf hg hA hne hconv
  constructor
  · intro hall
    apply Classical.byContradiction; intro hnot
    have hgf : W.strict R g f :=
      ⟨match h1.1 _ _ hg hf with | Or.inl h => h | Or.inr h => False.elim (hnot h), hnot⟩
    let ⟨h, hh, hgh, hhf⟩ := hdense g f hg hf hgf
    have hfh : R f h := (h7w f h A hf hh hA hne hconv).1 (fun s hs => by
      have hfs := W.splice_act _ _ A (W.const_act (f s)) hf hA
      exact ⟨h1.2 _ _ _ hfs hg hh (hall s hs) hgh.1,
             fun hhfs => hgh.2 (h1.2 _ _ _ hh hfs hg hhfs (hall s hs))⟩)
    exact hhf.2 hfh
  · intro hall
    apply Classical.byContradiction; intro hnot
    have hfg : W.strict R f g :=
      ⟨match h1.1 _ _ hf hg with | Or.inl h => h | Or.inr h => False.elim (hnot h), hnot⟩
    let ⟨h, hh, hfh, hhg⟩ := hdense f g hf hg hfg
    have hhf : R h f := (h7w f h A hf hh hA hne hconv).2 (fun s hs => by
      have hfs := W.splice_act _ _ A (W.const_act (f s)) hf hA
      exact ⟨h1.2 _ _ _ hh hg hfs hhg.1 (hall s hs),
             fun hfsh => hhg.2 (h1.2 _ _ _ hg hfs hh (hall s hs) hfsh)⟩)
    exact hfh.2 hhf

end SWSpace

/-! ## Part IV: Exact Rational Arithmetic & Fair Coin-Flip Cylinder Algebra -/

def pow2 : Nat → Nat
  | 0 => 1
  | k + 1 => 2 * pow2 k

theorem pow2_succ (k : Nat) : pow2 (k + 1) = 2 * pow2 k := rfl

theorem pow2_pos : ∀ k : Nat, 0 < pow2 k
  | 0 => Nat.zero_lt_one
  | k + 1 => by rw [pow2_succ]; have := pow2_pos k; omega

theorem pow2_gt : ∀ k : Nat, k < pow2 k
  | 0 => Nat.zero_lt_one
  | k + 1 => by rw [pow2_succ]; have := pow2_gt k; omega

/-- Exact rational numbers `num / den` with strictly positive denominator. -/
structure Q where
  num : Int
  den : Nat
  den_pos : 0 < den

def qOfInt (z : Int) : Q := ⟨z, 1, Nat.zero_lt_one⟩
def qZero : Q := qOfInt 0
def qOne : Q := qOfInt 1
def qHalf : Q := ⟨1, 2, by omega⟩
def qInvPow2 (k : Nat) : Q := ⟨1, pow2 k, pow2_pos k⟩

def qLe (a b : Q) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)
def qLt (a b : Q) : Prop := a.num * (b.den : Int) < b.num * (a.den : Int)
def qEq (a b : Q) : Prop := a.num * (b.den : Int) = b.num * (a.den : Int)

instance : DecidableRel qLe := fun a b => inferInstanceAs (Decidable (a.num * (b.den : Int) ≤ b.num * (a.den : Int)))
instance : DecidableRel qLt := fun a b => inferInstanceAs (Decidable (a.num * (b.den : Int) < b.num * (a.den : Int)))
instance : DecidableRel qEq := fun a b => inferInstanceAs (Decidable (a.num * (b.den : Int) = b.num * (a.den : Int)))

def qAdd (a b : Q) : Q :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def qSub (a b : Q) : Q :=
  ⟨a.num * (b.den : Int) - b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def qMul (a b : Q) : Q :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def qDivPow2 (a : Q) (k : Nat) : Q :=
  ⟨a.num, a.den * pow2 k, Nat.mul_pos a.den_pos (pow2_pos k)⟩

def qMin (a b : Q) : Q := if qLe a b then a else b
def qMax (a b : Q) : Q := if qLe a b then b else a

theorem qDen_pos_int (a : Q) : (0 : Int) < (a.den : Int) := by
  have := a.den_pos; omega

theorem qLe_refl (a : Q) : qLe a a := Int.le_refl _

theorem qLe_total (a b : Q) : qLe a b ∨ qLe b a := by
  unfold qLe; omega

theorem qLt_iff_not_qLe (a b : Q) : qLt a b ↔ ¬ qLe b a := by
  unfold qLt qLe; omega

theorem qLe_of_qLt {a b : Q} (h : qLt a b) : qLe a b := by
  unfold qLt at h; unfold qLe; omega

theorem qLe_of_qEq {a b : Q} (h : qEq a b) : qLe a b := by
  unfold qEq at h; unfold qLe; omega

theorem qEq_symm {a b : Q} (h : qEq a b) : qEq b a := h.symm

theorem qEq_refl (a : Q) : qEq a a := rfl

theorem int_mul_le_of_pos {x y c : Int} (hc : 0 < c) (h : x * c ≤ y * c) : x ≤ y := by
  apply Classical.byContradiction; intro hnot
  have h2 : 0 < (x - y) * c := Int.mul_pos (by omega) hc
  have h3 : (x - y) * c = x * c - y * c := Int.sub_mul x y c
  omega

theorem int_mul_lt_of_pos {x y c : Int} (hc : 0 < c) (h : x * c < y * c) : x < y := by
  apply Classical.byContradiction; intro hnot
  have h1 : 0 ≤ (x - y) * c := Int.mul_nonneg (by omega) (by omega)
  have h2 : (x - y) * c = x * c - y * c := Int.sub_mul x y c
  omega

theorem int_mul_eq_of_pos {x y c : Int} (hc : 0 < c) (h : x * c = y * c) : x = y :=
  Int.le_antisymm (int_mul_le_of_pos hc (by omega)) (int_mul_le_of_pos hc (by omega))

theorem qLe_trans {a b c : Q} (h1 : qLe a b) (h2 : qLe b c) : qLe a c := by
  unfold qLe at h1 h2 ⊢
  have hda := qDen_pos_int a
  have hdb := qDen_pos_int b
  have hdc := qDen_pos_int c
  have m1 : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h1 (by omega)
  have m2 : b.num * (c.den : Int) * (a.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h2 (by omega)
  have e1 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
  have e2 : a.num * (b.den : Int) * (c.den : Int) = a.num * (c.den : Int) * (b.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (c.den : Int), ← Int.mul_assoc]
  have e3 : c.num * (b.den : Int) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]
  rw [e1] at m1
  have m3 := Int.le_trans m1 m2
  rw [e2, e3] at m3
  exact int_mul_le_of_pos hdb m3

theorem qLt_of_le_of_lt {a b c : Q} (h1 : qLe a b) (h2 : qLt b c) : qLt a c := by
  rw [qLt_iff_not_qLe] at h2 ⊢; intro hca; exact h2 (qLe_trans hca h1)

theorem qLt_of_lt_of_le {a b c : Q} (h1 : qLt a b) (h2 : qLe b c) : qLt a c := by
  rw [qLt_iff_not_qLe] at h1 ⊢; intro hca; exact h1 (qLe_trans h2 hca)

theorem qEq_trans {a b c : Q} (h1 : qEq a b) (h2 : qEq b c) : qEq a c := by
  have l1 := qLe_trans (qLe_of_qEq h1) (qLe_of_qEq h2)
  have l2 := qLe_trans (qLe_of_qEq h2.symm) (qLe_of_qEq h1.symm)
  unfold qLe at l1 l2; unfold qEq; omega

theorem qLe_congr {a a' b b' : Q} (ha : qEq a a') (hb : qEq b b') : qLe a b ↔ qLe a' b' :=
  ⟨fun h => qLe_trans (qLe_of_qEq ha.symm) (qLe_trans h (qLe_of_qEq hb)),
   fun h => qLe_trans (qLe_of_qEq ha) (qLe_trans h (qLe_of_qEq hb.symm))⟩

theorem qAdd_comm (a b : Q) : qEq (qAdd a b) (qAdd b a) := by
  unfold qEq qAdd; simp only [Int.ofNat_mul]
  rw [Int.add_comm (a.num * ↑b.den) (b.num * ↑a.den), Int.mul_comm (↑a.den) (↑b.den)]

theorem qAdd_assoc (a b c : Q) : qEq (qAdd (qAdd a b) c) (qAdd a (qAdd b c)) := by
  unfold qEq qAdd
  simp only [Int.ofNat_mul, Int.add_mul, Int.mul_add]
  have e1 : a.num * ↑b.den * ↑c.den * (↑a.den * (↑b.den * ↑c.den)) =
            a.num * (↑b.den * ↑c.den) * (↑a.den * ↑b.den * ↑c.den) := by
    simp only [Int.mul_assoc]
  have e2 : b.num * ↑a.den * ↑c.den * (↑a.den * (↑b.den * ↑c.den)) =
            b.num * ↑c.den * ↑a.den * (↑a.den * ↑b.den * ↑c.den) := by
    rw [Int.mul_assoc b.num ↑a.den ↑c.den, Int.mul_comm (↑a.den) (↑c.den), ← Int.mul_assoc b.num ↑c.den ↑a.den]
    simp only [Int.mul_assoc]
  have e3 : c.num * (↑a.den * ↑b.den) * (↑a.den * (↑b.den * ↑c.den)) =
            c.num * ↑b.den * ↑a.den * (↑a.den * ↑b.den * ↑c.den) := by
    calc c.num * (↑a.den * ↑b.den) * (↑a.den * (↑b.den * ↑c.den))
        = c.num * (↑b.den * ↑a.den) * (↑a.den * (↑b.den * ↑c.den)) := by rw [Int.mul_comm (↑a.den) (↑b.den)]
      _ = c.num * ↑b.den * ↑a.den * (↑a.den * ↑b.den * ↑c.den) := by simp only [Int.mul_assoc]
  omega

theorem qAdd_zero_right (a : Q) : qEq (qAdd a qZero) a := by
  unfold qEq qAdd qZero qOfInt; simp only [Int.ofNat_mul, Int.ofNat_one, Int.mul_one, Int.zero_mul, Int.add_zero]

theorem qAdd_mono {a b c d : Q} (h1 : qLe a b) (h2 : qLe c d) : qLe (qAdd a c) (qAdd b d) := by
  unfold qLe at h1 h2 ⊢; unfold qAdd; simp only [Int.ofNat_mul, Int.add_mul]
  have hda := qDen_pos_int a; have hdb := qDen_pos_int b
  have hdc := qDen_pos_int c; have hdd := qDen_pos_int d
  have m1 : a.num * ↑b.den * (↑c.den * ↑d.den) ≤ b.num * ↑a.den * (↑c.den * ↑d.den) :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.mul_nonneg (by omega) (by omega))
  have m2 : c.num * ↑d.den * (↑a.den * ↑b.den) ≤ d.num * ↑c.den * (↑a.den * ↑b.den) :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.mul_nonneg (by omega) (by omega))
  have t1 : a.num * ↑c.den * (↑b.den * ↑d.den) = a.num * ↑b.den * (↑c.den * ↑d.den) := by
    calc a.num * ↑c.den * (↑b.den * ↑d.den)
        = a.num * (↑c.den * ↑b.den) * ↑d.den := by simp only [Int.mul_assoc]
      _ = a.num * (↑b.den * ↑c.den) * ↑d.den := by rw [Int.mul_comm (↑c.den) (↑b.den)]
      _ = a.num * ↑b.den * (↑c.den * ↑d.den) := by simp only [Int.mul_assoc]
  have t2 : b.num * ↑d.den * (↑a.den * ↑c.den) = b.num * ↑a.den * (↑c.den * ↑d.den) := by
    calc b.num * ↑d.den * (↑a.den * ↑c.den)
        = b.num * (↑d.den * ↑a.den) * ↑c.den := by simp only [Int.mul_assoc]
      _ = b.num * (↑a.den * ↑d.den) * ↑c.den := by rw [Int.mul_comm (↑d.den) (↑a.den)]
      _ = b.num * ↑a.den * (↑d.den * ↑c.den) := by simp only [Int.mul_assoc]
      _ = b.num * ↑a.den * (↑c.den * ↑d.den) := by rw [Int.mul_comm (↑d.den) (↑c.den)]
  have t3 : c.num * ↑a.den * (↑b.den * ↑d.den) = c.num * ↑d.den * (↑a.den * ↑b.den) := by
    calc c.num * ↑a.den * (↑b.den * ↑d.den)
        = c.num * (↑a.den * ↑b.den) * ↑d.den := by simp only [Int.mul_assoc]
      _ = c.num * (↑d.den * (↑a.den * ↑b.den)) := by rw [Int.mul_assoc, Int.mul_comm (↑a.den * ↑b.den) ↑d.den]
      _ = c.num * ↑d.den * (↑a.den * ↑b.den) := by rw [← Int.mul_assoc]
  have t4 : d.num * ↑b.den * (↑a.den * ↑c.den) = d.num * ↑c.den * (↑a.den * ↑b.den) := by
    calc d.num * ↑b.den * (↑a.den * ↑c.den)
        = d.num * (↑b.den * ↑a.den) * ↑c.den := by simp only [Int.mul_assoc]
      _ = d.num * (↑a.den * ↑b.den) * ↑c.den := by rw [Int.mul_comm (↑b.den) (↑a.den)]
      _ = d.num * (↑c.den * (↑a.den * ↑b.den)) := by rw [Int.mul_assoc, Int.mul_comm (↑a.den * ↑b.den) ↑c.den]
      _ = d.num * ↑c.den * (↑a.den * ↑b.den) := by rw [← Int.mul_assoc]
  omega

theorem qAdd_strict_left {a b c d : Q} (h1 : qLt a b) (h2 : qLe c d) : qLt (qAdd a c) (qAdd b d) := by
  unfold qLt at h1 ⊢; unfold qLe at h2; unfold qAdd; simp only [Int.ofNat_mul, Int.add_mul]
  have hda := qDen_pos_int a; have hdb := qDen_pos_int b
  have hdc := qDen_pos_int c; have hdd := qDen_pos_int d
  have m1 : a.num * ↑b.den * (↑c.den * ↑d.den) < b.num * ↑a.den * (↑c.den * ↑d.den) := by
    have hpos : (0 : Int) < ↑c.den * ↑d.den := Int.mul_pos hdc hdd
    have hdiff : (0 : Int) < (b.num * ↑a.den - a.num * ↑b.den) * (↑c.den * ↑d.den) :=
      Int.mul_pos (by omega) hpos
    rw [Int.sub_mul] at hdiff; omega
  have m2 : c.num * ↑d.den * (↑a.den * ↑b.den) ≤ d.num * ↑c.den * (↑a.den * ↑b.den) :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.mul_nonneg (by omega) (by omega))
  have t1 : a.num * ↑c.den * (↑b.den * ↑d.den) = a.num * ↑b.den * (↑c.den * ↑d.den) := by
    calc a.num * ↑c.den * (↑b.den * ↑d.den)
        = a.num * (↑c.den * ↑b.den) * ↑d.den := by simp only [Int.mul_assoc]
      _ = a.num * (↑b.den * ↑c.den) * ↑d.den := by rw [Int.mul_comm (↑c.den) (↑b.den)]
      _ = a.num * ↑b.den * (↑c.den * ↑d.den) := by simp only [Int.mul_assoc]
  have t2 : b.num * ↑d.den * (↑a.den * ↑c.den) = b.num * ↑a.den * (↑c.den * ↑d.den) := by
    calc b.num * ↑d.den * (↑a.den * ↑c.den)
        = b.num * (↑d.den * ↑a.den) * ↑c.den := by simp only [Int.mul_assoc]
      _ = b.num * (↑a.den * ↑d.den) * ↑c.den := by rw [Int.mul_comm (↑d.den) (↑a.den)]
      _ = b.num * ↑a.den * (↑d.den * ↑c.den) := by simp only [Int.mul_assoc]
      _ = b.num * ↑a.den * (↑c.den * ↑d.den) := by rw [Int.mul_comm (↑d.den) (↑c.den)]
  have t3 : c.num * ↑a.den * (↑b.den * ↑d.den) = c.num * ↑d.den * (↑a.den * ↑b.den) := by
    calc c.num * ↑a.den * (↑b.den * ↑d.den)
        = c.num * (↑a.den * ↑b.den) * ↑d.den := by simp only [Int.mul_assoc]
      _ = c.num * (↑d.den * (↑a.den * ↑b.den)) := by rw [Int.mul_assoc, Int.mul_comm (↑a.den * ↑b.den) ↑d.den]
      _ = c.num * ↑d.den * (↑a.den * ↑b.den) := by rw [← Int.mul_assoc]
  have t4 : d.num * ↑b.den * (↑a.den * ↑c.den) = d.num * ↑c.den * (↑a.den * ↑b.den) := by
    calc d.num * ↑b.den * (↑a.den * ↑c.den)
        = d.num * (↑b.den * ↑a.den) * ↑c.den := by simp only [Int.mul_assoc]
      _ = d.num * (↑a.den * ↑b.den) * ↑c.den := by rw [Int.mul_comm (↑b.den) (↑a.den)]
      _ = d.num * (↑c.den * (↑a.den * ↑b.den)) := by rw [Int.mul_assoc, Int.mul_comm (↑a.den * ↑b.den) ↑c.den]
      _ = d.num * ↑c.den * (↑a.den * ↑b.den) := by rw [← Int.mul_assoc]
  omega

theorem qAdd_strict_right {a b c d : Q} (h1 : qLe a b) (h2 : qLt c d) : qLt (qAdd a c) (qAdd b d) := by
  have h := qAdd_strict_left h2 h1
  exact qLt_of_le_of_lt (qLe_of_qEq (qAdd_comm a c)) (qLt_of_lt_of_le h (qLe_of_qEq (qAdd_comm d b)))

theorem qAdd_congr {a a' b b' : Q} (ha : qEq a a') (hb : qEq b b') : qEq (qAdd a b) (qAdd a' b') := by
  have l1 := qAdd_mono (qLe_of_qEq ha) (qLe_of_qEq hb)
  have l2 := qAdd_mono (qLe_of_qEq ha.symm) (qLe_of_qEq hb.symm)
  unfold qLe at l1 l2; unfold qEq; omega

theorem qAdd_cancel_right {a b c : Q} : qLe (qAdd a c) (qAdd b c) ↔ qLe a b := by
  constructor
  · intro h
    apply Classical.byContradiction; intro hnot
    have hba : qLt b a := (qLt_iff_not_qLe b a).2 hnot
    have hlt := qAdd_strict_left hba (qLe_refl c)
    exact (qLt_iff_not_qLe _ _).1 hlt h
  · intro h; exact qAdd_mono h (qLe_refl c)

theorem qDivPow2_le_iff {a b : Q} (k : Nat) : qLe (qDivPow2 a k) (qDivPow2 b k) ↔ qLe a b := by
  unfold qLe qDivPow2; simp only [Int.ofNat_mul]
  have hp : (0 : Int) < (pow2 k : Int) := by have := pow2_pos k; omega
  rw [← Int.mul_assoc, ← Int.mul_assoc]
  exact ⟨fun h => int_mul_le_of_pos hp h, fun h => Int.mul_le_mul_of_nonneg_right h (by omega)⟩

theorem qDivPow2_lt_iff {a b : Q} (k : Nat) : qLt (qDivPow2 a k) (qDivPow2 b k) ↔ qLt a b := by
  rw [qLt_iff_not_qLe, qLt_iff_not_qLe, qDivPow2_le_iff]

theorem qDivPow2_eq_iff {a b : Q} (k : Nat) : qEq (qDivPow2 a k) (qDivPow2 b k) ↔ qEq a b := by
  constructor
  · intro h
    have l1 := (qDivPow2_le_iff k).1 (qLe_of_qEq h)
    have l2 := (qDivPow2_le_iff k).1 (qLe_of_qEq h.symm)
    unfold qLe at l1 l2; unfold qEq; omega
  · intro h
    have l1 := (qDivPow2_le_iff k).2 (qLe_of_qEq h)
    have l2 := (qDivPow2_le_iff k).2 (qLe_of_qEq h.symm)
    unfold qLe at l1 l2; unfold qEq; omega

theorem qDivPow2_double (a : Q) (k : Nat) : qEq (qDivPow2 (qAdd a a) (k + 1)) (qDivPow2 a k) := by
  unfold qEq qDivPow2 qAdd
  dsimp only []
  rw [pow2_succ]
  simp only [Int.ofNat_mul, Int.add_mul]
  have h2 : a.num * (↑a.den * ↑a.den * (↑(2 : Nat) * ↑(pow2 k))) =
            2 * (a.num * ↑a.den * (↑a.den * ↑(pow2 k))) := by
    have htwo : (↑(2 : Nat) : Int) = 2 := rfl
    rw [htwo]
    calc a.num * (↑a.den * ↑a.den * (2 * ↑(pow2 k)))
        = a.num * ↑a.den * (↑a.den * (2 * ↑(pow2 k))) := by simp only [Int.mul_assoc]
      _ = a.num * ↑a.den * (2 * (↑a.den * ↑(pow2 k))) := by
          rw [← Int.mul_assoc (↑a.den) 2, Int.mul_comm (↑a.den) 2, Int.mul_assoc, Int.mul_assoc, ← Int.mul_assoc a.num]
      _ = (a.num * ↑a.den) * 2 * (↑a.den * ↑(pow2 k)) := by rw [← Int.mul_assoc (a.num * ↑a.den) 2]
      _ = 2 * (a.num * ↑a.den) * (↑a.den * ↑(pow2 k)) := by rw [Int.mul_comm (a.num * ↑a.den) 2]
      _ = 2 * (a.num * ↑a.den * (↑a.den * ↑(pow2 k))) := by simp only [Int.mul_assoc]
  omega

theorem qMul_nonneg_mono {a b c d : Q} (ha : qLe qZero a) (hc : qLe qZero c)
    (h1 : qLe a b) (h2 : qLe c d) : qLe (qMul a c) (qMul b d) := by
  unfold qLe at ha hc h1 h2 ⊢; unfold qZero qOfInt at ha hc; unfold qMul
  simp only [Int.ofNat_mul, Int.ofNat_one, Int.mul_one, Int.zero_mul] at ha hc ⊢
  have hda := qDen_pos_int a; have hdb := qDen_pos_int b
  have hdd := qDen_pos_int d
  have hb0 : 0 ≤ b.num := by
    have : 0 ≤ b.num * ↑a.den := Int.le_trans (Int.mul_nonneg ha (by omega)) h1
    apply Classical.byContradiction; intro hnb
    have : b.num * ↑a.den < 0 := by
      have := Int.mul_pos (show 0 < -b.num by omega) hda
      have e : (-b.num) * ↑a.den = -(b.num * ↑a.den) := Int.neg_mul b.num ↑a.den
      omega
    omega
  have m1 : a.num * ↑b.den * (c.num * ↑d.den) ≤ b.num * ↑a.den * (c.num * ↑d.den) :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.mul_nonneg hc (by omega))
  have m2 : c.num * ↑d.den * (b.num * ↑a.den) ≤ d.num * ↑c.den * (b.num * ↑a.den) :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.mul_nonneg hb0 (by omega))
  rw [Int.mul_comm (b.num * ↑a.den) (c.num * ↑d.den)] at m1
  have m3 := Int.le_trans m1 m2
  have eL : a.num * c.num * (↑b.den * ↑d.den) = a.num * ↑b.den * (c.num * ↑d.den) := by
    calc a.num * c.num * (↑b.den * ↑d.den)
        = a.num * (c.num * ↑b.den) * ↑d.den := by simp only [Int.mul_assoc]
      _ = a.num * (↑b.den * c.num) * ↑d.den := by rw [Int.mul_comm c.num ↑b.den]
      _ = a.num * ↑b.den * (c.num * ↑d.den) := by simp only [Int.mul_assoc]
  have eR : b.num * d.num * (↑a.den * ↑c.den) = d.num * ↑c.den * (b.num * ↑a.den) := by
    calc b.num * d.num * (↑a.den * ↑c.den)
        = b.num * (d.num * ↑a.den) * ↑c.den := by simp only [Int.mul_assoc]
      _ = b.num * (↑a.den * d.num) * ↑c.den := by rw [Int.mul_comm d.num ↑a.den]
      _ = (b.num * ↑a.den) * (d.num * ↑c.den) := by simp only [Int.mul_assoc]
      _ = d.num * ↑c.den * (b.num * ↑a.den) := Int.mul_comm _ _
  rw [eL, eR]; exact m3

theorem qSq_strict_mono {a b : Q} (ha : qLe qZero a) (h : qLt a b) : qLt (qMul a a) (qMul b b) := by
  unfold qLe qZero qOfInt at ha; unfold qLt at h ⊢; unfold qMul
  simp only [Int.ofNat_mul, Int.ofNat_one, Int.mul_one, Int.zero_mul] at ha ⊢
  have hdb := qDen_pos_int b
  have hb_pos : 0 < b.num * ↑a.den := by
    have : 0 ≤ a.num * ↑b.den := Int.mul_nonneg ha (by omega)
    omega
  have hsum : 0 < a.num * ↑b.den + b.num * ↑a.den := by
    have : 0 ≤ a.num * ↑b.den := Int.mul_nonneg ha (by omega)
    omega
  have hdiff : 0 < b.num * ↑a.den - a.num * ↑b.den := by omega
  have hprod : 0 < (b.num * ↑a.den - a.num * ↑b.den) * (a.num * ↑b.den + b.num * ↑a.den) :=
    Int.mul_pos hdiff hsum
  have hexp : (b.num * ↑a.den - a.num * ↑b.den) * (a.num * ↑b.den + b.num * ↑a.den) =
      b.num * b.num * (↑a.den * ↑a.den) - a.num * a.num * (↑b.den * ↑b.den) := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add]
    have e1 : b.num * ↑a.den * (a.num * ↑b.den) = a.num * ↑b.den * (b.num * ↑a.den) := Int.mul_comm _ _
    have e2 : b.num * ↑a.den * (b.num * ↑a.den) = b.num * b.num * (↑a.den * ↑a.den) := by
      calc b.num * ↑a.den * (b.num * ↑a.den)
          = b.num * (↑a.den * b.num) * ↑a.den := by simp only [Int.mul_assoc]
        _ = b.num * (b.num * ↑a.den) * ↑a.den := by rw [Int.mul_comm ↑a.den b.num]
        _ = b.num * b.num * (↑a.den * ↑a.den) := by simp only [Int.mul_assoc]
    have e3 : a.num * ↑b.den * (a.num * ↑b.den) = a.num * a.num * (↑b.den * ↑b.den) := by
      calc a.num * ↑b.den * (a.num * ↑b.den)
          = a.num * (↑b.den * a.num) * ↑b.den := by simp only [Int.mul_assoc]
        _ = a.num * (a.num * ↑b.den) * ↑b.den := by rw [Int.mul_comm ↑b.den a.num]
        _ = a.num * a.num * (↑b.den * ↑b.den) := by simp only [Int.mul_assoc]
    omega
  omega

theorem qMin_le_left (a b : Q) : qLe (qMin a b) a := by
  unfold qMin; split
  · exact qLe_refl a
  · rename_i h; exact qLe_of_qLt ((qLt_iff_not_qLe b a).2 h)

theorem qMin_le_right (a b : Q) : qLe (qMin a b) b := by
  unfold qMin; split
  · assumption
  · exact qLe_refl b

theorem qMin_mono {a b c d : Q} (h1 : qLe a b) (h2 : qLe c d) : qLe (qMin a c) (qMin b d) := by
  unfold qMin; split
  · split
    · exact h1
    · exact qLe_trans (by assumption) h2
  · split
    · rename_i hnot _; exact qLe_trans (qLe_of_qLt ((qLt_iff_not_qLe c a).2 hnot)) h1
    · exact h2

theorem exists_invPow2_lt {a b : Q} (h : qLt a b) : ∃ m : Nat, qLt (qAdd a (qInvPow2 m)) b := by
  -- `b - a > 0`, so `(b.num * a.den - a.num * b.den) ≥ 1`, pick `m = a.den * b.den`!
  refine ⟨a.den * b.den, ?_⟩
  unfold qLt at h ⊢; unfold qAdd qInvPow2
  simp only [Int.ofNat_mul, Int.ofNat_one, Int.add_mul, Int.one_mul]
  have hgt : a.den * b.den < pow2 (a.den * b.den) := pow2_gt (a.den * b.den)
  have hdiff : (1 : Int) ≤ b.num * ↑a.den - a.num * ↑b.den := by omega
  have hp : (0 : Int) < ↑(pow2 (a.den * b.den)) := by have := pow2_pos (a.den * b.den); omega
  have hmul : (1 : Int) * ↑(pow2 (a.den * b.den)) ≤ (b.num * ↑a.den - a.num * ↑b.den) * ↑(pow2 (a.den * b.den)) :=
    Int.mul_le_mul_of_nonneg_right hdiff (by omega)
  rw [Int.sub_mul, Int.one_mul] at hmul
  have e1 : a.num * ↑(pow2 (a.den * b.den)) * ↑b.den = a.num * ↑b.den * ↑(pow2 (a.den * b.den)) := by
    rw [Int.mul_assoc, Int.mul_comm (↑(pow2 (a.den * b.den))) ↑b.den, ← Int.mul_assoc]
  have e2 : b.num * (↑a.den * ↑(pow2 (a.den * b.den))) = b.num * ↑a.den * ↑(pow2 (a.den * b.den)) := by
    rw [← Int.mul_assoc]
  omega

theorem exists_two_invPow2_lt {a b : Q} (h : qLt a b) :
    ∃ m : Nat, qLt (qAdd a (qAdd (qInvPow2 m) (qInvPow2 m))) b := by
  let ⟨m, hm⟩ := exists_invPow2_lt h
  refine ⟨m + 1, ?_⟩
  have heq : qEq (qAdd (qInvPow2 (m + 1)) (qInvPow2 (m + 1))) (qInvPow2 m) := by
    unfold qEq qAdd qInvPow2
    dsimp only []
    rw [pow2_succ]
    simp only [Int.ofNat_mul, Int.one_mul]
    have htwo : (↑(2 : Nat) : Int) = 2 := rfl
    rw [htwo]
    have e1 : ((2 : Int) * ↑(pow2 m) + 2 * ↑(pow2 m)) * ↑(pow2 m) = 4 * (↑(pow2 m) * ↑(pow2 m)) := by
      rw [Int.add_mul, Int.mul_assoc]; omega
    have e2 : (2 : Int) * ↑(pow2 m) * (2 * ↑(pow2 m)) = 4 * (↑(pow2 m) * ↑(pow2 m)) := by
      calc (2 : Int) * ↑(pow2 m) * (2 * ↑(pow2 m))
          = 2 * (↑(pow2 m) * 2) * ↑(pow2 m) := by simp only [Int.mul_assoc]
        _ = 2 * (2 * ↑(pow2 m)) * ↑(pow2 m) := by rw [Int.mul_comm (↑(pow2 m)) 2]
        _ = (2 * 2) * (↑(pow2 m) * ↑(pow2 m)) := by simp only [Int.mul_assoc]
        _ = 4 * (↑(pow2 m) * ↑(pow2 m)) := rfl
    omega
  exact qLt_of_le_of_lt (qLe_of_qEq (qAdd_congr (qEq_refl a) heq)) hm

/-! ### Fair Coin-Flip Space `Ω = Nat → Bool` and Cylinder Integration -/

abbrev CoinSpace := Nat → Bool

def consBit (b : Bool) (ω : CoinSpace) : CoinSpace :=
  fun i => match i with | 0 => b | j + 1 => ω j

def DependsOn {α : Type} (k : Nat) (f : CoinSpace → α) : Prop :=
  ∀ ω₁ ω₂ : CoinSpace, (∀ i, i < k → ω₁ i = ω₂ i) → f ω₁ = f ω₂

def IsCylEvent (A : CoinSpace → Prop) : Prop := ∃ k, DependsOn k A
def IsCylAct {C : Type} (f : CoinSpace → C) : Prop := ∃ k, DependsOn k f

theorem dep_mono {α : Type} {f : CoinSpace → α} {k₁ k₂ : Nat}
    (h : DependsOn k₁ f) (hle : k₁ ≤ k₂) : DependsOn k₂ f :=
  fun ω₁ ω₂ heq => h ω₁ ω₂ (fun i hi => heq i (by omega))

theorem dep_comp {α β : Type} {f : CoinSpace → α} (g : α → β) {k : Nat}
    (h : DependsOn k f) : DependsOn k (fun ω => g (f ω)) :=
  fun ω₁ ω₂ heq => congrArg g (h ω₁ ω₂ heq)

theorem dep_const {α : Type} (c : α) : DependsOn 0 (fun _ => c) :=
  fun _ _ _ => rfl

theorem dep_consBit {α : Type} {f : CoinSpace → α} {k : Nat} (b : Bool)
    (h : DependsOn (k + 1) f) : DependsOn k (fun ω => f (consBit b ω)) := by
  intro ω₁ ω₂ heq
  apply h
  intro i hi
  cases i with
  | zero => rfl
  | succ j => exact heq j (by omega)

theorem dep_splice {C : Type} {f g : CoinSpace → C} {A : CoinSpace → Prop} {kf kg kA : Nat}
    (hf : DependsOn kf f) (hg : DependsOn kg g) (hA : DependsOn kA A) :
    DependsOn (Nat.max kf (Nat.max kg kA)) (spliceFn f A g) := by
  intro ω₁ ω₂ heq
  have h1 : kf ≤ Nat.max kf (Nat.max kg kA) := Nat.le_max_left _ _
  have h2 : kg ≤ Nat.max kf (Nat.max kg kA) := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have h3 : kA ≤ Nat.max kf (Nat.max kg kA) := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  have hf' : f ω₁ = f ω₂ := hf ω₁ ω₂ (fun i hi => heq i (Nat.lt_of_lt_of_le hi h1))
  have hg' : g ω₁ = g ω₂ := hg ω₁ ω₂ (fun i hi => heq i (Nat.lt_of_lt_of_le hi h2))
  have hA' : A ω₁ = A ω₂ := hA ω₁ ω₂ (fun i hi => heq i (Nat.lt_of_lt_of_le hi h3))
  unfold spliceFn; rw [hf', hg', hA']

/-- Canonical enumeration of all `2^k` cylinder representatives of length `k`. -/
def allPrefixes : Nat → List CoinSpace
  | 0 => [fun _ => false]
  | k + 1 => (allPrefixes k).map (consBit false) ++ (allPrefixes k).map (consBit true)

theorem allPrefixes_len : ∀ k, (allPrefixes k).length = pow2 k
  | 0 => rfl
  | k + 1 => by
    unfold allPrefixes pow2
    rw [List.length_append, List.length_map, List.length_map, allPrefixes_len k]
    omega

theorem mem_allPrefixes_match : ∀ (k : Nat) (ω : CoinSpace),
    ∃ ω' ∈ allPrefixes k, ∀ i, i < k → ω' i = ω i
  | 0, _ => ⟨fun _ => false, List.Mem.head _, fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
  | k + 1, ω => by
    let tail : CoinSpace := fun j => ω (j + 1)
    let ⟨ω', hmem, hmatch⟩ := mem_allPrefixes_match k tail
    refine ⟨consBit (ω 0) ω', ?_, ?_⟩
    · unfold allPrefixes
      cases ω 0
      · exact List.mem_append_left _ (List.mem_map_of_mem (consBit false) hmem)
      · exact List.mem_append_right _ (List.mem_map_of_mem (consBit true) hmem)
    · intro i hi
      cases i with
      | zero => rfl
      | succ j => exact hmatch j (by omega)

def listSumQ : List Q → Q
  | [] => qZero
  | x :: xs => qAdd x (listSumQ xs)

theorem listSumQ_append : ∀ xs ys : List Q, qEq (listSumQ (xs ++ ys)) (qAdd (listSumQ xs) (listSumQ ys))
  | [], ys => by
    change qEq (listSumQ ys) (qAdd qZero (listSumQ ys))
    exact qEq_symm (qEq_trans (qAdd_comm qZero (listSumQ ys)) (qAdd_zero_right (listSumQ ys)))
  | x :: xs, ys => by
    change qEq (qAdd x (listSumQ (xs ++ ys))) (qAdd (qAdd x (listSumQ xs)) (listSumQ ys))
    exact qEq_trans (qAdd_congr (qEq_refl x) (listSumQ_append xs ys)) (qEq_symm (qAdd_assoc x (listSumQ xs) (listSumQ ys)))

theorem listSumQ_mono : ∀ {xs ys : List Q} (hlen : xs.length = ys.length),
    (∀ i (hi : i < xs.length), qLe (xs.get ⟨i, hi⟩) (ys.get ⟨i, hlen ▸ hi⟩)) →
    qLe (listSumQ xs) (listSumQ ys)
  | [], [], _, _ => qLe_refl qZero
  | x :: xs, y :: ys, hlen, hall => by
    unfold listSumQ
    apply qAdd_mono (hall 0 (Nat.zero_lt_succ _))
    exact listSumQ_mono (by simp at hlen; exact hlen) (fun i hi => hall (i + 1) (Nat.succ_lt_succ hi))

theorem listSumQ_strict : ∀ {xs ys : List Q} (hlen : xs.length = ys.length),
    (∀ i (hi : i < xs.length), qLe (xs.get ⟨i, hi⟩) (ys.get ⟨i, hlen ▸ hi⟩)) →
    (∃ i, ∃ hi : i < xs.length, qLt (xs.get ⟨i, hi⟩) (ys.get ⟨i, hlen ▸ hi⟩)) →
    qLt (listSumQ xs) (listSumQ ys)
  | [], [], _, _, ⟨_, hi, _⟩ => False.elim (Nat.not_lt_zero _ hi)
  | x :: xs, y :: ys, hlen, hall, ⟨i, hi, hlt⟩ => by
    unfold listSumQ
    cases i with
    | zero =>
      exact qAdd_strict_left hlt (listSumQ_mono (by simp at hlen; exact hlen)
        (fun j hj => hall (j + 1) (Nat.succ_lt_succ hj)))
    | succ j =>
      exact qAdd_strict_right (hall 0 (Nat.zero_lt_succ _))
        (listSumQ_strict (by simp at hlen; exact hlen)
          (fun r hr => hall (r + 1) (Nat.succ_lt_succ hr))
          ⟨j, Nat.lt_of_succ_lt_succ hi, hlt⟩)

theorem listSumQ_map_add : ∀ (l : List α) (f g : α → Q),
    qEq (listSumQ (l.map (fun x => qAdd (f x) (g x)))) (qAdd (listSumQ (l.map f)) (listSumQ (l.map g)))
  | [], _, _ => by unfold listSumQ; exact qEq_symm (qAdd_zero_right qZero)
  | x :: xs, f, g => by
    unfold listSumQ
    have ih := listSumQ_map_add xs f g
    have s1 := qAdd_congr (qEq_refl (qAdd (f x) (g x))) ih
    -- `(fx + gx) + (sf + sg) = (fx + sf) + (gx + sg)`
    have s2 : qEq (qAdd (qAdd (f x) (g x)) (qAdd (listSumQ (xs.map f)) (listSumQ (xs.map g))))
                  (qAdd (qAdd (f x) (listSumQ (xs.map f))) (qAdd (g x) (listSumQ (xs.map g)))) := by
      have a1 := qAdd_assoc (f x) (g x) (qAdd (listSumQ (xs.map f)) (listSumQ (xs.map g)))
      have a2 := qAdd_congr (qEq_refl (f x)) (qEq_symm (qAdd_assoc (g x) (listSumQ (xs.map f)) (listSumQ (xs.map g))))
      have a3 := qAdd_congr (qEq_refl (f x)) (qAdd_congr (qAdd_comm (g x) (listSumQ (xs.map f))) (qEq_refl (listSumQ (xs.map g))))
      have a4 := qAdd_congr (qEq_refl (f x)) (qAdd_assoc (listSumQ (xs.map f)) (g x) (listSumQ (xs.map g)))
      have a5 := qEq_symm (qAdd_assoc (f x) (listSumQ (xs.map f)) (qAdd (g x) (listSumQ (xs.map g))))
      exact qEq_trans a1 (qEq_trans a2 (qEq_trans a3 (qEq_trans a4 a5)))
    exact qEq_trans s1 s2

/-- Exact cylinder average of `F : CoinSpace → Q` at depth `k`. -/
def coinSumQ (k : Nat) (F : CoinSpace → Q) : Q :=
  listSumQ ((allPrefixes k).map F)

def coinAvgQ (k : Nat) (F : CoinSpace → Q) : Q :=
  qDivPow2 (coinSumQ k F) k

theorem allPrefixes_succ (k : Nat) :
    allPrefixes (k + 1) = (allPrefixes k).map (consBit false) ++ (allPrefixes k).map (consBit true) := rfl

theorem coinSumQ_succ (k : Nat) (F : CoinSpace → Q) :
    qEq (coinSumQ (k + 1) F)
        (qAdd (coinSumQ k (fun ω => F (consBit false ω)))
              (coinSumQ k (fun ω => F (consBit true ω)))) := by
  unfold coinSumQ
  rw [allPrefixes_succ, List.map_append, List.map_map, List.map_map]
  exact listSumQ_append _ _

theorem coinSumQ_congr {k : Nat} {F G : CoinSpace → Q} (h : ∀ ω, F ω = G ω) :
    coinSumQ k F = coinSumQ k G := by
  unfold coinSumQ; have : F = G := funext h; rw [this]

theorem coinAvgQ_succ_of_dep {k : Nat} {F : CoinSpace → Q} (hF : DependsOn k F) :
    qEq (coinAvgQ (k + 1) F) (coinAvgQ k F) := by
  -- Show `coinSumQ k (F ∘ consBit false) = coinSumQ k F` and same for `true`? Wait:
  -- `consBit false ω` shifts bits! Instead, prove directly by induction on `k` that
  -- `qEq (coinSumQ (k+1) F) (qAdd (coinSumQ k F) (coinSumQ k F))`!
  have hdup : ∀ (m : Nat) (G : CoinSpace → Q), DependsOn m G →
      qEq (coinSumQ (m + 1) G) (qAdd (coinSumQ m G) (coinSumQ m G)) := by
    intro m; induction m with
    | zero =>
      intro G hG
      have h1 : G (consBit false (fun _ => false)) = G (fun _ => false) :=
        hG _ _ (fun _ hi => False.elim (Nat.not_lt_zero _ hi))
      have h2 : G (consBit true (fun _ => false)) = G (fun _ => false) :=
        hG _ _ (fun _ hi => False.elim (Nat.not_lt_zero _ hi))
      unfold coinSumQ allPrefixes listSumQ
      simp only [List.map, List.append]
      rw [h1, h2]
      exact qEq_trans (qAdd_congr (qEq_refl _) (qAdd_zero_right _))
        (qEq_symm (qAdd_congr (qAdd_zero_right _) (qAdd_zero_right _)))
    | succ m ih =>
      intro G hG
      have hG0 : DependsOn m (fun ω => G (consBit false ω)) := dep_consBit false hG
      have hG1 : DependsOn m (fun ω => G (consBit true ω)) := dep_consBit true hG
      have s0 := coinSumQ_succ (m + 1) G
      have s1 := qAdd_congr (ih _ hG0) (ih _ hG1)
      have s2 := coinSumQ_succ m G
      -- `(a + a) + (b + b) = (a + b) + (a + b)`
      have swap : ∀ a b : Q, qEq (qAdd (qAdd a a) (qAdd b b)) (qAdd (qAdd a b) (qAdd a b)) := by
        intro a b
        have t1 := qAdd_assoc a a (qAdd b b)
        have t2 := qAdd_congr (qEq_refl a) (qEq_symm (qAdd_assoc a b b))
        have t3 := qAdd_congr (qEq_refl a) (qAdd_congr (qAdd_comm a b) (qEq_refl b))
        have t4 := qAdd_congr (qEq_refl a) (qAdd_assoc b a b)
        have t5 := qEq_symm (qAdd_assoc a b (qAdd a b))
        exact qEq_trans t1 (qEq_trans t2 (qEq_trans t3 (qEq_trans t4 t5)))
      exact qEq_trans s0 (qEq_trans s1 (qEq_trans (swap _ _) (qAdd_congr (qEq_symm s2) (qEq_symm s2))))
  unfold coinAvgQ
  exact qEq_trans ((qDivPow2_eq_iff (k + 1)).2 (hdup k F hF)) (qDivPow2_double (coinSumQ k F) k)

theorem coinAvgQ_add_of_dep {k : Nat} {F : CoinSpace → Q} (hF : DependsOn k F) :
    ∀ d : Nat, qEq (coinAvgQ (k + d) F) (coinAvgQ k F)
  | 0 => qEq_refl _
  | d + 1 =>
    qEq_trans (coinAvgQ_succ_of_dep (dep_mono hF (Nat.le_add_right k d))) (coinAvgQ_add_of_dep hF d)

theorem coinAvgQ_eq_of_dep {k₁ k₂ : Nat} {F : CoinSpace → Q}
    (h1 : DependsOn k₁ F) (h2 : DependsOn k₂ F) :
    qEq (coinAvgQ k₁ F) (coinAvgQ k₂ F) := by
  by_cases hle : k₁ ≤ k₂
  · have heq : k₁ + (k₂ - k₁) = k₂ := by omega
    have h := coinAvgQ_add_of_dep h1 (k₂ - k₁)
    rw [heq] at h; exact qEq_symm h
  · have heq : k₂ + (k₁ - k₂) = k₁ := by omega
    have h := coinAvgQ_add_of_dep h2 (k₁ - k₂)
    rw [heq] at h; exact h

/-- Depth-independent exact cylinder integral `μ(F)` for any `IsCylAct F`. -/
noncomputable def cylAvg (F : CoinSpace → Q) (hF : IsCylAct F) : Q :=
  coinAvgQ (Classical.choose hF) F

theorem cylAvg_eq_coinAvgQ {F : CoinSpace → Q} (hF : IsCylAct F) {k : Nat} (hk : DependsOn k F) :
    qEq (cylAvg F hF) (coinAvgQ k F) :=
  coinAvgQ_eq_of_dep (Classical.choose_spec hF) hk

/-- Indicator function `1_A : CoinSpace → Q` of an event `A`. -/
noncomputable def indQ (A : CoinSpace → Prop) : CoinSpace → Q :=
  fun ω => @ite Q (A ω) (Classical.propDecidable (A ω)) qOne qZero

theorem dep_indQ {A : CoinSpace → Prop} {k : Nat} (hA : DependsOn k A) : DependsOn k (indQ A) := by
  intro ω₁ ω₂ heq; unfold indQ; rw [hA ω₁ ω₂ heq]

/-- Prefix equivalence of two coin sequences on the first `m` bits. -/
def EqPrefix (m : Nat) (ω₁ ω₂ : CoinSpace) : Prop :=
  ∀ i : Nat, i < m → ω₁ i = ω₂ i

theorem allPrefixes_unique : ∀ (m : Nat) (j k : Nat) (hj : j < (allPrefixes m).length)
    (hk : k < (allPrefixes m).length),
    EqPrefix m ((allPrefixes m).get ⟨j, hj⟩) ((allPrefixes m).get ⟨k, hk⟩) → j = k
  | 0, j, k, hj, hk, _ => by
    unfold allPrefixes at hj hk; simp at hj hk; omega
  | m + 1, j, k, hj, hk, heq => by
    have hlen : (allPrefixes m).length = pow2 m := allPrefixes_len m
    have hleft_len : ((allPrefixes m).map (consBit false)).length = pow2 m := by
      rw [List.length_map, hlen]
    have hget : ∀ (idx : Nat) (hidx : idx < (allPrefixes (m + 1)).length),
        (∃ h1 : idx < pow2 m, (allPrefixes (m + 1)).get ⟨idx, hidx⟩ =
          consBit false ((allPrefixes m).get ⟨idx, by omega⟩)) ∨
        (∃ h2 : pow2 m ≤ idx ∧ idx - pow2 m < pow2 m, (allPrefixes (m + 1)).get ⟨idx, hidx⟩ =
          consBit true ((allPrefixes m).get ⟨idx - pow2 m, by omega⟩)) := by
      intro idx hidx
      have hidx' : idx < ((allPrefixes m).map (consBit false) ++ (allPrefixes m).map (consBit true)).length := hidx
      by_cases hlt : idx < ((allPrefixes m).map (consBit false)).length
      · left; refine ⟨by omega, ?_⟩
        change (((allPrefixes m).map (consBit false) ++ (allPrefixes m).map (consBit true)).get ⟨idx, hidx'⟩) = _
        rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_append_left _ _ hlt, List.getElem_map]
      · right
        have hlen_tot : (allPrefixes (m + 1)).length = pow2 (m + 1) := allPrefixes_len (m + 1)
        rw [pow2_succ] at hlen_tot
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        have hge : ¬ idx < ((allPrefixes m).map (consBit false)).length := hlt
        change (((allPrefixes m).map (consBit false) ++ (allPrefixes m).map (consBit true)).get ⟨idx, hidx'⟩) = _
        rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_append_right _ _ hge, List.getElem_map]
        · simp only [hleft_len]
        · simp only [List.length_map, hlen, hleft_len]; omega
    cases hget j hj with
    | inl hjL =>
      let ⟨hj1, hj_eq⟩ := hjL
      cases hget k hk with
      | inl hkL =>
        let ⟨hk1, hk_eq⟩ := hkL
        apply allPrefixes_unique m j k (by omega) (by omega)
        intro i hi
        have h := heq (i + 1) (Nat.succ_lt_succ hi)
        rw [hj_eq, hk_eq] at h; exact h
      | inr hkR =>
        let ⟨_, hk_eq⟩ := hkR
        have h0 := heq 0 (Nat.zero_lt_succ m)
        rw [hj_eq, hk_eq] at h0; exact False.elim (Bool.false_ne_true h0)
    | inr hjR =>
      let ⟨hj2, hj_eq⟩ := hjR
      cases hget k hk with
      | inl hkL =>
        let ⟨_, hk_eq⟩ := hkL
        have h0 := heq 0 (Nat.zero_lt_succ m)
        rw [hj_eq, hk_eq] at h0; exact False.elim (Bool.false_ne_true h0.symm)
      | inr hkR =>
        let ⟨hk2, hk_eq⟩ := hkR
        have hsub : j - pow2 m = k - pow2 m := by
          apply allPrefixes_unique m (j - pow2 m) (k - pow2 m) (by omega) (by omega)
          intro i hi
          have h := heq (i + 1) (Nat.succ_lt_succ hi)
          rw [hj_eq, hk_eq] at h; exact h
        omega

/-- Cylinder cell partition of depth `m`: `2^m` pairwise disjoint unambiguous events of measure `1 / 2^m`. -/
def coinCell (m : Nat) (j : Fin (pow2 m)) : CoinSpace → Prop :=
  fun ω => EqPrefix m ω ((allPrefixes m).get ⟨j.val, Nat.lt_of_lt_of_eq j.isLt (allPrefixes_len m).symm⟩)

theorem dep_coinCell (m : Nat) (j : Fin (pow2 m)) : DependsOn m (coinCell m j) := by
  intro ω₁ ω₂ heq; apply propext
  exact ⟨fun h i hi => by rw [← heq i hi]; exact h i hi,
         fun h i hi => by rw [heq i hi]; exact h i hi⟩

theorem coinCell_cover (m : Nat) (ω : CoinSpace) : ∃ j : Fin (pow2 m), coinCell m j ω := by
  let ⟨ω', hmem, hmatch⟩ := mem_allPrefixes_match m ω
  have hex : ∃ idx : Fin (allPrefixes m).length, (allPrefixes m).get idx = ω' := by
    have hmem_iff : ∀ (l : List CoinSpace) (x : CoinSpace), x ∈ l → ∃ idx : Fin l.length, l.get idx = x := by
      intro l; induction l with
      | nil => intro _ h; cases h
      | cons a tl ih =>
        intro x h; cases h with
        | head => exact ⟨⟨0, Nat.zero_lt_succ _⟩, rfl⟩
        | tail _ htl =>
          let ⟨idx, hidx⟩ := ih x htl
          exact ⟨⟨idx.val + 1, Nat.succ_lt_succ idx.isLt⟩, hidx⟩
    exact hmem_iff (allPrefixes m) ω' hmem
  let ⟨idx, hidx⟩ := hex
  have hlt : idx.val < pow2 m := by rw [← allPrefixes_len m]; exact idx.isLt
  refine ⟨⟨idx.val, hlt⟩, ?_⟩
  intro i hi
  change ω i = ((allPrefixes m).get ⟨idx.val, Nat.lt_of_lt_of_eq hlt (allPrefixes_len m).symm⟩) i
  have hfin : (⟨idx.val, Nat.lt_of_lt_of_eq hlt (allPrefixes_len m).symm⟩ : Fin (allPrefixes m).length) = idx :=
    Fin.ext rfl
  rw [hfin, hidx]; exact (hmatch i hi).symm

theorem coinCell_disjoint (m : Nat) (j k : Fin (pow2 m)) (ω : CoinSpace)
    (hj : coinCell m j ω) (hk : coinCell m k ω) : j = k := by
  apply Fin.ext
  apply allPrefixes_unique m j.val k.val (by rw [allPrefixes_len]; exact j.isLt) (by rw [allPrefixes_len]; exact k.isLt)
  intro i hi
  exact (hj i hi).symm.trans (hk i hi)

theorem listSumQ_zeros : ∀ (l : List Q), (∀ x ∈ l, x = qZero) → qEq (listSumQ l) qZero
  | [], _ => qEq_refl qZero
  | x :: xs, hall => by
    unfold listSumQ
    have hx : x = qZero := hall x (List.Mem.head _)
    have hxs := listSumQ_zeros xs (fun y hy => hall y (List.Mem.tail _ hy))
    rw [hx]
    exact qEq_trans (qAdd_congr (qEq_refl qZero) hxs) (qAdd_zero_right qZero)

theorem listSumQ_single_one : ∀ (l : List CoinSpace) (j : Nat) (_hj : j < l.length) (P : CoinSpace → Prop),
    (∀ idx (hidx : idx < l.length), P (l.get ⟨idx, hidx⟩) ↔ idx = j) →
    qEq (listSumQ (l.map (indQ P))) qOne
  | [], _, hj, _, _ => False.elim (Nat.not_lt_zero _ hj)
  | x :: xs, 0, _, P, hiff => by
    simp only [List.map_cons, listSumQ]
    have hx : indQ P x = qOne := by
      unfold indQ; exact if_pos ((hiff 0 (Nat.zero_lt_succ _)).2 rfl)
    have hxs : qEq (listSumQ (xs.map (indQ P))) qZero := by
      apply listSumQ_zeros
      intro y hy
      have hmem : ∀ (ys : List CoinSpace), (∀ i (hi : i < ys.length), ¬ P (ys.get ⟨i, hi⟩)) →
          ∀ z ∈ ys.map (indQ P), z = qZero := by
        intro ys; induction ys with
        | nil => intro _ _ hz; cases hz
        | cons a tl ih =>
          intro hall z hz; cases hz with
          | head => unfold indQ; exact if_neg (hall 0 (Nat.zero_lt_succ _))
          | tail _ htl => exact ih (fun i hi => hall (i + 1) (Nat.succ_lt_succ hi)) z htl
      exact hmem xs (fun i hi hpi => by
        have := (hiff (i + 1) (Nat.succ_lt_succ hi)).1 hpi; omega) y hy
    rw [hx]
    exact qEq_trans (qAdd_congr (qEq_refl qOne) hxs) (qAdd_zero_right qOne)
  | x :: xs, j + 1, hj, P, hiff => by
    simp only [List.map_cons, listSumQ]
    have hx : indQ P x = qZero := by
      unfold indQ; apply if_neg; intro hpx
      have := (hiff 0 (Nat.zero_lt_succ _)).1 hpx; omega
    have ih := listSumQ_single_one xs j (Nat.lt_of_succ_lt_succ hj) P
      (fun idx hidx => by
        have h := hiff (idx + 1) (Nat.succ_lt_succ hidx)
        exact ⟨fun hp => by have := h.1 hp; omega, fun heq => h.2 (by omega)⟩)
    rw [hx]
    exact qEq_trans (qAdd_congr (qEq_refl qZero) ih)
      (qEq_trans (qAdd_comm qZero qOne) (qAdd_zero_right qOne))

theorem coinAvgQ_coinCell (m : Nat) (j : Fin (pow2 m)) :
    qEq (coinAvgQ m (indQ (coinCell m j))) (qInvPow2 m) := by
  unfold coinAvgQ coinSumQ
  have h1 : qEq (listSumQ ((allPrefixes m).map (indQ (coinCell m j)))) qOne := by
    apply listSumQ_single_one (allPrefixes m) j.val (by rw [allPrefixes_len]; exact j.isLt) (coinCell m j)
    intro idx hidx; constructor
    · intro hp; exact allPrefixes_unique m idx j.val hidx (by rw [allPrefixes_len]; exact j.isLt) hp
    · intro heq; subst heq; intro i _; rfl
  have h2 := (qDivPow2_eq_iff m).2 h1
  -- `qDivPow2 qOne m = qInvPow2 m`
  have h3 : qEq (qDivPow2 qOne m) (qInvPow2 m) := by
    unfold qEq qDivPow2 qOne qOfInt qInvPow2; simp only [Int.ofNat_mul, Int.ofNat_one, Int.one_mul]
  exact qEq_trans h2 h3

/-- Difference bound: changing a `[0, 1]`-valued cylinder function on a single cell `coinCell m j`
    changes `coinAvgQ` by at most `1 / 2^m`. -/
theorem coinAvgQ_change_on_cell {k m : Nat} {F G : CoinSpace → Q} {j : Fin (pow2 m)}
    (hF : DependsOn k F) (hG : DependsOn k G)
    (hF01 : ∀ ω, qLe qZero (F ω) ∧ qLe (F ω) qOne)
    (hG01 : ∀ ω, qLe qZero (G ω) ∧ qLe (G ω) qOne)
    (hagree : ∀ ω, ¬ coinCell m j ω → F ω = G ω) :
    qLe (coinAvgQ k F) (qAdd (coinAvgQ k G) (qInvPow2 m)) ∧
    qLe (coinAvgQ k G) (qAdd (coinAvgQ k F) (qInvPow2 m)) := by
  let d := Nat.max k m
  have hFd : DependsOn d F := dep_mono hF (Nat.le_max_left k m)
  have hGd : DependsOn d G := dep_mono hG (Nat.le_max_left k m)
  have hCd : DependsOn d (indQ (coinCell m j)) := dep_mono (dep_indQ (dep_coinCell m j)) (Nat.le_max_right k m)
  have hbound : ∀ (A B : CoinSpace → Q),
      (∀ ω, qLe qZero (A ω) ∧ qLe (A ω) qOne) →
      (∀ ω, qLe qZero (B ω) ∧ qLe (B ω) qOne) →
      (∀ ω, ¬ coinCell m j ω → A ω = B ω) →
      qLe (coinAvgQ d A) (qAdd (coinAvgQ d B) (coinAvgQ d (indQ (coinCell m j)))) := by
    intro A B hA01 hB01 hag
    -- Pointwise `A ω ≤ B ω + indQ (coinCell m j) ω`!
    have hpt : ∀ ω, qLe (A ω) (qAdd (B ω) (indQ (coinCell m j) ω)) := by
      intro ω; by_cases hc : coinCell m j ω
      · unfold indQ; rw [if_pos hc]
        exact qLe_trans (hA01 ω).2
          (qLe_trans (qLe_of_qEq (qEq_symm (qAdd_zero_right qOne)))
            (qLe_trans (qLe_of_qEq (qAdd_comm qOne qZero)) (qAdd_mono (hB01 ω).1 (qLe_refl qOne))))
      · unfold indQ; rw [if_neg hc, hag ω hc]
        exact qLe_of_qEq (qEq_symm (qAdd_zero_right (B ω)))
    have hsum_le : qLe (coinSumQ d A) (coinSumQ d (fun ω => qAdd (B ω) (indQ (coinCell m j) ω))) := by
      unfold coinSumQ
      apply listSumQ_mono (by rw [List.length_map, List.length_map])
      intro i hi; simp only [List.get_eq_getElem, List.getElem_map]; exact hpt _
    have hsum_add : qEq (coinSumQ d (fun ω => qAdd (B ω) (indQ (coinCell m j) ω)))
                        (qAdd (coinSumQ d B) (coinSumQ d (indQ (coinCell m j)))) :=
      listSumQ_map_add (allPrefixes d) B (indQ (coinCell m j))
    have hdiv_add : ∀ a b : Q, qEq (qDivPow2 (qAdd a b) d) (qAdd (qDivPow2 a d) (qDivPow2 b d)) := by
      intro a b; unfold qEq qDivPow2 qAdd
      simp only [Int.ofNat_mul, Int.add_mul]
      have e1 : a.num * ↑b.den * (↑a.den * ↑(pow2 d) * (↑b.den * ↑(pow2 d))) =
                a.num * (↑b.den * ↑(pow2 d)) * (↑a.den * ↑b.den * ↑(pow2 d)) := by
        calc a.num * ↑b.den * (↑a.den * ↑(pow2 d) * (↑b.den * ↑(pow2 d)))
            = a.num * (↑b.den * (↑a.den * ↑(pow2 d) * ↑b.den)) * ↑(pow2 d) := by simp only [Int.mul_assoc]
          _ = a.num * (↑b.den * (↑(pow2 d) * (↑a.den * ↑b.den))) * ↑(pow2 d) := by
              rw [Int.mul_comm (↑a.den) (↑(pow2 d)), Int.mul_assoc (↑(pow2 d)) (↑a.den) (↑b.den)]
          _ = a.num * (↑b.den * ↑(pow2 d)) * (↑a.den * ↑b.den * ↑(pow2 d)) := by simp only [Int.mul_assoc]
      have e2 : b.num * ↑a.den * (↑a.den * ↑(pow2 d) * (↑b.den * ↑(pow2 d))) =
                b.num * (↑a.den * ↑(pow2 d)) * (↑a.den * ↑b.den * ↑(pow2 d)) := by
        calc b.num * ↑a.den * (↑a.den * ↑(pow2 d) * (↑b.den * ↑(pow2 d)))
            = b.num * (↑a.den * (↑a.den * ↑(pow2 d) * ↑b.den)) * ↑(pow2 d) := by simp only [Int.mul_assoc]
          _ = b.num * (↑a.den * (↑(pow2 d) * (↑a.den * ↑b.den))) * ↑(pow2 d) := by
              rw [Int.mul_comm (↑a.den) (↑(pow2 d)), Int.mul_assoc (↑(pow2 d)) (↑a.den) (↑b.den)]
          _ = b.num * (↑a.den * ↑(pow2 d)) * (↑a.den * ↑b.den * ↑(pow2 d)) := by simp only [Int.mul_assoc]
      omega
    have h1 := (qDivPow2_le_iff d).2 (qLe_trans hsum_le (qLe_of_qEq hsum_add))
    exact qLe_trans h1 (qLe_of_qEq (hdiv_add _ _))
  have eF := coinAvgQ_eq_of_dep hF hFd
  have eG := coinAvgQ_eq_of_dep hG hGd
  have eC := qEq_trans (coinAvgQ_eq_of_dep hCd (dep_indQ (dep_coinCell m j))) (coinAvgQ_coinCell m j)
  constructor
  · exact qLe_trans (qLe_of_qEq eF)
      (qLe_trans (hbound F G hF01 hG01 hagree)
        (qLe_of_qEq (qAdd_congr (qEq_symm eG) eC)))
  · exact qLe_trans (qLe_of_qEq eG)
      (qLe_trans (hbound G F hG01 hF01 (fun ω h => (hagree ω h).symm))
        (qLe_of_qEq (qAdd_congr (qEq_symm eF) eC)))

/-! ### Sorted-List First-Order Stochastic Dominance (FSD) Lemma -/

def insertQ (x : Q) : List Q → List Q
  | [] => [x]
  | y :: ys => if qLe x y then x :: y :: ys else y :: insertQ x ys

def sortQ : List Q → List Q
  | [] => []
  | x :: xs => insertQ x (sortQ xs)

def IsSortedQ : List Q → Prop
  | [] => True
  | [_] => True
  | x :: y :: ys => qLe x y ∧ IsSortedQ (y :: ys)

theorem insertQ_len (x : Q) : ∀ l, (insertQ x l).length = l.length + 1
  | [] => rfl
  | y :: ys => by
    unfold insertQ; split
    · rfl
    · simp only [List.length_cons, insertQ_len x ys]

theorem sortQ_len : ∀ l, (sortQ l).length = l.length
  | [] => rfl
  | x :: xs => by unfold sortQ; rw [insertQ_len, sortQ_len xs]; rfl

theorem insertQ_sorted (x : Q) : ∀ l, IsSortedQ l → IsSortedQ (insertQ x l)
  | [], _ => trivial
  | [y], _ => by
    unfold insertQ; split
    · rename_i h; exact ⟨h, trivial⟩
    · rename_i h; exact ⟨qLe_of_qLt ((qLt_iff_not_qLe y x).2 h), trivial⟩
  | y :: z :: zs, ⟨hyz, hzs⟩ => by
    unfold insertQ; split
    · rename_i hxy; exact ⟨hxy, hyz, hzs⟩
    · rename_i hnxy
      have hyx : qLe y x := qLe_of_qLt ((qLt_iff_not_qLe y x).2 hnxy)
      have ih := insertQ_sorted x (z :: zs) hzs
      unfold insertQ at ih ⊢
      split at ih
      · rename_i hxz; rw [if_pos hxz]; exact ⟨hyx, ih⟩
      · rename_i hnxz; rw [if_neg hnxz]; exact ⟨hyz, ih⟩

theorem sortQ_sorted : ∀ l, IsSortedQ (sortQ l)
  | [] => trivial
  | x :: xs => insertQ_sorted x (sortQ xs) (sortQ_sorted xs)

theorem insertQ_sum_map (u : Q → Q) (x : Q) : ∀ l,
    qEq (listSumQ ((insertQ x l).map u)) (qAdd (u x) (listSumQ (l.map u)))
  | [] => qEq_refl _
  | y :: ys => by
    unfold insertQ; split
    · exact qEq_refl _
    · simp only [List.map_cons, listSumQ]
      have ih := insertQ_sum_map u x ys
      have s1 := qAdd_congr (qEq_refl (u y)) ih
      have s2 := qEq_symm (qAdd_assoc (u y) (u x) (listSumQ (ys.map u)))
      have s3 := qAdd_congr (qAdd_comm (u y) (u x)) (qEq_refl (listSumQ (ys.map u)))
      have s4 := qAdd_assoc (u x) (u y) (listSumQ (ys.map u))
      exact qEq_trans s1 (qEq_trans s2 (qEq_trans s3 s4))

theorem sortQ_sum_map (u : Q → Q) : ∀ l, qEq (listSumQ ((sortQ l).map u)) (listSumQ (l.map u))
  | [] => qEq_refl qZero
  | x :: xs => by
    unfold sortQ; simp only [List.map_cons, listSumQ]
    exact qEq_trans (insertQ_sum_map u x (sortQ xs))
      (qAdd_congr (qEq_refl (u x)) (sortQ_sum_map u xs))

def countGeQ (t : Q) : List Q → Nat
  | [] => 0
  | x :: xs => (if qLe t x then 1 else 0) + countGeQ t xs

theorem insertQ_countGeQ (t x : Q) : ∀ l,
    countGeQ t (insertQ x l) = (if qLe t x then 1 else 0) + countGeQ t l
  | [] => rfl
  | y :: ys => by
    unfold insertQ; split
    · rfl
    · unfold countGeQ; rw [insertQ_countGeQ t x ys]; omega

theorem sortQ_countGeQ (t : Q) : ∀ l, countGeQ t (sortQ l) = countGeQ t l
  | [] => rfl
  | x :: xs => by
    change countGeQ t (insertQ x (sortQ xs)) = (if qLe t x then 1 else 0) + countGeQ t xs
    rw [insertQ_countGeQ, sortQ_countGeQ t xs]

theorem sorted_get_le : ∀ (l : List Q), IsSortedQ l →
    ∀ (i j : Nat) (hi : i < l.length) (hj : j < l.length), i ≤ j →
    qLe (l.get ⟨i, hi⟩) (l.get ⟨j, hj⟩)
  | [], _, _, _, hi, _, _ => False.elim (Nat.not_lt_zero _ hi)
  | [_], _, i, j, hi, hj, _ => by
    simp at hi hj
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0; subst hj0; exact qLe_refl _
  | x :: y :: ys, ⟨hxy, hys⟩, i, j, hi, hj, hij => by
    cases i with
    | zero =>
      cases j with
      | zero => exact qLe_refl x
      | succ j' =>
        have h := sorted_get_le (y :: ys) hys 0 j' (Nat.zero_lt_succ _) (Nat.lt_of_succ_lt_succ hj) (Nat.zero_le _)
        exact qLe_trans hxy h
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        exact sorted_get_le (y :: ys) hys i' j' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) (by omega)

theorem countGeQ_ge_of_sorted : ∀ (l : List Q), IsSortedQ l →
    ∀ (i : Nat) (hi : i < l.length) (t : Q),
    qLe t (l.get ⟨i, hi⟩) → l.length - i ≤ countGeQ t l
  | [], _, _, hi, _, _ => False.elim (Nat.not_lt_zero _ hi)
  | x :: xs, hsort, 0, _, t, htx => by
    have hall : ∀ y ∈ x :: xs, qLe t y := by
      have hidx : ∀ (k : Nat) (hk : k < (x :: xs).length), qLe t ((x :: xs).get ⟨k, hk⟩) :=
        fun k hk => qLe_trans htx (sorted_get_le (x :: xs) hsort 0 k (Nat.zero_lt_succ _) hk (Nat.zero_le _))
      have haux : ∀ (ys : List Q), (∀ k (hk : k < ys.length), qLe t (ys.get ⟨k, hk⟩)) →
          ∀ y ∈ ys, qLe t y := by
        intro ys; induction ys with
        | nil => intro _ _ h; cases h
        | cons a tl ih =>
          intro h y hy; cases hy with
          | head => exact h 0 (Nat.zero_lt_succ _)
          | tail _ htl => exact ih (fun k hk => h (k + 1) (Nat.succ_lt_succ hk)) y htl
      exact haux (x :: xs) hidx
    have hcount_all : ∀ (ys : List Q), (∀ y ∈ ys, qLe t y) → countGeQ t ys = ys.length := by
      intro ys; induction ys with
      | nil => intro _; rfl
      | cons a tl ih =>
        intro h; unfold countGeQ
        rw [if_pos (h a (List.Mem.head _)), ih (fun y hy => h y (List.Mem.tail _ hy))]
        simp; omega
    rw [hcount_all (x :: xs) hall]; omega
  | x :: xs, hsort, i + 1, hi, t, hti => by
    have hxs_sort : IsSortedQ xs := by
      cases xs with
      | nil => trivial
      | cons y ys => exact hsort.2
    have ih := countGeQ_ge_of_sorted xs hxs_sort i (Nat.lt_of_succ_lt_succ hi) t hti
    unfold countGeQ; simp only [List.length_cons]
    split <;> omega

theorem countGeQ_lt_of_sorted : ∀ (l : List Q), IsSortedQ l →
    ∀ (i : Nat) (hi : i < l.length) (t : Q),
    qLt (l.get ⟨i, hi⟩) t → countGeQ t l < l.length - i
  | [], _, _, hi, _, _ => False.elim (Nat.not_lt_zero _ hi)
  | x :: xs, _, 0, _, t, hxt => by
    unfold countGeQ; rw [if_neg ((qLt_iff_not_qLe x t).1 hxt)]
    have hle : ∀ ys : List Q, countGeQ t ys ≤ ys.length := by
      intro ys; induction ys with
      | nil => exact Nat.le_refl 0
      | cons a tl ih => unfold countGeQ; simp only [List.length_cons]; split <;> omega
    have := hle xs; simp only [List.length_cons]; omega
  | x :: xs, hsort, i + 1, hi, t, hti => by
    have hxs_sort : IsSortedQ xs := by
      cases xs with
      | nil => trivial
      | cons y ys => exact hsort.2
    have hx_lt : qLt x t :=
      qLt_of_le_of_lt (sorted_get_le (x :: xs) hsort 0 (i + 1) (Nat.zero_lt_succ _) hi (Nat.zero_le _)) hti
    unfold countGeQ; rw [if_neg ((qLt_iff_not_qLe x t).1 hx_lt)]
    have ih := countGeQ_lt_of_sorted xs hxs_sort i (Nat.lt_of_succ_lt_succ hi) t hti
    simp only [List.length_cons]; omega

/--
**Master Sorted-Dominance Theorem**:
If `xs, ys : List Q` have equal length and `∀ t, countGeQ t xs ≥ countGeQ t ys`,
then after sorting, `(sortQ ys)[i] ≤ (sortQ xs)[i]` pointwise for every index `i`!
-/
theorem fsd_sorted_pointwise {xs ys : List Q} (hlen : xs.length = ys.length)
    (hdom : ∀ t : Q, countGeQ t ys ≤ countGeQ t xs) :
    ∀ (i : Nat) (hi : i < (sortQ ys).length),
    qLe ((sortQ ys).get ⟨i, hi⟩) ((sortQ xs).get ⟨i, by rw [sortQ_len, hlen, ← sortQ_len]; exact hi⟩) := by
  intro i hi
  have hix : i < (sortQ xs).length := by rw [sortQ_len, hlen, ← sortQ_len]; exact hi
  apply Classical.byContradiction; intro hnot
  have hlt : qLt ((sortQ xs).get ⟨i, hix⟩) ((sortQ ys).get ⟨i, hi⟩) := (qLt_iff_not_qLe _ _).2 hnot
  let t := (sortQ ys).get ⟨i, hi⟩
  have h1 : (sortQ ys).length - i ≤ countGeQ t (sortQ ys) :=
    countGeQ_ge_of_sorted (sortQ ys) (sortQ_sorted ys) i hi t (qLe_refl t)
  have h2 : countGeQ t (sortQ xs) < (sortQ xs).length - i :=
    countGeQ_lt_of_sorted (sortQ xs) (sortQ_sorted xs) i hix t hlt
  have h3 : countGeQ t (sortQ ys) ≤ countGeQ t (sortQ xs) := by
    rw [sortQ_countGeQ, sortQ_countGeQ]; exact hdom t
  have hlen' : (sortQ xs).length = (sortQ ys).length := by rw [sortQ_len, sortQ_len, hlen]
  omega

theorem list_fsd_sum_mono {xs ys : List Q} (hlen : xs.length = ys.length)
    (hdom : ∀ t : Q, countGeQ t ys ≤ countGeQ t xs)
    (u : Q → Q) (humono : ∀ a b, qLe a b → qLe (u a) (u b)) :
    qLe (listSumQ (ys.map u)) (listSumQ (xs.map u)) := by
  have hpt := fsd_sorted_pointwise hlen hdom
  have hle : qLe (listSumQ ((sortQ ys).map u)) (listSumQ ((sortQ xs).map u)) := by
    apply listSumQ_mono (by rw [List.length_map, List.length_map, sortQ_len, sortQ_len, hlen])
    intro i hi
    rw [List.length_map] at hi
    simp only [List.get_eq_getElem, List.getElem_map]
    exact humono _ _ (hpt i hi)
  exact qLe_trans (qLe_of_qEq (qEq_symm (sortQ_sum_map u ys)))
    (qLe_trans hle (qLe_of_qEq (sortQ_sum_map u xs)))

theorem list_fsd_sum_strict_or_eq {xs ys : List Q} (hlen : xs.length = ys.length)
    (hdom : ∀ t : Q, countGeQ t ys ≤ countGeQ t xs)
    (u₁ u₂ : Q → Q)
    (hu1 : ∀ a b, qLe a b → qLe (u₁ a) (u₁ b)) (hu1s : ∀ a b, qLt a b → qLt (u₁ a) (u₁ b))
    (hu2 : ∀ a b, qLe a b → qLe (u₂ a) (u₂ b)) (hu2s : ∀ a b, qLt a b → qLt (u₂ a) (u₂ b)) :
    (qEq (listSumQ (ys.map u₁)) (listSumQ (xs.map u₁)) ∧
     qEq (listSumQ (ys.map u₂)) (listSumQ (xs.map u₂))) ∨
    (qLt (listSumQ (ys.map u₁)) (listSumQ (xs.map u₁)) ∧
     qLt (listSumQ (ys.map u₂)) (listSumQ (xs.map u₂))) := by
  have hpt := fsd_sorted_pointwise hlen hdom
  have hlenS : (sortQ ys).length = (sortQ xs).length := by rw [sortQ_len, sortQ_len, hlen]
  by_cases hstrict : ∃ i, ∃ hi : i < (sortQ ys).length,
      qLt ((sortQ ys).get ⟨i, hi⟩) ((sortQ xs).get ⟨i, hlenS ▸ hi⟩)
  · right
    let ⟨i0, hi0, hlt0⟩ := hstrict
    have h1 : qLt (listSumQ ((sortQ ys).map u₁)) (listSumQ ((sortQ xs).map u₁)) := by
      apply listSumQ_strict (by rw [List.length_map, List.length_map, hlenS])
      · intro i hi; rw [List.length_map] at hi; simp only [List.get_eq_getElem, List.getElem_map]; exact hu1 _ _ (hpt i hi)
      · exact ⟨i0, by rw [List.length_map]; exact hi0, by simp only [List.get_eq_getElem, List.getElem_map]; exact hu1s _ _ hlt0⟩
    have h2 : qLt (listSumQ ((sortQ ys).map u₂)) (listSumQ ((sortQ xs).map u₂)) := by
      apply listSumQ_strict (by rw [List.length_map, List.length_map, hlenS])
      · intro i hi; rw [List.length_map] at hi; simp only [List.get_eq_getElem, List.getElem_map]; exact hu2 _ _ (hpt i hi)
      · exact ⟨i0, by rw [List.length_map]; exact hi0, by simp only [List.get_eq_getElem, List.getElem_map]; exact hu2s _ _ hlt0⟩
    exact ⟨qLt_of_le_of_lt (qLe_of_qEq (qEq_symm (sortQ_sum_map u₁ ys)))
             (qLt_of_lt_of_le h1 (qLe_of_qEq (sortQ_sum_map u₁ xs))),
           qLt_of_le_of_lt (qLe_of_qEq (qEq_symm (sortQ_sum_map u₂ ys)))
             (qLt_of_lt_of_le h2 (qLe_of_qEq (sortQ_sum_map u₂ xs)))⟩
  · left
    have hrev : ∀ i (hi : i < (sortQ xs).length),
        qLe ((sortQ xs).get ⟨i, hi⟩) ((sortQ ys).get ⟨i, by omega⟩) := by
      intro i hi; apply Classical.byContradiction; intro hnot
      exact hstrict ⟨i, by omega, (qLt_iff_not_qLe _ _).2 hnot⟩
    have h1a := list_fsd_sum_mono hlen hdom u₁ hu1
    have h1b : qLe (listSumQ (xs.map u₁)) (listSumQ (ys.map u₁)) := by
      have hle : qLe (listSumQ ((sortQ xs).map u₁)) (listSumQ ((sortQ ys).map u₁)) := by
        apply listSumQ_mono (by rw [List.length_map, List.length_map, hlenS])
        intro i hi; rw [List.length_map] at hi; simp only [List.get_eq_getElem, List.getElem_map]; exact hu1 _ _ (hrev i hi)
      exact qLe_trans (qLe_of_qEq (qEq_symm (sortQ_sum_map u₁ xs)))
        (qLe_trans hle (qLe_of_qEq (sortQ_sum_map u₁ ys)))
    have h2a := list_fsd_sum_mono hlen hdom u₂ hu2
    have h2b : qLe (listSumQ (xs.map u₂)) (listSumQ (ys.map u₂)) := by
      have hle : qLe (listSumQ ((sortQ xs).map u₂)) (listSumQ ((sortQ ys).map u₂)) := by
        apply listSumQ_mono (by rw [List.length_map, List.length_map, hlenS])
        intro i hi; rw [List.length_map] at hi; simp only [List.get_eq_getElem, List.getElem_map]; exact hu2 _ _ (hrev i hi)
      exact qLe_trans (qLe_of_qEq (qEq_symm (sortQ_sum_map u₂ xs)))
        (qLe_trans hle (qLe_of_qEq (sortQ_sum_map u₂ ys)))
    unfold qLe at h1a h1b h2a h2b; unfold qEq
    exact ⟨by omega, by omega⟩

/-! ### Shared Helpers for Countermodels (`QUnit`, `QOpen`, Min/Max Attainment, Indicator Counts) -/

abbrev QUnit := { q : Q // qLe qZero q ∧ qLe q qOne }
abbrev QOpen := { q : Q // qLe qZero q ∧ qLt q qOne }

def quZero : QUnit := ⟨qZero, by decide, by decide⟩
def quHalf : QUnit := ⟨qHalf, by decide, by decide⟩
def quQuarter : QUnit := ⟨⟨1, 4, by omega⟩, by decide, by decide⟩
def quThreeQuarters : QUnit := ⟨⟨3, 4, by omega⟩, by decide, by decide⟩
def quTwoFifths : QUnit := ⟨⟨2, 5, by omega⟩, by decide, by decide⟩
def quOne : QUnit := ⟨qOne, by decide, by decide⟩

def qoZero : QOpen := ⟨qZero, by decide, by decide⟩
def qoQuarter : QOpen := ⟨⟨1, 4, by omega⟩, by decide, by decide⟩
def qoHalf : QOpen := ⟨qHalf, by decide, by decide⟩

theorem list_attains_min_max {α : Type} (F : α → Q) : ∀ (l : List α), l ≠ [] →
    ∃ xmin ∈ l, ∃ xmax ∈ l, ∀ x ∈ l, qLe (F xmin) (F x) ∧ qLe (F x) (F xmax)
  | [], h => False.elim (h rfl)
  | [a], _ => ⟨a, List.Mem.head _, a, List.Mem.head _, fun x hx => by
      cases hx with
      | head => exact ⟨qLe_refl _, qLe_refl _⟩
      | tail _ h => cases h⟩
  | a :: b :: bs, _ => by
    let ⟨mn, hmn, mx, hmx, hall⟩ := list_attains_min_max F (b :: bs) (List.cons_ne_nil _ _)
    let mn' := if qLe (F a) (F mn) then a else mn
    let mx' := if qLe (F mx) (F a) then a else mx
    have hmn' : mn' ∈ a :: b :: bs := by
      dsimp only [mn']; split
      · exact List.Mem.head _
      · exact List.Mem.tail _ hmn
    have hmx' : mx' ∈ a :: b :: bs := by
      dsimp only [mx']; split
      · exact List.Mem.head _
      · exact List.Mem.tail _ hmx
    refine ⟨mn', hmn', mx', hmx', fun x hx => ?_⟩
    cases hx with
    | head =>
      constructor
      · dsimp only [mn']; split
        · exact qLe_refl _
        · rename_i h; exact qLe_of_qLt ((qLt_iff_not_qLe _ _).2 h)
      · dsimp only [mx']; split
        · exact qLe_refl _
        · rename_i h; exact qLe_of_qLt ((qLt_iff_not_qLe _ _).2 h)
    | tail _ htl =>
      have hxb := hall x htl
      constructor
      · dsimp only [mn']; split
        · rename_i h; exact qLe_trans h hxb.1
        · exact hxb.1
      · dsimp only [mx']; split
        · rename_i h; exact qLe_trans hxb.2 h
        · exact hxb.2

theorem dep_attains_min_max {k : Nat} {F : CoinSpace → Q} {A : CoinSpace → Prop}
    (hF : DependsOn k F) (hA : DependsOn k A) (hne : ∃ ω, A ω) :
    ∃ ωmin ωmax : CoinSpace, A ωmin ∧ A ωmax ∧
      ∀ ω, A ω → qLe (F ωmin) (F ω) ∧ qLe (F ω) (F ωmax) := by
  let decA : CoinSpace → Bool := fun ω => @decide (A ω) (Classical.propDecidable (A ω))
  let active := (allPrefixes k).filter decA
  have hact_ne : active ≠ [] := by
    let ⟨ω0, hω0⟩ := hne
    let ⟨ω', hmem, hmatch⟩ := mem_allPrefixes_match k ω0
    have hA' : A ω' := by rw [hA ω' ω0 hmatch]; exact hω0
    have hdec : decA ω' = true := @decide_eq_true (A ω') (Classical.propDecidable _) hA'
    have hmem_act : ω' ∈ active := List.mem_filter.2 ⟨hmem, hdec⟩
    intro hemp; rw [hemp] at hmem_act; cases hmem_act
  let ⟨mn, hmn, mx, hmx, hall⟩ := list_attains_min_max F active hact_ne
  have hAmn : A mn := @of_decide_eq_true (A mn) (Classical.propDecidable _) (List.mem_filter.1 hmn).2
  have hAmx : A mx := @of_decide_eq_true (A mx) (Classical.propDecidable _) (List.mem_filter.1 hmx).2
  refine ⟨mn, mx, hAmn, hAmx, fun ω hAω => ?_⟩
  let ⟨ω', hmem, hmatch⟩ := mem_allPrefixes_match k ω
  have hA' : A ω' := by rw [hA ω' ω hmatch]; exact hAω
  have hF' : F ω' = F ω := hF ω' ω hmatch
  have hmem_act : ω' ∈ active := List.mem_filter.2 ⟨hmem, @decide_eq_true (A ω') (Classical.propDecidable _) hA'⟩
  have hres := hall ω' hmem_act
  rw [hF'] at hres; exact hres

theorem listSumQ_ind_ge_eq_count (t : Q) : ∀ (l : List CoinSpace) (F : CoinSpace → Q),
    qEq (listSumQ (l.map (indQ (fun ω => qLe t (F ω))))) (qOfInt (countGeQ t (l.map F)))
  | [], _ => qEq_refl qZero
  | x :: xs, F => by
    simp only [List.map_cons, listSumQ, countGeQ]
    have ih := listSumQ_ind_ge_eq_count t xs F
    by_cases h : qLe t (F x)
    · have hind : indQ (fun ω => qLe t (F ω)) x = qOne := by unfold indQ; exact if_pos h
      rw [hind, if_pos h]
      have hadd : qEq (qAdd qOne (qOfInt (countGeQ t (xs.map F)))) (qOfInt ((1 + countGeQ t (xs.map F) : Nat) : Int)) := by
        unfold qEq qAdd qOne qOfInt; simp only [Int.ofNat_add, Int.ofNat_one, Int.mul_one, Int.one_mul]; omega
      exact qEq_trans (qAdd_congr (qEq_refl qOne) ih) hadd
    · have hind : indQ (fun ω => qLe t (F ω)) x = qZero := by unfold indQ; exact if_neg h
      rw [hind, if_neg h]
      have hadd : qEq (qAdd qZero (qOfInt (countGeQ t (xs.map F)))) (qOfInt ((0 + countGeQ t (xs.map F) : Nat) : Int)) := by
        unfold qEq qAdd qZero qOfInt; simp only [Nat.zero_add, Int.mul_one, Int.zero_mul, Int.zero_add]; omega
      exact qEq_trans (qAdd_congr (qEq_refl qZero) ih) hadd

theorem coinAvgQ_ge_iff_count {k : Nat} {F G : CoinSpace → Q} (t : Q) :
    qLe (coinAvgQ k (indQ (fun ω => qLe t (G ω)))) (coinAvgQ k (indQ (fun ω => qLe t (F ω)))) ↔
    countGeQ t ((allPrefixes k).map G) ≤ countGeQ t ((allPrefixes k).map F) := by
  unfold coinAvgQ coinSumQ
  rw [qDivPow2_le_iff]
  have eG := listSumQ_ind_ge_eq_count t (allPrefixes k) G
  have eF := listSumQ_ind_ge_eq_count t (allPrefixes k) F
  rw [qLe_congr eG eF]
  unfold qLe qOfInt; simp only [Int.ofNat_one, Int.mul_one]; omega

theorem coinAvgQ_const (k : Nat) (c : Q) : qEq (coinAvgQ k (fun _ => c)) c := by
  have h0 : qEq (coinAvgQ 0 (fun _ => c)) c := by
    unfold coinAvgQ coinSumQ allPrefixes listSumQ qDivPow2 pow2 qAdd qZero qOfInt qEq
    simp only [List.map, listSumQ, qZero, qOfInt, Int.ofNat_mul, Int.ofNat_one, Int.mul_one, Int.zero_mul, Int.add_zero]
  exact qEq_trans (coinAvgQ_eq_of_dep (dep_mono (dep_const c) (Nat.zero_le k)) (dep_const c)) h0

theorem coinAvgQ_01 {k : Nat} {F : CoinSpace → Q}
    (h01 : ∀ ω, qLe qZero (F ω) ∧ qLe (F ω) qOne) :
    qLe qZero (coinAvgQ k F) ∧ qLe (coinAvgQ k F) qOne := by
  have hlo : qLe (coinAvgQ k (fun _ => qZero)) (coinAvgQ k F) := by
    unfold coinAvgQ coinSumQ; rw [qDivPow2_le_iff]
    apply listSumQ_mono (by rw [List.length_map, List.length_map])
    intro i hi; simp only [List.get_eq_getElem, List.getElem_map]; exact (h01 _).1
  have hhi : qLe (coinAvgQ k F) (coinAvgQ k (fun _ => qOne)) := by
    unfold coinAvgQ coinSumQ; rw [qDivPow2_le_iff]
    apply listSumQ_mono (by rw [List.length_map, List.length_map])
    intro i hi; simp only [List.get_eq_getElem, List.getElem_map]; exact (h01 _).2
  exact ⟨qLe_trans (qLe_of_qEq (qEq_symm (coinAvgQ_const k qZero))) hlo,
         qLe_trans hhi (qLe_of_qEq (coinAvgQ_const k qOne))⟩

theorem coinAvgQ_mono {k : Nat} {F G : CoinSpace → Q} (h : ∀ ω, qLe (F ω) (G ω)) :
    qLe (coinAvgQ k F) (coinAvgQ k G) := by
  unfold coinAvgQ coinSumQ; rw [qDivPow2_le_iff]
  apply listSumQ_mono (by rw [List.length_map, List.length_map])
  intro i hi; simp only [List.get_eq_getElem, List.getElem_map]; exact h _

theorem coinAvgQ_strict_mono {k : Nat} {F G : CoinSpace → Q}
    (hF : DependsOn k F) (hG : DependsOn k G)
    (hle : ∀ ω, qLe (F ω) (G ω)) (hlt : ∃ ω, qLt (F ω) (G ω)) :
    qLt (coinAvgQ k F) (coinAvgQ k G) := by
  let ⟨ω0, hω0⟩ := hlt
  let ⟨ω', hmem, hmatch⟩ := mem_allPrefixes_match k ω0
  have hF' : F ω' = F ω0 := hF ω' ω0 hmatch
  have hG' : G ω' = G ω0 := hG ω' ω0 hmatch
  have hmem_idx : ∀ (l : List CoinSpace) (x : CoinSpace), x ∈ l → ∃ i, ∃ hi : i < l.length, l.get ⟨i, hi⟩ = x := by
    intro l; induction l with
    | nil => intro _ hm; cases hm
    | cons a tl ih =>
      intro x hm; cases hm with
      | head => exact ⟨0, Nat.zero_lt_succ _, rfl⟩
      | tail _ htl =>
        let ⟨i, hi, hget⟩ := ih x htl
        exact ⟨i + 1, Nat.succ_lt_succ hi, hget⟩
  let ⟨i0, hi0, hget0⟩ := hmem_idx (allPrefixes k) ω' hmem
  unfold coinAvgQ coinSumQ; rw [qDivPow2_lt_iff]
  apply listSumQ_strict (by rw [List.length_map, List.length_map])
  · intro i hi; simp only [List.get_eq_getElem, List.getElem_map]; exact hle _
  · refine ⟨i0, by rw [List.length_map]; exact hi0, ?_⟩
    simp only [List.get_eq_getElem, List.getElem_map]
    have heq : (allPrefixes k)[i0] = ω' := hget0
    rw [heq, hF', hG']; exact hω0

theorem coinAvgQ_add {k : Nat} (F G : CoinSpace → Q) :
    qEq (coinAvgQ k (fun ω => qAdd (F ω) (G ω))) (qAdd (coinAvgQ k F) (coinAvgQ k G)) := by
  unfold coinAvgQ coinSumQ
  have h1 := (qDivPow2_eq_iff k).2 (listSumQ_map_add (allPrefixes k) F G)
  have hdiv_add : ∀ a b : Q, qEq (qDivPow2 (qAdd a b) k) (qAdd (qDivPow2 a k) (qDivPow2 b k)) := by
    intro a b; unfold qEq qDivPow2 qAdd; simp only [Int.ofNat_mul, Int.add_mul]
    have e1 : a.num * ↑b.den * (↑a.den * ↑(pow2 k) * (↑b.den * ↑(pow2 k))) =
              a.num * (↑b.den * ↑(pow2 k)) * (↑a.den * ↑b.den * ↑(pow2 k)) := by
      calc a.num * ↑b.den * (↑a.den * ↑(pow2 k) * (↑b.den * ↑(pow2 k)))
          = a.num * (↑b.den * (↑a.den * ↑(pow2 k) * ↑b.den)) * ↑(pow2 k) := by simp only [Int.mul_assoc]
        _ = a.num * (↑b.den * (↑(pow2 k) * (↑a.den * ↑b.den))) * ↑(pow2 k) := by
            rw [Int.mul_comm (↑a.den) (↑(pow2 k)), Int.mul_assoc (↑(pow2 k)) (↑a.den) (↑b.den)]
        _ = a.num * (↑b.den * ↑(pow2 k)) * (↑a.den * ↑b.den * ↑(pow2 k)) := by simp only [Int.mul_assoc]
    have e2 : b.num * ↑a.den * (↑a.den * ↑(pow2 k) * (↑b.den * ↑(pow2 k))) =
              b.num * (↑a.den * ↑(pow2 k)) * (↑a.den * ↑b.den * ↑(pow2 k)) := by
      calc b.num * ↑a.den * (↑a.den * ↑(pow2 k) * (↑b.den * ↑(pow2 k)))
          = b.num * (↑a.den * (↑a.den * ↑(pow2 k) * ↑b.den)) * ↑(pow2 k) := by simp only [Int.mul_assoc]
        _ = b.num * (↑a.den * (↑(pow2 k) * (↑a.den * ↑b.den))) * ↑(pow2 k) := by
            rw [Int.mul_comm (↑a.den) (↑(pow2 k)), Int.mul_assoc (↑(pow2 k)) (↑a.den) (↑b.den)]
        _ = b.num * (↑a.den * ↑(pow2 k)) * (↑a.den * ↑b.den * ↑(pow2 k)) := by simp only [Int.mul_assoc]
    omega
  exact qEq_trans h1 (hdiv_add _ _)

/-! ## Part V: Stage 1B — Non-Redundancy of P3 When `|C/~| = 2` -/

/-- Two-slice coin-flip Sarin–Wakker space `(Bool × CoinSpace, C)` with unambiguous events independent of `Bool`. -/
def SW_TwoSlice (C : Type) : SWSpace where
  S := Bool × CoinSpace
  s0 := (false, fun _ => false)
  C := C
  isEvent A := IsCylEvent (fun ω => A (false, ω)) ∧ IsCylEvent (fun ω => A (true, ω))
  isUAEvent A := ∃ A₀ : CoinSpace → Prop, IsCylEvent A₀ ∧ ∀ b ω, A (b, ω) ↔ A₀ ω
  ua_sub A h := let ⟨A₀, ⟨k, hk⟩, hiff⟩ := h
    ⟨⟨k, fun ω₁ ω₂ heq => by dsimp only []; rw [propext (hiff false ω₁), propext (hiff false ω₂)]; exact hk ω₁ ω₂ heq⟩,
     ⟨k, fun ω₁ ω₂ heq => by dsimp only []; rw [propext (hiff true ω₁), propext (hiff true ω₂)]; exact hk ω₁ ω₂ heq⟩⟩
  ua_empty := ⟨fun _ => False, ⟨0, dep_const False⟩, fun _ _ => Iff.rfl⟩
  ua_univ := ⟨fun _ => True, ⟨0, dep_const True⟩, fun _ _ => Iff.rfl⟩
  ua_compl A h := let ⟨A₀, ⟨k, hk⟩, hiff⟩ := h
    ⟨fun ω => ¬ A₀ ω, ⟨k, fun ω₁ ω₂ heq => congrArg Not (hk ω₁ ω₂ heq)⟩,
     fun b ω => not_congr (hiff b ω)⟩
  ua_inter A B hA hB :=
    let ⟨A₀, ⟨kA, hkA⟩, hiffA⟩ := hA
    let ⟨B₀, ⟨kB, hkB⟩, hiffB⟩ := hB
    ⟨fun ω => A₀ ω ∧ B₀ ω,
     ⟨Nat.max kA kB, fun ω₁ ω₂ heq => by
       dsimp only []
       have eA := dep_mono hkA (Nat.le_max_left kA kB) ω₁ ω₂ heq
       have eB := dep_mono hkB (Nat.le_max_right kA kB) ω₁ ω₂ heq
       rw [eA, eB]⟩,
     fun b ω => and_congr (hiffA b ω) (hiffB b ω)⟩
  ua_union A B hA hB :=
    let ⟨A₀, ⟨kA, hkA⟩, hiffA⟩ := hA
    let ⟨B₀, ⟨kB, hkB⟩, hiffB⟩ := hB
    ⟨fun ω => A₀ ω ∨ B₀ ω,
     ⟨Nat.max kA kB, fun ω₁ ω₂ heq => by
       dsimp only []
       have eA := dep_mono hkA (Nat.le_max_left kA kB) ω₁ ω₂ heq
       have eB := dep_mono hkB (Nat.le_max_right kA kB) ω₁ ω₂ heq
       rw [eA, eB]⟩,
     fun b ω => or_congr (hiffA b ω) (hiffB b ω)⟩
  ev_compl A h :=
    let ⟨⟨k0, hk0⟩, ⟨k1, hk1⟩⟩ := h
    ⟨⟨k0, fun ω₁ ω₂ heq => congrArg Not (hk0 ω₁ ω₂ heq)⟩,
     ⟨k1, fun ω₁ ω₂ heq => congrArg Not (hk1 ω₁ ω₂ heq)⟩⟩
  ev_inter A B hA hB :=
    let ⟨⟨kA0, hkA0⟩, ⟨kA1, hkA1⟩⟩ := hA
    let ⟨⟨kB0, hkB0⟩, ⟨kB1, hkB1⟩⟩ := hB
    ⟨⟨Nat.max kA0 kB0, fun ω₁ ω₂ heq => by
        have e1 : A (false, ω₁) = A (false, ω₂) := dep_mono hkA0 (Nat.le_max_left kA0 kB0) ω₁ ω₂ heq
        have e2 : B (false, ω₁) = B (false, ω₂) := dep_mono hkB0 (Nat.le_max_right kA0 kB0) ω₁ ω₂ heq
        change (A (false, ω₁) ∧ B (false, ω₁)) = (A (false, ω₂) ∧ B (false, ω₂)); rw [e1, e2]⟩,
     ⟨Nat.max kA1 kB1, fun ω₁ ω₂ heq => by
        have e1 : A (true, ω₁) = A (true, ω₂) := dep_mono hkA1 (Nat.le_max_left kA1 kB1) ω₁ ω₂ heq
        have e2 : B (true, ω₁) = B (true, ω₂) := dep_mono hkB1 (Nat.le_max_right kA1 kB1) ω₁ ω₂ heq
        change (A (true, ω₁) ∧ B (true, ω₁)) = (A (true, ω₂) ∧ B (true, ω₂)); rw [e1, e2]⟩⟩
  ev_union A B hA hB :=
    let ⟨⟨kA0, hkA0⟩, ⟨kA1, hkA1⟩⟩ := hA
    let ⟨⟨kB0, hkB0⟩, ⟨kB1, hkB1⟩⟩ := hB
    ⟨⟨Nat.max kA0 kB0, fun ω₁ ω₂ heq => by
        have e1 : A (false, ω₁) = A (false, ω₂) := dep_mono hkA0 (Nat.le_max_left kA0 kB0) ω₁ ω₂ heq
        have e2 : B (false, ω₁) = B (false, ω₂) := dep_mono hkB0 (Nat.le_max_right kA0 kB0) ω₁ ω₂ heq
        change (A (false, ω₁) ∨ B (false, ω₁)) = (A (false, ω₂) ∨ B (false, ω₂)); rw [e1, e2]⟩,
     ⟨Nat.max kA1 kB1, fun ω₁ ω₂ heq => by
        have e1 : A (true, ω₁) = A (true, ω₂) := dep_mono hkA1 (Nat.le_max_left kA1 kB1) ω₁ ω₂ heq
        have e2 : B (true, ω₁) = B (true, ω₂) := dep_mono hkB1 (Nat.le_max_right kA1 kB1) ω₁ ω₂ heq
        change (A (true, ω₁) ∨ B (true, ω₁)) = (A (true, ω₂) ∨ B (true, ω₂)); rw [e1, e2]⟩⟩
  isAct f := IsCylAct (fun ω => f (false, ω)) ∧ IsCylAct (fun ω => f (true, ω))
  isUAAct f := ∃ f₀ : CoinSpace → C, IsCylAct f₀ ∧ ∀ b ω, f (b, ω) = f₀ ω
  uaAct_sub f h := let ⟨f₀, ⟨k, hk⟩, heq⟩ := h
    ⟨⟨k, fun ω₁ ω₂ h' => by dsimp only []; rw [heq false ω₁, heq false ω₂]; exact hk ω₁ ω₂ h'⟩,
     ⟨k, fun ω₁ ω₂ h' => by dsimp only []; rw [heq true ω₁, heq true ω₂]; exact hk ω₁ ω₂ h'⟩⟩
  const_uaAct α := ⟨fun _ => α, ⟨0, dep_const α⟩, fun _ _ => rfl⟩
  splice_act f g A hf hg hA :=
    let ⟨⟨kf0, hkf0⟩, ⟨kf1, hkf1⟩⟩ := hf
    let ⟨⟨kg0, hkg0⟩, ⟨kg1, hkg1⟩⟩ := hg
    let ⟨⟨kA0, hkA0⟩, ⟨kA1, hkA1⟩⟩ := hA
    ⟨⟨Nat.max kf0 (Nat.max kg0 kA0), dep_splice hkf0 hkg0 hkA0⟩,
     ⟨Nat.max kf1 (Nat.max kg1 kA1), dep_splice hkf1 hkg1 hkA1⟩⟩
  splice_uaAct f g A hf hg hA :=
    let ⟨f₀, ⟨kf, hkf⟩, heqf⟩ := hf
    let ⟨g₀, ⟨kg, hkg⟩, heqg⟩ := hg
    let ⟨A₀, ⟨kA, hkA⟩, hiffA⟩ := hA
    ⟨spliceFn f₀ A₀ g₀,
     ⟨Nat.max kf (Nat.max kg kA), dep_splice hkf hkg hkA⟩,
     fun b ω => by
       unfold spliceFn
       rw [heqf b ω, heqg b ω, propext (hiffA b ω)]⟩

theorem SW_TwoSlice_cumMeas (C : Type) (R : (SW_TwoSlice C).Pref) : (SW_TwoSlice C).CumMeasurable R := by
  constructor
  · intro f E ⟨⟨k0, hk0⟩, ⟨k1, hk1⟩⟩ _
    exact ⟨⟨k0, dep_comp E hk0⟩, ⟨k1, dep_comp E hk1⟩⟩
  · intro f E ⟨f₀, ⟨k, hk⟩, heq⟩ _
    exact ⟨fun ω => E (f₀ ω), ⟨k, dep_comp E hk⟩, fun b ω => by dsimp only []; rw [heq b ω]⟩

/-- Polynomial non-monotonic capacity `2 ψ(x, y) = x(2 - y) + y²`. -/
def psi2Q (x y : Q) : Q := qAdd (qMul x (qSub (qOfInt 2) y)) (qMul y y)

theorem psi2Q_diag (x : Q) : qEq (psi2Q x x) (qAdd x x) := by
  unfold psi2Q qEq qAdd qSub qMul qOfInt
  simp only [Int.ofNat_mul, Int.ofNat_one, Int.mul_one, Int.one_mul, Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add]
  have e1 : x.num * (2 * ↑x.den) * (↑x.den * ↑x.den) * (↑x.den * ↑x.den) =
            2 * (x.num * ↑x.den * (↑x.den * ↑x.den * (↑x.den * ↑x.den))) := by
    calc x.num * (2 * ↑x.den) * (↑x.den * ↑x.den) * (↑x.den * ↑x.den)
        = (x.num * 2) * ↑x.den * (↑x.den * ↑x.den) * (↑x.den * ↑x.den) := by rw [← Int.mul_assoc x.num 2 ↑x.den]
      _ = (2 * x.num) * ↑x.den * (↑x.den * ↑x.den) * (↑x.den * ↑x.den) := by rw [Int.mul_comm x.num 2]
      _ = 2 * (x.num * ↑x.den * (↑x.den * ↑x.den * (↑x.den * ↑x.den))) := by simp only [Int.mul_assoc]
  omega

theorem psi2Q_bounds {x y : Q} (hx0 : qLe qZero x) (hx1 : qLe x qOne)
    (hy0 : qLe qZero y) (hy1 : qLe y qOne) :
    qLe qZero (psi2Q x y) ∧ qLe (psi2Q x y) (qOfInt 2) := by
  have h2y_ge0 : qLe qZero (qSub (qOfInt 2) y) := by
    unfold qLe at hy1 ⊢; unfold qOne qOfInt at hy1; unfold qZero qSub qOfInt
    simp only [Int.ofNat_mul, Int.ofNat_one, Int.mul_one, Int.one_mul, Int.zero_mul] at hy1 ⊢; omega
  have hterm1 : qLe qZero (qMul x (qSub (qOfInt 2) y)) := by
    have := qMul_nonneg_mono (qLe_refl qZero) (qLe_refl qZero) hx0 h2y_ge0
    have hz : qEq (qMul qZero qZero) qZero := by decide
    exact qLe_trans (qLe_of_qEq (qEq_symm hz)) this
  have hterm2 : qLe qZero (qMul y y) := by
    have := qMul_nonneg_mono (qLe_refl qZero) (qLe_refl qZero) hy0 hy0
    have hz : qEq (qMul qZero qZero) qZero := by decide
    exact qLe_trans (qLe_of_qEq (qEq_symm hz)) this
  have hlo : qLe qZero (psi2Q x y) := by
    have := qAdd_mono hterm1 hterm2
    have hz : qEq (qAdd qZero qZero) qZero := qAdd_zero_right qZero
    exact qLe_trans (qLe_of_qEq (qEq_symm hz)) this
  have h1 : qLe (qMul x (qSub (qOfInt 2) y)) (qMul qOne (qSub (qOfInt 2) y)) :=
    qMul_nonneg_mono hx0 h2y_ge0 hx1 (qLe_refl _)
  have h2 : qLe (psi2Q x y) (qAdd (qMul qOne (qSub (qOfInt 2) y)) (qMul y y)) :=
    qAdd_mono h1 (qLe_refl _)
  have h3 : qLe (qAdd (qMul qOne (qSub (qOfInt 2) y)) (qMul y y)) (qOfInt 2) := by
    unfold qLe at hy0 hy1 ⊢; unfold qZero qOfInt at hy0; unfold qOne qOfInt at hy1
    unfold qOne qAdd qSub qMul qOfInt
    simp only [Int.ofNat_mul, Int.ofNat_one, Int.mul_one, Int.one_mul, Int.zero_mul] at hy0 hy1 ⊢
    have hprod : 0 ≤ y.num * (↑y.den - y.num) := Int.mul_nonneg hy0 (by omega)
    rw [Int.mul_sub] at hprod
    have hdy := qDen_pos_int y
    have hprod3 : 0 ≤ (y.num * ↑y.den - y.num * y.num) * ↑y.den := Int.mul_nonneg (by omega) (by omega)
    have hexp : (2 * ↑y.den - y.num) * (↑y.den * ↑y.den) + y.num * y.num * ↑y.den =
        2 * (↑y.den * (↑y.den * ↑y.den)) - (y.num * ↑y.den - y.num * y.num) * ↑y.den := by
      rw [Int.sub_mul, Int.sub_mul]; simp only [Int.mul_assoc]
      omega
    omega
  exact ⟨hlo, qLe_trans h2 h3⟩

theorem psi2Q_congr {x x' y y' : Q} (hx : qEq x x') (hy : qEq y y') :
    qEq (psi2Q x y) (psi2Q x' y') := by
  have qSub_congr : qEq (qSub (qOfInt 2) y) (qSub (qOfInt 2) y') := by
    unfold qEq at hy ⊢; unfold qSub qOfInt; simp only [Int.ofNat_mul, Int.ofNat_one, Int.mul_one, Int.one_mul]
    rw [Int.sub_mul, Int.sub_mul]
    have e1 : (2 : Int) * ↑y.den * ↑y'.den = 2 * ↑y'.den * ↑y.den := by
      calc (2 : Int) * ↑y.den * ↑y'.den
          = 2 * (↑y.den * ↑y'.den) := Int.mul_assoc _ _ _
        _ = 2 * (↑y'.den * ↑y.den) := by rw [Int.mul_comm (↑y.den : Int) (↑y'.den : Int)]
        _ = 2 * ↑y'.den * ↑y.den := (Int.mul_assoc _ _ _).symm
    omega
  have qMul_congr : ∀ {a a' b b' : Q}, qEq a a' → qEq b b' → qEq (qMul a b) (qMul a' b') := by
    intro a a' b b' ha hb
    unfold qEq at ha hb ⊢; unfold qMul; simp only [Int.ofNat_mul]
    calc a.num * b.num * (↑a'.den * ↑b'.den)
        = (a.num * ↑a'.den) * (b.num * ↑b'.den) := by
          calc a.num * b.num * (↑a'.den * ↑b'.den)
              = a.num * (b.num * ↑a'.den) * ↑b'.den := by simp only [Int.mul_assoc]
            _ = a.num * (↑a'.den * b.num) * ↑b'.den := by rw [Int.mul_comm b.num ↑a'.den]
            _ = (a.num * ↑a'.den) * (b.num * ↑b'.den) := by simp only [Int.mul_assoc]
      _ = (a'.num * ↑a.den) * (b'.num * ↑b.den) := by rw [ha, hb]
      _ = a'.num * b'.num * (↑a.den * ↑b.den) := by
          calc (a'.num * ↑a.den) * (b'.num * ↑b.den)
              = a'.num * (↑a.den * b'.num) * ↑b.den := by simp only [Int.mul_assoc]
            _ = a'.num * (b'.num * ↑a.den) * ↑b.den := by rw [Int.mul_comm ↑a.den b'.num]
            _ = a'.num * b'.num * (↑a.den * ↑b.den) := by simp only [Int.mul_assoc]
  exact qAdd_congr (qMul_congr hx qSub_congr) (qMul_congr hy hy)

def boolToQ (b : Bool) : Q := if b then qOne else qZero

/-- Valuation of an act `f : Bool × CoinSpace → Bool` via `2 ψ(x, y)`. -/
noncomputable def valTwoConseq (f : Bool × CoinSpace → Bool) : Q :=
  @dite Q ((SW_TwoSlice Bool).isAct f) (Classical.propDecidable _)
    (fun h =>
      let x := cylAvg (fun ω => boolToQ (f (false, ω)))
        (let ⟨k, hk⟩ := h.1; ⟨k, dep_comp boolToQ hk⟩)
      let y := cylAvg (fun ω => boolToQ (f (true, ω)))
        (let ⟨k, hk⟩ := h.2; ⟨k, dep_comp boolToQ hk⟩)
      psi2Q x y)
    (fun _ => qZero)

theorem valTwoConseq_eq {f : Bool × CoinSpace → Bool} {k0 k1 : Nat}
    (h0 : DependsOn k0 (fun ω => f (false, ω))) (h1 : DependsOn k1 (fun ω => f (true, ω))) :
    qEq (valTwoConseq f)
        (psi2Q (coinAvgQ k0 (fun ω => boolToQ (f (false, ω))))
               (coinAvgQ k1 (fun ω => boolToQ (f (true, ω))))) := by
  have hact : (SW_TwoSlice Bool).isAct f := ⟨⟨k0, h0⟩, ⟨k1, h1⟩⟩
  unfold valTwoConseq; rw [dif_pos hact]
  exact psi2Q_congr
    (cylAvg_eq_coinAvgQ _ (dep_comp boolToQ h0))
    (cylAvg_eq_coinAvgQ _ (dep_comp boolToQ h1))

theorem valTwoConseq_ua {f : Bool × CoinSpace → Bool} {f₀ : CoinSpace → Bool} {k : Nat}
    (hf₀ : DependsOn k f₀) (heq : ∀ b ω, f (b, ω) = f₀ ω) :
    qEq (valTwoConseq f) (qAdd (coinAvgQ k (fun ω => boolToQ (f₀ ω)))
                               (coinAvgQ k (fun ω => boolToQ (f₀ ω)))) := by
  have h0 : DependsOn k (fun ω => f (false, ω)) := fun ω₁ ω₂ h => by dsimp only []; rw [heq, heq]; exact hf₀ ω₁ ω₂ h
  have h1 : DependsOn k (fun ω => f (true, ω)) := fun ω₁ ω₂ h => by dsimp only []; rw [heq, heq]; exact hf₀ ω₁ ω₂ h
  have e0 : (fun ω => boolToQ (f (false, ω))) = (fun ω => boolToQ (f₀ ω)) := funext (fun ω => by rw [heq])
  have e1 : (fun ω => boolToQ (f (true, ω))) = (fun ω => boolToQ (f₀ ω)) := funext (fun ω => by rw [heq])
  have hv := valTwoConseq_eq h0 h1
  rw [e0, e1] at hv
  exact qEq_trans hv (psi2Q_diag _)

theorem valTwoConseq_bounds {f : Bool × CoinSpace → Bool} (hf : (SW_TwoSlice Bool).isAct f) :
    qLe qZero (valTwoConseq f) ∧ qLe (valTwoConseq f) (qOfInt 2) := by
  let ⟨⟨k0, h0⟩, ⟨k1, h1⟩⟩ := hf
  have hv := valTwoConseq_eq h0 h1
  have b01 : ∀ b : Bool, qLe qZero (boolToQ b) ∧ qLe (boolToQ b) qOne := by
    intro b; cases b <;> exact ⟨by decide, by decide⟩
  have bx := coinAvgQ_01 (k := k0) (F := fun ω => boolToQ (f (false, ω))) (fun ω => b01 _)
  have by' := coinAvgQ_01 (k := k1) (F := fun ω => boolToQ (f (true, ω))) (fun ω => b01 _)
  have bp := psi2Q_bounds bx.1 bx.2 by'.1 by'.2
  exact ⟨qLe_trans bp.1 (qLe_of_qEq (qEq_symm hv)), qLe_trans (qLe_of_qEq hv) bp.2⟩

noncomputable def prefTwoConseq : (SW_TwoSlice Bool).Pref :=
  fun f g => qLe (valTwoConseq g) (valTwoConseq f)

/--
**Theorem 2 (Non-Redundancy of Postulate P3 when `|C/~| = 2`)**:
The polynomial non-monotonic capacity `ψ(x, y) = (x+y)/2 + (x-y)(1-y)/2` on `Bool × CoinSpace`
with `C = Bool` satisfies `P1, P2, P4, P5, P6, P7` (and `CumMeasurable`) while strictly violating
`P3a` (and hence admits no CEU representation).
-/
theorem P3_not_redundant_two_conseq :
    ∃ (W : SWSpace) (R : W.Pref),
      W.P1_WeakOrder R ∧ W.CumMeasurable R ∧ W.P2_UnambigSTP R ∧
      W.P4_CumDom R ∧ W.P5_Nontriv R ∧ W.P6_Fineness R ∧ W.P7_GSW R ∧
      ¬ W.P3a_WeakMono R := by
  let W := SW_TwoSlice Bool
  let R := prefTwoConseq
  have hval_false : qEq (valTwoConseq (W.constAct false)) qZero := by
    have h := valTwoConseq_ua (f := W.constAct false) (f₀ := fun _ => false) (k := 0) (dep_const false) (fun _ _ => rfl)
    have hc := coinAvgQ_const 0 qZero
    exact qEq_trans h (qEq_trans (qAdd_congr hc hc) (qAdd_zero_right qZero))
  have hval_true : qEq (valTwoConseq (W.constAct true)) (qOfInt 2) := by
    have h := valTwoConseq_ua (f := W.constAct true) (f₀ := fun _ => true) (k := 0) (dep_const true) (fun _ _ => rfl)
    have hc := coinAvgQ_const 0 qOne
    have h11 : qEq (qAdd qOne qOne) (qOfInt 2) := by unfold qEq qAdd qOne qOfInt; rfl
    exact qEq_trans h (qEq_trans (qAdd_congr hc hc) h11)
  have htrue_gt_false : W.cStrict R true false := by
    constructor
    · change qLe (valTwoConseq (W.constAct false)) (valTwoConseq (W.constAct true))
      rw [qLe_congr hval_false hval_true]; decide
    · intro hrev
      change qLe (valTwoConseq (W.constAct true)) (valTwoConseq (W.constAct false)) at hrev
      rw [qLe_congr hval_true hval_false] at hrev; exact absurd hrev (by decide)
  have h1 : W.P1_WeakOrder R :=
    ⟨fun f g _ _ => qLe_total (valTwoConseq g) (valTwoConseq f),
     fun _ _ _ _ _ _ h12 h23 => qLe_trans h23 h12⟩
  have hmeas : W.CumMeasurable R := SW_TwoSlice_cumMeas Bool R
  -- P2: on `F_ua`, `valTwoConseq f = 2 * coinAvgQ k f₀`, which is additive across `A` vs `Aᶜ`!
  have h2 : W.P2_UnambigSTP R := by
    intro A f g h h' hfah hgah hfah' hgah'
    let ⟨fa₀, ⟨k1, hk1⟩, e1⟩ := hfah
    let ⟨ga₀, ⟨k2, hk2⟩, e2⟩ := hgah
    let ⟨fa₀', ⟨k3, hk3⟩, e3⟩ := hfah'
    let ⟨ga₀', ⟨k4, hk4⟩, e4⟩ := hgah'
    let k := Nat.max (Nat.max k1 k2) (Nat.max k3 k4)
    have hk1' : DependsOn k fa₀ := dep_mono hk1 (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
    have hk2' : DependsOn k ga₀ := dep_mono hk2 (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
    have hk3' : DependsOn k fa₀' := dep_mono hk3 (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
    have hk4' : DependsOn k ga₀' := dep_mono hk4 (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
    -- Pointwise identity: `boolToQ (fa₀ ω) + boolToQ (ga₀' ω) = boolToQ (ga₀ ω) + boolToQ (fa₀' ω)`!
    have hpt : ∀ ω : CoinSpace,
        qEq (qAdd (boolToQ (fa₀ ω)) (boolToQ (ga₀' ω)))
            (qAdd (boolToQ (ga₀ ω)) (boolToQ (fa₀' ω))) := by
      intro ω
      by_cases ha : A (false, ω)
      · have h1' : fa₀ ω = f (false, ω) := by rw [← e1 false ω]; exact W.splice_pos f h A ha
        have h2' : ga₀ ω = g (false, ω) := by rw [← e2 false ω]; exact W.splice_pos g h A ha
        have h3' : fa₀' ω = f (false, ω) := by rw [← e3 false ω]; exact W.splice_pos f h' A ha
        have h4' : ga₀' ω = g (false, ω) := by rw [← e4 false ω]; exact W.splice_pos g h' A ha
        rw [h1', h2', h3', h4']; exact qAdd_comm _ _
      · have h1' : fa₀ ω = h (false, ω) := by rw [← e1 false ω]; exact W.splice_neg f h A ha
        have h2' : ga₀ ω = h (false, ω) := by rw [← e2 false ω]; exact W.splice_neg g h A ha
        have h3' : fa₀' ω = h' (false, ω) := by rw [← e3 false ω]; exact W.splice_neg f h' A ha
        have h4' : ga₀' ω = h' (false, ω) := by rw [← e4 false ω]; exact W.splice_neg g h' A ha
        rw [h1', h2', h3', h4']; exact qEq_refl _
    have havg_eq : qEq (qAdd (coinAvgQ k (fun ω => boolToQ (fa₀ ω))) (coinAvgQ k (fun ω => boolToQ (ga₀' ω))))
                       (qAdd (coinAvgQ k (fun ω => boolToQ (ga₀ ω))) (coinAvgQ k (fun ω => boolToQ (fa₀' ω)))) := by
      have hL := coinAvgQ_add (k := k) (fun ω => boolToQ (fa₀ ω)) (fun ω => boolToQ (ga₀' ω))
      have hR := coinAvgQ_add (k := k) (fun ω => boolToQ (ga₀ ω)) (fun ω => boolToQ (fa₀' ω))
      have hm1 : qLe (coinAvgQ k (fun ω => qAdd (boolToQ (fa₀ ω)) (boolToQ (ga₀' ω))))
                     (coinAvgQ k (fun ω => qAdd (boolToQ (ga₀ ω)) (boolToQ (fa₀' ω)))) :=
        coinAvgQ_mono (fun ω => qLe_of_qEq (hpt ω))
      have hm2 : qLe (coinAvgQ k (fun ω => qAdd (boolToQ (ga₀ ω)) (boolToQ (fa₀' ω))))
                     (coinAvgQ k (fun ω => qAdd (boolToQ (fa₀ ω)) (boolToQ (ga₀' ω)))) :=
        coinAvgQ_mono (fun ω => qLe_of_qEq (hpt ω).symm)
      have heqM : qEq (coinAvgQ k (fun ω => qAdd (boolToQ (fa₀ ω)) (boolToQ (ga₀' ω))))
                      (coinAvgQ k (fun ω => qAdd (boolToQ (ga₀ ω)) (boolToQ (fa₀' ω)))) := by
        unfold qLe at hm1 hm2; unfold qEq; omega
      exact qEq_trans (qEq_symm hL) (qEq_trans heqM hR)
    have hdoub_iff : ∀ a b : Q, qLe (qAdd a a) (qAdd b b) ↔ qLe a b := by
      intro a b; constructor
      · intro h; apply Classical.byContradiction; intro hnot
        have hlt := (qLt_iff_not_qLe b a).2 hnot
        exact (qLt_iff_not_qLe _ _).1 (qAdd_strict_left hlt (qLe_of_qLt hlt)) h
      · intro h; exact qAdd_mono h h
    change qLe (valTwoConseq _) (valTwoConseq _) ↔ qLe (valTwoConseq _) (valTwoConseq _)
    rw [qLe_congr (valTwoConseq_ua hk2' e2) (valTwoConseq_ua hk1' e1),
        qLe_congr (valTwoConseq_ua hk4' e4) (valTwoConseq_ua hk3' e3),
        hdoub_iff, hdoub_iff]
    -- `a2 ≤ a1 ↔ a4 ≤ a3` given `a1 + a4 = a2 + a3`!
    let a1 := coinAvgQ k (fun ω => boolToQ (fa₀ ω))
    let a2 := coinAvgQ k (fun ω => boolToQ (ga₀ ω))
    let a3 := coinAvgQ k (fun ω => boolToQ (fa₀' ω))
    let a4 := coinAvgQ k (fun ω => boolToQ (ga₀' ω))
    constructor
    · intro hle
      have s1 : qLe (qAdd a2 a3) (qAdd a1 a3) := qAdd_mono hle (qLe_refl a3)
      have s2 : qLe (qAdd a1 a4) (qAdd a1 a3) := qLe_trans (qLe_of_qEq havg_eq) s1
      have s3 : qLe (qAdd a4 a1) (qAdd a3 a1) :=
        qLe_trans (qLe_of_qEq (qAdd_comm a4 a1)) (qLe_trans s2 (qLe_of_qEq (qAdd_comm a1 a3)))
      exact qAdd_cancel_right.1 s3
    · intro hle
      have s1 : qLe (qAdd a1 a4) (qAdd a1 a3) := qAdd_mono (qLe_refl a1) hle
      have s2 : qLe (qAdd a2 a3) (qAdd a1 a3) := qLe_trans (qLe_of_qEq (qEq_symm havg_eq)) s1
      exact qAdd_cancel_right.1 s2
  -- P4: Cumulative set `E := fun b => b = true` gives `f ≽ g` directly!
  have h4 : W.P4_CumDom R := by
    intro f g _ _ hcum
    have hE : W.IsCumSet R (fun b => b = true) := by
      intro α β hα hβα; cases β
      · rw [hα] at hβα; exact False.elim (htrue_gt_false.2 hβα)
      · rfl
    let ⟨α, β, hαβ, hbet⟩ := hcum (fun b => b = true) hE
    have hαt : α = true := by
      cases α
      · cases β
        · exact False.elim (hαβ.2 (qLe_refl _))
        · exact False.elim (htrue_gt_false.2 hαβ.1)
      · rfl
    have hβf : β = false := by
      cases β
      · rfl
      · rw [hαt] at hαβ; exact False.elim (hαβ.2 (qLe_refl _))
    rw [hαt, hβf] at hbet
    have hf_eq : W.splice (W.constAct true) (fun s => f s = true) (W.constAct false) = f := by
      funext s; cases hs : f s
      · rw [W.splice_neg _ _ _ (by rw [hs]; exact Bool.false_ne_true)]; rfl
      · rw [W.splice_pos _ _ _ hs]; rfl
    have hg_eq : W.splice (W.constAct true) (fun s => g s = true) (W.constAct false) = g := by
      funext s; cases hs : g s
      · rw [W.splice_neg _ _ _ (by rw [hs]; exact Bool.false_ne_true)]; rfl
      · rw [W.splice_pos _ _ _ hs]; rfl
    rw [hf_eq, hg_eq] at hbet; exact hbet
  -- P5: `true ≻ false`.
  have h5 : W.P5_Nontriv R := ⟨true, false, htrue_gt_false⟩
  -- P6: on `F_ua`, `valTwoConseq f = 2 * coinAvgQ f₀`, so cell partition of depth `m` changes `valTwoConseq` by `≤ 2 / 2^m`!
  have h6 : W.P6_Fineness R := by
    intro α f g ⟨f₀, ⟨kf, hkf⟩, ef⟩ _
    have hvf := valTwoConseq_ua hkf ef
    have b01 : ∀ b : Bool, qLe qZero (boolToQ b) ∧ qLe (boolToQ b) qOne := by
      intro b; cases b <;> exact ⟨by decide, by decide⟩
    constructor
    · intro hfg
      have hlt : qLt (valTwoConseq g) (qAdd (coinAvgQ kf (fun ω => boolToQ (f₀ ω)))
                                            (coinAvgQ kf (fun ω => boolToQ (f₀ ω)))) :=
        qLt_of_lt_of_le ((qLt_iff_not_qLe _ _).2 hfg.2) (qLe_of_qEq hvf)
      let ⟨m, hm⟩ := exists_two_invPow2_lt hlt
      let P : Fin (pow2 m) → Bool × CoinSpace → Prop := fun j s => coinCell m j s.2
      refine ⟨pow2 m, P, ⟨fun j => ⟨coinCell m j, ⟨m, dep_coinCell m j⟩, fun _ _ => Iff.rfl⟩,
        fun s => coinCell_cover m s.2, fun j k s hj hk => coinCell_disjoint m j k s.2 hj hk⟩, fun j => ?_⟩
      let h₀ := spliceFn (fun _ => α) (coinCell m j) f₀
      have hh₀_dep : DependsOn (Nat.max kf m) h₀ := by
        have := dep_splice (dep_const α) hkf (dep_coinCell m j)
        exact dep_mono this (Nat.max_le.2 ⟨Nat.zero_le _, Nat.le_refl _⟩)
      have hsp_eq : ∀ b ω, W.splice (W.constAct α) (P j) f (b, ω) = h₀ ω := by
        intro b ω; dsimp only [h₀, P]; unfold SWSpace.splice spliceFn; rw [ef b ω]; rfl
      have hvh := valTwoConseq_ua hh₀_dep hsp_eq
      have hdiff := coinAvgQ_change_on_cell (k := Nat.max kf m) (m := m) (j := j)
        (F := fun ω => boolToQ (f₀ ω)) (G := fun ω => boolToQ (h₀ ω))
        (dep_mono (dep_comp boolToQ hkf) (Nat.le_max_left kf m)) (dep_comp boolToQ hh₀_dep)
        (fun ω => b01 _) (fun ω => b01 _)
        (fun ω hnc => by dsimp only [h₀]; unfold spliceFn; rw [if_neg hnc])
      have ef_eq := coinAvgQ_eq_of_dep (dep_comp boolToQ hkf) (dep_mono (dep_comp boolToQ hkf) (Nat.le_max_left kf m))
      have h2f_le : qLe (qAdd (coinAvgQ kf (fun ω => boolToQ (f₀ ω))) (coinAvgQ kf (fun ω => boolToQ (f₀ ω))))
                        (qAdd (qAdd (coinAvgQ (Nat.max kf m) (fun ω => boolToQ (h₀ ω)))
                                    (coinAvgQ (Nat.max kf m) (fun ω => boolToQ (h₀ ω))))
                              (qAdd (qInvPow2 m) (qInvPow2 m))) := by
        have s1 := qAdd_mono (qLe_trans (qLe_of_qEq ef_eq) hdiff.1) (qLe_trans (qLe_of_qEq ef_eq) hdiff.1)
        -- `(H + e) + (H + e) = (H + H) + (e + e)`
        have swap : ∀ a b : Q, qEq (qAdd (qAdd a b) (qAdd a b)) (qAdd (qAdd a a) (qAdd b b)) := by
          intro a b
          have t1 := qAdd_assoc a b (qAdd a b)
          have t2 := qAdd_congr (qEq_refl a) (qEq_symm (qAdd_assoc b a b))
          have t3 := qAdd_congr (qEq_refl a) (qAdd_congr (qAdd_comm b a) (qEq_refl b))
          have t4 := qAdd_congr (qEq_refl a) (qAdd_assoc a b b)
          have t5 := qEq_symm (qAdd_assoc a a (qAdd b b))
          exact qEq_trans t1 (qEq_trans t2 (qEq_trans t3 (qEq_trans t4 t5)))
        exact qLe_trans s1 (qLe_of_qEq (swap _ _))
      have hgt : qLt (valTwoConseq g) (valTwoConseq (W.splice (W.constAct α) (P j) f)) := by
        rw [qLt_iff_not_qLe]; intro hle
        have hle' : qLe (qAdd (coinAvgQ (Nat.max kf m) (fun ω => boolToQ (h₀ ω)))
                              (coinAvgQ (Nat.max kf m) (fun ω => boolToQ (h₀ ω))))
                        (valTwoConseq g) :=
          qLe_trans (qLe_of_qEq (qEq_symm hvh)) hle
        have hle2 : qLe (qAdd (coinAvgQ kf (fun ω => boolToQ (f₀ ω))) (coinAvgQ kf (fun ω => boolToQ (f₀ ω))))
                        (qAdd (valTwoConseq g) (qAdd (qInvPow2 m) (qInvPow2 m))) :=
          qLe_trans h2f_le (qAdd_mono hle' (qLe_refl _))
        exact (qLt_iff_not_qLe _ _).1 hm hle2
      exact ⟨qLe_of_qLt hgt, (qLt_iff_not_qLe _ _).1 hgt⟩
    · intro hgf
      have hlt : qLt (qAdd (coinAvgQ kf (fun ω => boolToQ (f₀ ω)))
                           (coinAvgQ kf (fun ω => boolToQ (f₀ ω)))) (valTwoConseq g) :=
        qLt_of_le_of_lt (qLe_of_qEq (qEq_symm hvf)) ((qLt_iff_not_qLe _ _).2 hgf.2)
      let ⟨m, hm⟩ := exists_two_invPow2_lt hlt
      let P : Fin (pow2 m) → Bool × CoinSpace → Prop := fun j s => coinCell m j s.2
      refine ⟨pow2 m, P, ⟨fun j => ⟨coinCell m j, ⟨m, dep_coinCell m j⟩, fun _ _ => Iff.rfl⟩,
        fun s => coinCell_cover m s.2, fun j k s hj hk => coinCell_disjoint m j k s.2 hj hk⟩, fun j => ?_⟩
      let h₀ := spliceFn (fun _ => α) (coinCell m j) f₀
      have hh₀_dep : DependsOn (Nat.max kf m) h₀ := by
        have := dep_splice (dep_const α) hkf (dep_coinCell m j)
        exact dep_mono this (Nat.max_le.2 ⟨Nat.zero_le _, Nat.le_refl _⟩)
      have hsp_eq : ∀ b ω, W.splice (W.constAct α) (P j) f (b, ω) = h₀ ω := by
        intro b ω; dsimp only [h₀, P]; unfold SWSpace.splice spliceFn; rw [ef b ω]; rfl
      have hvh := valTwoConseq_ua hh₀_dep hsp_eq
      have hdiff := coinAvgQ_change_on_cell (k := Nat.max kf m) (m := m) (j := j)
        (F := fun ω => boolToQ (f₀ ω)) (G := fun ω => boolToQ (h₀ ω))
        (dep_mono (dep_comp boolToQ hkf) (Nat.le_max_left kf m)) (dep_comp boolToQ hh₀_dep)
        (fun ω => b01 _) (fun ω => b01 _)
        (fun ω hnc => by dsimp only [h₀]; unfold spliceFn; rw [if_neg hnc])
      have ef_eq := coinAvgQ_eq_of_dep (dep_mono (dep_comp boolToQ hkf) (Nat.le_max_left kf m)) (dep_comp boolToQ hkf)
      have h2h_le : qLe (qAdd (coinAvgQ (Nat.max kf m) (fun ω => boolToQ (h₀ ω)))
                              (coinAvgQ (Nat.max kf m) (fun ω => boolToQ (h₀ ω))))
                        (qAdd (qAdd (coinAvgQ kf (fun ω => boolToQ (f₀ ω))) (coinAvgQ kf (fun ω => boolToQ (f₀ ω))))
                              (qAdd (qInvPow2 m) (qInvPow2 m))) := by
        have s0 := qLe_trans hdiff.2 (qAdd_mono (qLe_of_qEq ef_eq) (qLe_refl _))
        have s1 := qAdd_mono s0 s0
        have swap : ∀ a b : Q, qEq (qAdd (qAdd a b) (qAdd a b)) (qAdd (qAdd a a) (qAdd b b)) := by
          intro a b
          have t1 := qAdd_assoc a b (qAdd a b)
          have t2 := qAdd_congr (qEq_refl a) (qEq_symm (qAdd_assoc b a b))
          have t3 := qAdd_congr (qEq_refl a) (qAdd_congr (qAdd_comm b a) (qEq_refl b))
          have t4 := qAdd_congr (qEq_refl a) (qAdd_assoc a b b)
          have t5 := qEq_symm (qAdd_assoc a a (qAdd b b))
          exact qEq_trans t1 (qEq_trans t2 (qEq_trans t3 (qEq_trans t4 t5)))
        exact qLe_trans s1 (qLe_of_qEq (swap _ _))
      have hgt : qLt (valTwoConseq (W.splice (W.constAct α) (P j) f)) (valTwoConseq g) :=
        qLt_of_le_of_lt (qLe_trans (qLe_of_qEq hvh) h2h_le) hm
      exact ⟨qLe_of_qLt hgt, (qLt_iff_not_qLe _ _).1 hgt⟩
  -- P7: `|C| = 2`, so every nonempty `f`-convex `A` is either constant for `f` or equals `S`!
  have h7 : W.P7_GSW R := by
    intro f g A hf _ _ ⟨s1, hs1⟩ hconv
    by_cases hconst : ∀ s, A s → f s = f s1
    · have hsp : W.splice (W.constAct (f s1)) A f = f := by
        funext s; by_cases ha : A s
        · rw [W.splice_pos _ _ _ ha]; exact (hconst s ha).symm
        · rw [W.splice_neg _ _ _ ha]
      exact ⟨fun hall => by have h := hall s1 hs1; rw [hsp] at h; exact h,
             fun hall => by have h := hall s1 hs1; rw [hsp] at h; exact h⟩
    · -- `f` takes BOTH `true` and `false` on `A` → by `f`-convexity `A = S`!
      have hboth : (∃ sT, A sT ∧ f sT = true) ∧ (∃ sF, A sF ∧ f sF = false) := by
        have hne : ∃ s2, A s2 ∧ f s2 ≠ f s1 := by
          apply Classical.byContradiction; intro hnot
          exact hconst (fun s hs => Classical.byContradiction (fun hne => hnot ⟨s, hs, hne⟩))
        let ⟨s2, hs2, hne2⟩ := hne
        cases h1' : f s1 <;> cases h2' : f s2
        · rw [h1', h2'] at hne2; exact False.elim (hne2 rfl)
        · exact ⟨⟨s2, hs2, h2'⟩, ⟨s1, hs1, h1'⟩⟩
        · exact ⟨⟨s1, hs1, h1'⟩, ⟨s2, hs2, h2'⟩⟩
        · rw [h1', h2'] at hne2; exact False.elim (hne2 rfl)
      let ⟨⟨sT, hsT, hfT⟩, ⟨sF, hsF, hfF⟩⟩ := hboth
      have hA_all : ∀ s, A s := by
        intro s
        apply hconv sT s sF hsT hsF
        · rw [hfT]; cases f s
          · exact htrue_gt_false.1
          · exact qLe_refl _
        · rw [hfF]; cases f s
          · exact qLe_refl _
          · exact htrue_gt_false.1
      have hA_eq : A = (fun _ => True) := funext (fun s => propext ⟨fun _ => trivial, fun _ => hA_all s⟩)
      have hbf := valTwoConseq_bounds hf
      constructor
      · intro hall
        have hF := hall sF hsF
        rw [hA_eq, W.splice_eq_left, hfF] at hF
        -- `val g ≤ val (const false) = 0 ≤ val f`!
        exact qLe_trans hF (qLe_trans (qLe_of_qEq hval_false) hbf.1)
      · intro hall
        have hT := hall sT hsT
        rw [hA_eq, W.splice_eq_left, hfT] at hT
        -- `val f ≤ 2 = val (const true) ≤ val g`!
        exact qLe_trans hbf.2 (qLe_trans (qLe_of_qEq (qEq_symm hval_true)) hT)
  -- ¬ P3a: `A = {true} × {ω | ω 0 = false}`, `f = 1_{{false} × Ω}`, `true ≽ false`,
  -- yet `val (true A f) = 7/4 < 2 = val (false A f)`!
  have hnot3a : ¬ W.P3a_WeakMono R := by
    intro h3a
    let A : Bool × CoinSpace → Prop := fun s => s.1 = true ∧ s.2 0 = false
    let f : Bool × CoinSpace → Bool := fun s => !s.1
    have hA : W.isEvent A :=
      ⟨⟨0, fun _ _ _ => by dsimp only [A]; apply propext; exact ⟨fun h => False.elim (Bool.false_ne_true h.1), fun h => False.elim (Bool.false_ne_true h.1)⟩⟩,
       ⟨1, fun ω₁ ω₂ heq => by dsimp only [A]; rw [heq 0 Nat.zero_lt_one]⟩⟩
    have hf : W.isAct f := ⟨⟨0, dep_const true⟩, ⟨0, dep_const false⟩⟩
    have hres := h3a A f true false hA hf htrue_gt_false.1
    have h1_val : qEq (valTwoConseq (W.splice (W.constAct true) A f)) ⟨7, 4, by omega⟩ := by
      have h0 : DependsOn 1 (fun ω => W.splice (W.constAct true) A f (false, ω)) := fun _ _ _ => by
        dsimp only []
        rw [W.splice_neg _ _ _ (fun h => Bool.false_ne_true h.1), W.splice_neg _ _ _ (fun h => Bool.false_ne_true h.1)]
      have h1 : DependsOn 1 (fun ω => W.splice (W.constAct true) A f (true, ω)) := fun ω₁ ω₂ heq => by
        dsimp only []
        have e : ω₁ 0 = ω₂ 0 := heq 0 Nat.zero_lt_one
        unfold SWSpace.splice spliceFn; dsimp only [A]; rw [e]; rfl
      have hv := valTwoConseq_eq h0 h1
      have ex : qEq (coinAvgQ 1 (fun ω => boolToQ (W.splice (W.constAct true) A f (false, ω)))) qOne := by
        have heq : (fun ω => boolToQ (W.splice (W.constAct true) A f (false, ω))) = (fun _ => qOne) := by
          funext ω; rw [W.splice_neg _ _ _ (fun h => Bool.false_ne_true h.1)]; rfl
        rw [heq]; exact coinAvgQ_const 1 qOne
      have ey : qEq (coinAvgQ 1 (fun ω => boolToQ (W.splice (W.constAct true) A f (true, ω)))) qHalf := by
        have e1 : W.splice (W.constAct true) A f (true, consBit false (fun _ => false)) = true :=
          W.splice_pos _ _ _ ⟨rfl, rfl⟩
        have e2 : W.splice (W.constAct true) A f (true, consBit true (fun _ => false)) = false :=
          W.splice_neg _ _ _ (fun h => Bool.noConfusion h.2)
        unfold coinAvgQ coinSumQ allPrefixes listSumQ
        simp only [List.map, List.append]
        rw [e1, e2]; unfold boolToQ qEq qDivPow2 qAdd qOne qZero qHalf qOfInt pow2; decide
      have ep : qEq (psi2Q qOne qHalf) ⟨7, 4, by omega⟩ := by
        unfold psi2Q qEq qAdd qSub qMul qOne qHalf qOfInt; decide
      exact qEq_trans hv (qEq_trans (psi2Q_congr ex ey) ep)
    have h2_val : qEq (valTwoConseq (W.splice (W.constAct false) A f)) (qOfInt 2) := by
      have h0 : DependsOn 0 (fun ω => W.splice (W.constAct false) A f (false, ω)) := fun _ _ _ => by
        dsimp only []
        rw [W.splice_neg _ _ _ (fun h => Bool.false_ne_true h.1), W.splice_neg _ _ _ (fun h => Bool.false_ne_true h.1)]
      have h1 : DependsOn 0 (fun ω => W.splice (W.constAct false) A f (true, ω)) := fun ω₁ ω₂ _ => by
        dsimp only []
        by_cases h1' : ω₁ 0 = false <;> by_cases h2' : ω₂ 0 = false
        · rw [W.splice_pos _ _ _ (show A (true, ω₁) from ⟨rfl, h1'⟩),
              W.splice_pos _ _ _ (show A (true, ω₂) from ⟨rfl, h2'⟩)]; rfl
        · rw [W.splice_pos _ _ _ (show A (true, ω₁) from ⟨rfl, h1'⟩),
              W.splice_neg _ _ _ (show ¬ A (true, ω₂) from fun h => h2' h.2)]; rfl
        · rw [W.splice_neg _ _ _ (show ¬ A (true, ω₁) from fun h => h1' h.2),
              W.splice_pos _ _ _ (show A (true, ω₂) from ⟨rfl, h2'⟩)]; rfl
        · rw [W.splice_neg _ _ _ (show ¬ A (true, ω₁) from fun h => h1' h.2),
              W.splice_neg _ _ _ (show ¬ A (true, ω₂) from fun h => h2' h.2)]
      have hv := valTwoConseq_eq h0 h1
      have ex : qEq (coinAvgQ 0 (fun ω => boolToQ (W.splice (W.constAct false) A f (false, ω)))) qOne := by
        have heq : (fun ω => boolToQ (W.splice (W.constAct false) A f (false, ω))) = (fun _ => qOne) := by
          funext ω; rw [W.splice_neg _ _ _ (fun h => Bool.false_ne_true h.1)]; rfl
        rw [heq]; exact coinAvgQ_const 0 qOne
      have ey : qEq (coinAvgQ 0 (fun ω => boolToQ (W.splice (W.constAct false) A f (true, ω)))) qZero := by
        have heq : (fun ω => boolToQ (W.splice (W.constAct false) A f (true, ω))) = (fun _ => qZero) := by
          funext ω; by_cases h' : ω 0 = false
          · rw [W.splice_pos _ _ _ (show A (true, ω) from ⟨rfl, h'⟩)]; rfl
          · rw [W.splice_neg _ _ _ (show ¬ A (true, ω) from fun h => h' h.2)]; rfl
        rw [heq]; exact coinAvgQ_const 0 qZero
      have ep : qEq (psi2Q qOne qZero) (qOfInt 2) := by
        unfold psi2Q qEq qAdd qSub qMul qOne qZero qOfInt; decide
      exact qEq_trans hv (qEq_trans (psi2Q_congr ex ey) ep)
    change qLe (valTwoConseq (W.splice (W.constAct false) A f))
               (valTwoConseq (W.splice (W.constAct true) A f)) at hres
    rw [qLe_congr h2_val h1_val] at hres
    exact absurd hres (by decide)
  exact ⟨W, R, h1, hmeas, h2, h4, h5, h6, h7, hnot3a⟩

/-! ## Part VI: Stage 2 & Stage 3 Countermodels (Minimality, Sharp Boundaries, and Duality) -/

/-- Single-slice coin-flip space `(CoinSpace, C)` where all cylinder events are unambiguous (`A = A_ua`). -/
def SW_Coin (C : Type) : SWSpace where
  S := CoinSpace
  s0 := fun _ => false
  C := C
  isEvent := IsCylEvent
  isUAEvent := IsCylEvent
  ua_sub _ h := h
  ua_empty := ⟨0, dep_const False⟩
  ua_univ := ⟨0, dep_const True⟩
  ua_compl _ h := let ⟨k, hk⟩ := h; ⟨k, fun ω₁ ω₂ heq => congrArg Not (hk ω₁ ω₂ heq)⟩
  ua_inter _ _ hA hB :=
    let ⟨kA, hkA⟩ := hA; let ⟨kB, hkB⟩ := hB
    ⟨Nat.max kA kB, fun ω₁ ω₂ heq => by
      dsimp only []
      rw [dep_mono hkA (Nat.le_max_left kA kB) ω₁ ω₂ heq, dep_mono hkB (Nat.le_max_right kA kB) ω₁ ω₂ heq]⟩
  ua_union _ _ hA hB :=
    let ⟨kA, hkA⟩ := hA; let ⟨kB, hkB⟩ := hB
    ⟨Nat.max kA kB, fun ω₁ ω₂ heq => by
      dsimp only []
      rw [dep_mono hkA (Nat.le_max_left kA kB) ω₁ ω₂ heq, dep_mono hkB (Nat.le_max_right kA kB) ω₁ ω₂ heq]⟩
  ev_compl _ h := let ⟨k, hk⟩ := h; ⟨k, fun ω₁ ω₂ heq => congrArg Not (hk ω₁ ω₂ heq)⟩
  ev_inter _ _ hA hB :=
    let ⟨kA, hkA⟩ := hA; let ⟨kB, hkB⟩ := hB
    ⟨Nat.max kA kB, fun ω₁ ω₂ heq => by
      dsimp only []
      rw [dep_mono hkA (Nat.le_max_left kA kB) ω₁ ω₂ heq, dep_mono hkB (Nat.le_max_right kA kB) ω₁ ω₂ heq]⟩
  ev_union _ _ hA hB :=
    let ⟨kA, hkA⟩ := hA; let ⟨kB, hkB⟩ := hB
    ⟨Nat.max kA kB, fun ω₁ ω₂ heq => by
      dsimp only []
      rw [dep_mono hkA (Nat.le_max_left kA kB) ω₁ ω₂ heq, dep_mono hkB (Nat.le_max_right kA kB) ω₁ ω₂ heq]⟩
  isAct := IsCylAct
  isUAAct := IsCylAct
  uaAct_sub _ h := h
  const_uaAct α := ⟨0, dep_const α⟩
  splice_act _ _ _ hf hg hA :=
    let ⟨kf, hkf⟩ := hf; let ⟨kg, hkg⟩ := hg; let ⟨kA, hkA⟩ := hA
    ⟨Nat.max kf (Nat.max kg kA), dep_splice hkf hkg hkA⟩
  splice_uaAct _ _ _ hf hg hA :=
    let ⟨kf, hkf⟩ := hf; let ⟨kg, hkg⟩ := hg; let ⟨kA, hkA⟩ := hA
    ⟨Nat.max kf (Nat.max kg kA), dep_splice hkf hkg hkA⟩

theorem SW_Coin_cumMeas (C : Type) (R : (SW_Coin C).Pref) : (SW_Coin C).CumMeasurable R :=
  ⟨fun _ E ⟨k, hk⟩ _ => ⟨k, dep_comp E hk⟩, fun _ E ⟨k, hk⟩ _ => ⟨k, dep_comp E hk⟩⟩

/-- Finite discrete space `(S, C)` where all events are unambiguous (`A = A_ua = 2^S`). -/
def SW_Discrete (S : Type) (s0 : S) (C : Type) : SWSpace where
  S := S
  s0 := s0
  C := C
  isEvent _ := True
  isUAEvent _ := True
  ua_sub _ _ := trivial
  ua_empty := trivial
  ua_univ := trivial
  ua_compl _ _ := trivial
  ua_inter _ _ _ _ := trivial
  ua_union _ _ _ _ := trivial
  ev_compl _ _ := trivial
  ev_inter _ _ _ _ := trivial
  ev_union _ _ _ _ := trivial
  isAct _ := True
  isUAAct _ := True
  uaAct_sub _ _ := trivial
  const_uaAct _ := trivial
  splice_act _ _ _ _ _ _ := trivial
  splice_uaAct _ _ _ _ _ _ := trivial

/-- Discrete space `(S, C)` with trivial unambiguous algebra `A_ua = {∅, S}` and `F_ua = constants`. -/
def SW_TrivialUA (S : Type) (s0 : S) (C : Type) : SWSpace where
  S := S
  s0 := s0
  C := C
  isEvent _ := True
  isUAEvent A := (∀ s, ¬ A s) ∨ (∀ s, A s)
  ua_sub _ _ := trivial
  ua_empty := Or.inl (fun _ h => h)
  ua_univ := Or.inr (fun _ => trivial)
  ua_compl A h := match h with
    | Or.inl h0 => Or.inr h0
    | Or.inr h1 => Or.inl (fun s hna => hna (h1 s))
  ua_inter A B hA hB := match hA, hB with
    | Or.inl h0, _ => Or.inl (fun s h => h0 s h.1)
    | _, Or.inl h0 => Or.inl (fun s h => h0 s h.2)
    | Or.inr h1, Or.inr h2 => Or.inr (fun s => ⟨h1 s, h2 s⟩)
  ua_union A B hA hB := match hA, hB with
    | Or.inr h1, _ => Or.inr (fun s => Or.inl (h1 s))
    | _, Or.inr h2 => Or.inr (fun s => Or.inr (h2 s))
    | Or.inl h0, Or.inl h1 => Or.inl (fun s h => match h with | Or.inl a => h0 s a | Or.inr b => h1 s b)
  ev_compl _ _ := trivial
  ev_inter _ _ _ _ := trivial
  ev_union _ _ _ _ := trivial
  isAct _ := True
  isUAAct f := ∃ c : C, ∀ s, f s = c
  uaAct_sub _ _ := trivial
  const_uaAct α := ⟨α, fun _ => rfl⟩
  splice_act _ _ _ _ _ _ := trivial
  splice_uaAct f g A hf hg hA :=
    let ⟨cf, hcf⟩ := hf; let ⟨cg, hcg⟩ := hg
    match hA with
    | Or.inl h0 => ⟨cg, fun s => by unfold spliceFn; rw [if_neg (h0 s), hcg s]⟩
    | Or.inr h1 => ⟨cf, fun s => by unfold spliceFn; rw [if_pos (h1 s), hcf s]⟩

/-- **Stage 2 — Countermodel 4 (Independence of `P5` / `P5_ThreeConseq`)**:
    Universal Indifference satisfies `P1, P2, P3, P4, P6, P7` while violating `P5` (and `P5_ThreeConseq`). -/
theorem countermodel_drop_P5 :
    ∃ (W : SWSpace) (R : W.Pref),
      W.P1_WeakOrder R ∧ W.CumMeasurable R ∧ W.P2_UnambigSTP R ∧ W.P3_Full R ∧
      W.P4_CumDom R ∧ W.P6_Fineness R ∧ W.P7_GSW R ∧ ¬ W.P5_Nontriv R := by
  let W := SW_Coin Bool
  let R : W.Pref := fun _ _ => True
  refine ⟨W, R, ⟨fun _ _ _ _ => Or.inl trivial, fun _ _ _ _ _ _ _ _ => trivial⟩,
    SW_Coin_cumMeas Bool R,
    fun _ _ _ _ _ _ _ _ _ => Iff.rfl,
    ⟨fun _ _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ _ _ => trivial⟩,
    fun _ _ _ _ _ => trivial,
    fun _ _ _ _ _ => ⟨fun h => False.elim (h.2 trivial), fun h => False.elim (h.2 trivial)⟩,
    fun _ _ _ _ _ _ _ _ => ⟨fun _ => trivial, fun _ => trivial⟩,
    fun ⟨_, _, h⟩ => h.2 trivial⟩

/-- **Stage 2 — Countermodel 5 (Independence of `P6`)**:
    Two-state atomic SEU (`S = Bool`, `P = (1/2, 1/2)`, `C = QUnit`) satisfies
    `P1, P2, P3, P4, P5_ThreeConseq, P7` while violating `P6`. -/
theorem countermodel_drop_P6 :
    ∃ (W : SWSpace) (R : W.Pref),
      W.P1_WeakOrder R ∧ W.CumMeasurable R ∧ W.P2_UnambigSTP R ∧ W.P3_Full R ∧
      W.P4_CumDom R ∧ W.P5_ThreeConseq R ∧ W.P7_GSW R ∧ ¬ W.P6_Fineness R := by
  let W := SW_Discrete Bool false QUnit
  let V : (Bool → QUnit) → Q := fun f => qAdd (f false).val (f true).val
  let R : W.Pref := fun f g => qLe (V g) (V f)
  have h1 : W.P1_WeakOrder R :=
    ⟨fun f g _ _ => qLe_total (V g) (V f), fun _ _ _ _ _ _ h12 h23 => qLe_trans h23 h12⟩
  have hmeas : W.CumMeasurable R := ⟨fun _ _ _ _ => trivial, fun _ _ _ _ => trivial⟩
  have hconst_le : ∀ α β : QUnit, W.cPref R α β ↔ qLe β.val α.val := by
    intro α β; constructor
    · intro h; apply Classical.byContradiction; intro hnot
      have hlt := (qLt_iff_not_qLe α.val β.val).2 hnot
      exact (qLt_iff_not_qLe _ _).1 (qAdd_strict_left hlt (qLe_of_qLt hlt)) h
    · intro h; exact qAdd_mono h h
  have h2 : W.P2_UnambigSTP R := by
    intro A f g h h' _ _ _ _
    -- Compare `V (f A h) ≥ V (g A h)` ↔ `V (f A h') ≥ V (g A h')` by cases on `A false, A true`!
    by_cases h0 : A false <;> by_cases h1' : A true
    · have e1 : V (W.splice f A h) = V (W.splice f A h') := by
        dsimp only [V]; rw [W.splice_pos _ _ _ h0, W.splice_pos _ _ _ h1', W.splice_pos _ _ _ h0, W.splice_pos _ _ _ h1']
      have e2 : V (W.splice g A h) = V (W.splice g A h') := by
        dsimp only [V]; rw [W.splice_pos _ _ _ h0, W.splice_pos _ _ _ h1', W.splice_pos _ _ _ h0, W.splice_pos _ _ _ h1']
      change qLe _ _ ↔ qLe _ _; rw [e1, e2]
    · change qLe (qAdd _ _) (qAdd _ _) ↔ qLe (qAdd _ _) (qAdd _ _)
      rw [W.splice_pos _ _ _ h0, W.splice_neg _ _ _ h1', W.splice_pos _ _ _ h0, W.splice_neg _ _ _ h1',
          W.splice_pos _ _ _ h0, W.splice_neg _ _ _ h1', W.splice_pos _ _ _ h0, W.splice_neg _ _ _ h1']
      rw [qAdd_cancel_right, qAdd_cancel_right]
    · change qLe (qAdd _ _) (qAdd _ _) ↔ qLe (qAdd _ _) (qAdd _ _)
      rw [W.splice_neg _ _ _ h0, W.splice_pos _ _ _ h1', W.splice_neg _ _ _ h0, W.splice_pos _ _ _ h1',
          W.splice_neg _ _ _ h0, W.splice_pos _ _ _ h1', W.splice_neg _ _ _ h0, W.splice_pos _ _ _ h1']
      have hcomm : ∀ a b c d : Q, qLe (qAdd a b) (qAdd c d) ↔ qLe (qAdd b a) (qAdd d c) :=
        fun a b c d => qLe_congr (qAdd_comm a b) (qAdd_comm c d)
      rw [hcomm (h false).val (g true).val (h false).val (f true).val,
          hcomm (h' false).val (g true).val (h' false).val (f true).val,
          qAdd_cancel_right, qAdd_cancel_right]
    · change qLe (qAdd _ _) (qAdd _ _) ↔ qLe (qAdd _ _) (qAdd _ _)
      rw [W.splice_neg _ _ _ h0, W.splice_neg _ _ _ h1', W.splice_neg _ _ _ h0, W.splice_neg _ _ _ h1',
          W.splice_neg _ _ _ h0, W.splice_neg _ _ _ h1', W.splice_neg _ _ _ h0, W.splice_neg _ _ _ h1']
      exact ⟨fun _ => qLe_refl _, fun _ => qLe_refl _⟩
  have h53 : W.P5_ThreeConseq R := by
    refine ⟨quOne, quHalf, quZero, ?_, ?_⟩
    · exact ⟨(hconst_le quOne quHalf).2 (by decide), fun h => absurd ((hconst_le quHalf quOne).1 h) (by decide)⟩
    · exact ⟨(hconst_le quHalf quZero).2 (by decide), fun h => absurd ((hconst_le quZero quHalf).1 h) (by decide)⟩
  have h7 : W.P7_GSW R := by
    intro f g A _ _ _ ⟨s1, hs1⟩ _
    -- On `Bool`, `f` attains its min and max on `A` among `{false, true}`!
    by_cases hother : A (!s1)
    · -- `A = Bool` (`s1` and `!s1` are both in `A`!)
      let smin := if qLe (f s1).val (f (!s1)).val then s1 else !s1
      let smax := if qLe (f s1).val (f (!s1)).val then !s1 else s1
      have hsmin : A smin := by dsimp only [smin]; split <;> assumption
      have hsmax : A smax := by dsimp only [smax]; split <;> assumption
      have hAall : ∀ b : Bool, A b := fun b => by cases s1 <;> cases b <;> assumption
      have hmin_le : ∀ b : Bool, qLe (f smin).val (f b).val := fun b => by
        dsimp only [smin]; split
        · rename_i h; cases s1 <;> cases b <;> first | exact qLe_refl _ | exact h
        · rename_i h; have h' := qLe_of_qLt ((qLt_iff_not_qLe _ _).2 h)
          cases s1 <;> cases b <;> first | exact qLe_refl _ | exact h'
      have hmax_ge : ∀ b : Bool, qLe (f b).val (f smax).val := fun b => by
        dsimp only [smax]; split
        · rename_i h; cases s1 <;> cases b <;> first | exact qLe_refl _ | exact h
        · rename_i h; have h' := qLe_of_qLt ((qLt_iff_not_qLe _ _).2 h)
          cases s1 <;> cases b <;> first | exact qLe_refl _ | exact h'
      constructor
      · intro hall
        have h := hall smin hsmin
        have hsp : W.splice (W.constAct (f smin)) A f = W.constAct (f smin) := by
          funext b; rw [W.splice_pos _ _ _ (hAall b)]
        rw [hsp] at h
        exact qLe_trans h (qAdd_mono (hmin_le false) (hmin_le true))
      · intro hall
        have h := hall smax hsmax
        have hsp : W.splice (W.constAct (f smax)) A f = W.constAct (f smax) := by
          funext b; rw [W.splice_pos _ _ _ (hAall b)]
        rw [hsp] at h
        exact qLe_trans (qAdd_mono (hmax_ge false) (hmax_ge true)) h
    · -- `A = {s1}`, so `splice (const (f s1)) A f = f`!
      have hsp : W.splice (W.constAct (f s1)) A f = f := by
        funext b; by_cases hb : A b
        · have heq : b = s1 := by cases s1 <;> cases b <;> first | rfl | exact False.elim (hother hb)
          rw [W.splice_pos _ _ _ hb, heq]; rfl
        · rw [W.splice_neg _ _ _ hb]
      exact ⟨fun hall => by have h := hall s1 hs1; rw [hsp] at h; exact h,
             fun hall => by have h := hall s1 hs1; rw [hsp] at h; exact h⟩
  -- P4: On `Bool`, `ePref R A B ↔ card A ≥ card B`!
  have h4 : W.P4_CumDom R := by
    intro f g _ _ hcum
    -- helper: `ePref R A B → (if A false then 1 else 0) + (if A true then 1 else 0) ≥ same for B`
    let cardB : (Bool → Prop) → Nat := fun A =>
      (@ite Nat (A false) (Classical.propDecidable _) 1 0) + (@ite Nat (A true) (Classical.propDecidable _) 1 0)
    have hcard : ∀ A B : Bool → Prop, W.ePref R A B → cardB B ≤ cardB A := by
      intro A B ⟨α, β, hαβ, hbet⟩
      have hlt : qLt β.val α.val := (qLt_iff_not_qLe _ _).2 (fun h => hαβ.2 ((hconst_le β α).2 h))
      -- Compare `V (α A β) ≥ V (α B β)` by cases on `A false, A true, B false, B true`!
      dsimp only [cardB]
      change qLe (qAdd _ _) (qAdd _ _) at hbet
      by_cases a0 : A false <;> by_cases a1 : A true <;> by_cases b0 : B false <;> by_cases b1 : B true
      all_goals
        (try rw [W.splice_pos _ _ _ a0] at hbet);
        (try rw [W.splice_neg _ _ _ a0] at hbet);
        (try rw [W.splice_pos _ _ _ a1] at hbet);
        (try rw [W.splice_neg _ _ _ a1] at hbet);
        (try rw [W.splice_pos _ _ _ b0] at hbet);
        (try rw [W.splice_neg _ _ _ b0] at hbet);
        (try rw [W.splice_pos _ _ _ b1] at hbet);
        (try rw [W.splice_neg _ _ _ b1] at hbet);
        (try rw [if_pos a0]); (try rw [if_neg a0]);
        (try rw [if_pos a1]); (try rw [if_neg a1]);
        (try rw [if_pos b0]); (try rw [if_neg b0]);
        (try rw [if_pos b1]); (try rw [if_neg b1]);
        first
        | omega
        | (exfalso; exact (qLt_iff_not_qLe _ _).1 (qAdd_strict_left hlt (qLe_of_qLt hlt)) hbet)
        | (exfalso; exact (qLt_iff_not_qLe _ _).1 (qAdd_strict_left hlt (qLe_refl _)) hbet)
        | (exfalso; exact (qLt_iff_not_qLe _ _).1 (qAdd_strict_right (qLe_refl _) hlt) hbet)
        | (exfalso; exact (qLt_iff_not_qLe _ _).1
            (qLt_of_le_of_lt (qLe_of_qEq (qAdd_comm _ _)) (qAdd_strict_left hlt (qLe_refl _))) hbet)
        | (exfalso; exact (qLt_iff_not_qLe _ _).1
            (qLt_of_lt_of_le (qAdd_strict_left hlt (qLe_refl _)) (qLe_of_qEq (qAdd_comm _ _))) hbet)
    -- Now use `sortQ` on the 2-element lists `[f false, f true]` and `[g false, g true]`!
    have hdom : ∀ t : Q, countGeQ t [(g false).val, (g true).val] ≤ countGeQ t [(f false).val, (f true).val] := by
      intro t
      let E : QUnit → Prop := fun q => qLe t q.val
      have hE : W.IsCumSet R E := fun α β hα hβα => qLe_trans hα ((hconst_le β α).1 hβα)
      have hc := hcard _ _ (hcum E hE)
      dsimp only [cardB, E] at hc
      simp only [countGeQ]
      by_cases hf0 : qLe t (f false).val <;> by_cases hf1 : qLe t (f true).val <;>
      by_cases hg0 : qLe t (g false).val <;> by_cases hg1 : qLe t (g true).val
      all_goals
        (try rw [if_pos hf0] at hc ⊢); (try rw [if_neg hf0] at hc ⊢);
        (try rw [if_pos hf1] at hc ⊢); (try rw [if_neg hf1] at hc ⊢);
        (try rw [if_pos hg0] at hc ⊢); (try rw [if_neg hg0] at hc ⊢);
        (try rw [if_pos hg1] at hc ⊢); (try rw [if_neg hg1] at hc ⊢);
        omega
    have hsum := list_fsd_sum_mono (xs := [(f false).val, (f true).val]) (ys := [(g false).val, (g true).val])
      rfl hdom id (fun _ _ h => h)
    simp only [List.map, id, listSumQ] at hsum
    exact qLe_trans (qLe_of_qEq (qEq_symm (qAdd_congr (qEq_refl _) (qAdd_zero_right _))))
      (qLe_trans hsum (qLe_of_qEq (qAdd_congr (qEq_refl _) (qAdd_zero_right _))))
  have h3 : W.P3_Full R := W.P3_redundant_in_SW92 h1 hmeas h2 h4 h53 h7
  have hnot6 : ¬ W.P6_Fineness R := by
    intro h6
    have hfg : W.strict R (W.constAct quOne) (W.constAct quThreeQuarters) :=
      ⟨(hconst_le quOne quThreeQuarters).2 (by decide),
       fun h => absurd ((hconst_le quThreeQuarters quOne).1 h) (by decide)⟩
    let ⟨m, P, hP, hPstr⟩ := (h6 quZero (W.constAct quOne) (W.constAct quThreeQuarters) trivial trivial).1 hfg
    let ⟨j, hj⟩ := hP.2.1 false
    have hst := (hPstr j).1
    change qLe (V (W.constAct quThreeQuarters)) (V (W.splice (W.constAct quZero) (P j) (W.constAct quOne))) at hst
    have hle1 : qLe (V (W.splice (W.constAct quZero) (P j) (W.constAct quOne))) (qAdd qZero qOne) := by
      dsimp only [V]; rw [W.splice_pos _ _ _ hj]
      apply qAdd_mono (qLe_refl qZero)
      by_cases h1' : P j true
      · rw [W.splice_pos _ _ _ h1']; exact by decide
      · rw [W.splice_neg _ _ _ h1']; exact qLe_refl qOne
    have hbad := qLe_trans hst hle1
    exact absurd hbad (by decide)
  exact ⟨W, R, h1, hmeas, h2, h3, h4, h53, h7, hnot6⟩

/-- **Stage 3 — Countermodel 7 (Strictness of `P7w ⊂ P7` AND Failure of `P5w ⟹ P5` under `P7w`)**:
    On `SW_TrivialUA Bool false Bool`, `V(f) = 0` for constant acts and `V(f) = 1` for non-constant acts
    satisfies `P1, P2, P4, P6, P5w, P7w` while violating BOTH `P5` and `P7`! -/
theorem countermodel_P7w_strictly_weaker_and_P5w_boundary :
    ∃ (W : SWSpace) (R : W.Pref),
      W.P1_WeakOrder R ∧ W.P2_UnambigSTP R ∧ W.P4_CumDom R ∧ W.P6_Fineness R ∧
      W.P5w_ActNontriv R ∧ W.P7w_StrictGSW R ∧ ¬ W.P5_Nontriv R ∧ ¬ W.P7_GSW R := by
  let W := SW_TrivialUA Bool false Bool
  let V : (Bool → Bool) → Nat := fun f => if f false = f true then 0 else 1
  let R : W.Pref := fun f g => V g ≤ V f
  have h1 : W.P1_WeakOrder R := ⟨fun f g _ _ => by dsimp only [R]; omega, fun _ _ _ _ _ _ h12 h23 => by omega⟩
  have hVconst : ∀ c : Bool, V (W.constAct c) = 0 := fun c => by
    change (if c = c then 0 else 1) = 0; rw [if_pos rfl]
  have hVua : ∀ f : Bool → Bool, W.isUAAct f → V f = 0 := fun f ⟨c, hc⟩ => by
    dsimp only [V]; rw [hc false, hc true, if_pos rfl]
  have h2 : W.P2_UnambigSTP R := by
    intro A f g h h' h1' h2' h3' h4'
    change V _ ≤ V _ ↔ V _ ≤ V _
    rw [hVua _ h1', hVua _ h2', hVua _ h3', hVua _ h4']
  have hnot5 : ¬ W.P5_Nontriv R := fun ⟨α, β, _, hnb⟩ => hnb (by change V _ ≤ V _; rw [hVconst α, hVconst β]; exact Nat.le_refl 0)
  have h4 : W.P4_CumDom R := by
    intro f g _ _ hcum
    let ⟨α, β, hαβ, _⟩ := hcum (fun _ => False) (fun _ _ h _ => h)
    exact False.elim (hnot5 ⟨α, β, hαβ⟩)
  have hV01 : ∀ f : Bool → Bool, V f = 0 ∨ V f = 1 := fun f => by
    dsimp only [V]; by_cases h : f false = f true
    · left; rw [if_pos h]
    · right; rw [if_neg h]
  have h6 : W.P6_Fineness R := by
    intro α f g hf _
    have hVf : V f = 0 := hVua f hf
    constructor
    · intro hfg; exfalso; have h1' := hfg.2; change ¬ (V f ≤ V g) at h1'; rw [hVf] at h1'; omega
    · intro hgf
      let P : Fin 1 → Bool → Prop := fun _ _ => True
      refine ⟨1, P, ⟨fun _ => Or.inr (fun _ => trivial), fun _ => ⟨⟨0, Nat.zero_lt_one⟩, trivial⟩,
        fun j k _ _ _ => Fin.ext (by have := j.isLt; have := k.isLt; omega)⟩, fun j => ?_⟩
      have hsp : W.splice (W.constAct α) (P j) f = W.constAct α := W.splice_eq_left
      rw [hsp]
      have hVg : V g = 1 := by
        have hlt := hgf.2; change ¬ (V g ≤ V f) at hlt; rw [hVf] at hlt
        cases hV01 g with | inl h0 => rw [h0] at hlt; omega | inr h1 => exact h1
      constructor
      · change V (W.constAct α) ≤ V g; rw [hVconst α, hVg]; omega
      · change ¬ (V g ≤ V (W.constAct α)); rw [hVconst α, hVg]; omega
  have h5w : W.P5w_ActNontriv R := by
    refine ⟨id, W.constAct false, trivial, trivial, ?_, ?_⟩
    · change V (W.constAct false) ≤ V id; dsimp only [V, id, SWSpace.constAct]; decide
    · change ¬ (V id ≤ V (W.constAct false)); dsimp only [V, id, SWSpace.constAct]; decide
  have h7w : W.P7w_StrictGSW R := by
    intro f g A _ _ _ ⟨s0, hs0⟩ _
    constructor
    · intro hall
      have hst := hall s0 hs0
      have hVg : V g = 0 := by
        have hnot := hst.2; change ¬ (V _ ≤ V g) at hnot
        cases hV01 g with
        | inl h0 => exact h0
        | inr h1 => rw [h1] at hnot; cases hV01 (W.splice (W.constAct (f s0)) A f) with
          | inl h0' => rw [h0'] at hnot; omega | inr h1' => rw [h1'] at hnot; omega
      have hVf : V f = 1 := by
        apply Classical.byContradiction; intro hne
        have hVf0 : V f = 0 := match hV01 f with | Or.inl h => h | Or.inr h => False.elim (hne h)
        have hfc : f false = f true := by
          apply Classical.byContradiction; intro hneq
          dsimp only [V] at hVf0; rw [if_neg hneq] at hVf0; omega
        have hsp : W.splice (W.constAct (f s0)) A f = W.constAct (f s0) := by
          funext b; by_cases ha : A b
          · rw [W.splice_pos _ _ _ ha]
          · rw [W.splice_neg _ _ _ ha]; cases s0 <;> cases b <;> first | rfl | exact hfc | exact hfc.symm
        have hnot := hst.2; rw [hsp] at hnot; change ¬ (V (W.constAct (f s0)) ≤ V g) at hnot
        rw [hVconst (f s0), hVg] at hnot; exact hnot (Nat.le_refl 0)
      change V g ≤ V f; rw [hVg, hVf]; omega
    · intro hall
      have hst := hall s0 hs0
      have hVg : V g = 1 := by
        have hnot := hst.2; change ¬ (V g ≤ V _) at hnot
        cases hV01 g with
        | inl h0 => rw [h0] at hnot; omega
        | inr h1 => exact h1
      change V f ≤ V g; rw [hVg]; cases hV01 f with | inl h0 => omega | inr h1 => omega
  have hnot7 : ¬ W.P7_GSW R := by
    intro h7
    have h := (h7 id (W.constAct false) (fun _ => True) trivial trivial trivial ⟨false, trivial⟩
      (fun _ _ _ _ _ _ _ => trivial)).2 (fun s _ => by
        rw [W.splice_eq_left]; change V (W.constAct (id s)) ≤ V (W.constAct false)
        rw [hVconst, hVconst]; exact Nat.le_refl 0)
    change (if false = true then 0 else 1) ≤ (if false = false then 0 else 1) at h
    have h' : (1 : Nat) ≤ 0 := h; omega
  exact ⟨W, R, h1, h2, h4, h6, h5w, h7w, hnot5, hnot7⟩

/-- **Stage 3 — Countermodel 8 (`P5w` with 3 strictly ordered acts does NOT imply `P5_ThreeConseq`)**. -/
theorem countermodel_P5w_three_acts_not_P5_three_conseq :
    ∃ (W : SWSpace) (R : W.Pref),
      W.P1_WeakOrder R ∧ W.P2_UnambigSTP R ∧ W.P5_Nontriv R ∧
      (∃ f₁ f₂ f₃, W.isAct f₁ ∧ W.isAct f₂ ∧ W.isAct f₃ ∧ W.strict R f₁ f₂ ∧ W.strict R f₂ f₃) ∧
      ¬ W.P5_ThreeConseq R := by
  let W := SW_Discrete Bool false Bool
  let V : (Bool → Bool) → Nat := fun f => (if f false then 1 else 0) + (if f true then 1 else 0)
  let R : W.Pref := fun f g => V g ≤ V f
  refine ⟨W, R, ⟨fun f g _ _ => by dsimp only [R]; omega, fun _ _ _ _ _ _ h12 h23 => by omega⟩, ?_, ?_, ?_, ?_⟩
  · intro A f g h h' _ _ _ _
    dsimp only [R, V]; unfold SWSpace.splice spliceFn
    by_cases h0 : A false <;> by_cases h1 : A true <;> simp only [h0, h1, ite_true, ite_false] <;> omega
  · exact ⟨true, false, by change V _ ≤ V _; dsimp only [V, SWSpace.constAct]; decide,
           by change ¬ (V _ ≤ V _); dsimp only [V, SWSpace.constAct]; decide⟩
  · refine ⟨W.constAct true, id, W.constAct false, trivial, trivial, trivial, ?_, ?_⟩
    · exact ⟨by change V _ ≤ V _; dsimp only [V, id, SWSpace.constAct]; decide,
             by change ¬ (V _ ≤ V _); dsimp only [V, id, SWSpace.constAct]; decide⟩
    · exact ⟨by change V _ ≤ V _; dsimp only [V, id, SWSpace.constAct]; decide,
             by change ¬ (V _ ≤ V _); dsimp only [V, id, SWSpace.constAct]; decide⟩
  · intro ⟨α, β, γ, h1, h2⟩
    cases α <;> cases β <;> cases γ <;>
      first | exact h1.2 (Nat.le_refl _) | exact h2.2 (Nat.le_refl _)
            | exact absurd h1.1 (by dsimp only [R, V, SWSpace.constAct]; decide)
            | exact absurd h2.1 (by dsimp only [R, V, SWSpace.constAct]; decide)

/-- **Stage 3 — Countermodel 9 (Structural Duality with Hartmann 2020: Transitivity Is Necessary for P3)**:
    A complete, non-transitive preference relation on `Fin 3 → Fin 3` satisfies
    `P1_Complete, P2, P4, P5_ThreeConseq, P7` while violating BOTH `P1_Trans` and `P3a`! -/
def ntU (f : Fin 3 → Fin 3) : Nat := 4 * (f 0).val + (f 1).val + 4 * (f 2).val

def ntEq3 (f : Fin 3 → Fin 3) (a b c : Nat) : Bool :=
  (f 0).val == a && (f 1).val == b && (f 2).val == c

def ntBad (f g : Fin 3 → Fin 3) : Bool :=
  (ntEq3 f 2 2 0 && ntEq3 g 2 0 0) ||
  (ntEq3 f 1 1 0 && ntEq3 g 1 0 0) ||
  (ntEq3 f 2 2 1 && ntEq3 g 2 1 1)

def ntBoost (f g : Fin 3 → Fin 3) : Bool :=
  (ntEq3 f 2 0 0 && ntEq3 g 2 2 0) ||
  (ntEq3 f 1 0 0 && ntEq3 g 1 1 0) ||
  (ntEq3 f 2 1 1 && ntEq3 g 2 2 1) ||
  (ntEq3 f 2 0 0 && ntEq3 g 2 1 0) ||
  (ntEq3 f 2 1 0 && ntEq3 g 2 2 0)

def ntPrefB (f g : Fin 3 → Fin 3) : Bool :=
  (decide (ntU g ≤ ntU f) && !ntBad f g) || ntBoost f g

def ntToAct (n : Fin 27) : Fin 3 → Fin 3 := fun i =>
  match i.val with
  | 0 => ⟨n.val / 9, by have := n.isLt; omega⟩
  | 1 => ⟨(n.val / 3) % 3, by omega⟩
  | _ => ⟨n.val % 3, by omega⟩

def ntFromAct (f : Fin 3 → Fin 3) : Fin 27 :=
  ⟨(f 0).val * 9 + (f 1).val * 3 + (f 2).val, by
    have h0 := (f 0).isLt; have h1 := (f 1).isLt; have h2 := (f 2).isLt; omega⟩

def ntToSub (m : Fin 8) : Fin 3 → Bool := fun i =>
  match i.val with
  | 0 => (m.val % 2) == 1
  | 1 => ((m.val / 2) % 2) == 1
  | _ => (m.val / 4) == 1

def ntSpB (f : Fin 3 → Fin 3) (m : Fin 8) (g : Fin 3 → Fin 3) : Fin 3 → Fin 3 :=
  fun i => if ntToSub m i then f i else g i

def ntEPrefB (m1 m2 : Fin 8) : Bool :=
  (ntPrefB (ntSpB (fun _ => 2) m1 (fun _ => 0)) (ntSpB (fun _ => 2) m2 (fun _ => 0))) ||
  (ntPrefB (ntSpB (fun _ => 2) m1 (fun _ => 1)) (ntSpB (fun _ => 2) m2 (fun _ => 1))) ||
  (ntPrefB (ntSpB (fun _ => 1) m1 (fun _ => 0)) (ntSpB (fun _ => 1) m2 (fun _ => 0)))

def ntSubGe (f : Fin 3 → Fin 3) (t : Nat) : Fin 8 :=
  ⟨(if t ≤ (f 0).val then 1 else 0) + (if t ≤ (f 1).val then 2 else 0) + (if t ≤ (f 2).val then 4 else 0),
   by split <;> split <;> split <;> omega⟩

def ntAll3 : List (Fin 3) := [0, 1, 2]

def ntIsConvB (f : Fin 3 → Fin 3) (m : Fin 8) : Bool :=
  ntAll3.all fun s =>
    ntAll3.all fun s' =>
      ntAll3.all fun s'' =>
        !(ntToSub m s && ntToSub m s'' && decide ((f s').val ≤ (f s).val) && decide ((f s'').val ≤ (f s').val)) ||
        ntToSub m s'

def ntIsNeB (m : Fin 8) : Bool := m.val != 0

def ntP7iOk (f g : Fin 3 → Fin 3) (m : Fin 8) : Bool :=
  !(ntIsNeB m && ntIsConvB f m &&
    ntAll3.all (fun s => !ntToSub m s || ntPrefB (ntSpB (fun _ => f s) m f) g)) ||
  ntPrefB f g

def ntP7iiOk (f g : Fin 3 → Fin 3) (m : Fin 8) : Bool :=
  !(ntIsNeB m && ntIsConvB f m &&
    ntAll3.all (fun s => !ntToSub m s || ntPrefB g (ntSpB (fun _ => f s) m f))) ||
  ntPrefB g f

theorem nt_comp_fin : ∀ x y : Fin 27, ntPrefB (ntToAct x) (ntToAct y) = true ∨ ntPrefB (ntToAct y) (ntToAct x) = true := by
  decide

theorem nt_refl_fin : ∀ x : Fin 27, ntPrefB (ntToAct x) (ntToAct x) = true := by
  decide

theorem nt_P4_fin : ∀ x y : Fin 27,
    (ntEPrefB (ntSubGe (ntToAct x) 2) (ntSubGe (ntToAct y) 2) &&
     ntEPrefB (ntSubGe (ntToAct x) 1) (ntSubGe (ntToAct y) 1)) = true →
    ntPrefB (ntToAct x) (ntToAct y) = true := by
  decide

theorem nt_P7_fin : ∀ (x y : Fin 27) (m : Fin 8),
    ntP7iOk (ntToAct x) (ntToAct y) m = true ∧ ntP7iiOk (ntToAct x) (ntToAct y) m = true := by
  decide

theorem nt_cPref_iff : ∀ a b : Fin 3, ntPrefB (fun _ => a) (fun _ => b) = true ↔ b.val ≤ a.val := by
  decide

theorem nt_notTrans_witness :
    ntPrefB (ntToAct 24) (ntToAct 21) = true ∧
    ntPrefB (ntToAct 21) (ntToAct 18) = true ∧
    ¬ (ntPrefB (ntToAct 24) (ntToAct 18) = true) := by
  decide

theorem countermodel_drop_P1_Trans_breaks_P3 :
    ∃ (W : SWSpace) (R : W.Pref),
      W.P1_Complete R ∧ W.P2_UnambigSTP R ∧ W.P4_CumDom R ∧
      W.P5_ThreeConseq R ∧ W.P7_GSW R ∧ ¬ W.P1_Trans R ∧ ¬ W.P3a_WeakMono R := by
  let W := SW_TrivialUA (Fin 3) 0 (Fin 3)
  let R : W.Pref := fun f g => ntPrefB f g = true
  have hact_inv : ∀ f : Fin 3 → Fin 3, ntToAct (ntFromAct f) = f := by
    intro f; funext i
    have h1 := (f 1).isLt; have h2 := (f 2).isLt
    match i with
    | ⟨0, _⟩ => apply Fin.ext; change ((f 0).val * 9 + (f 1).val * 3 + (f 2).val) / 9 = (f 0).val; omega
    | ⟨1, _⟩ => apply Fin.ext; change (((f 0).val * 9 + (f 1).val * 3 + (f 2).val) / 3) % 3 = (f 1).val; omega
    | ⟨2, _⟩ => apply Fin.ext; change ((f 0).val * 9 + (f 1).val * 3 + (f 2).val) % 3 = (f 2).val; omega
  let fromSub (A : Fin 3 → Prop) : Fin 8 :=
    ⟨(@ite Nat (A 0) (Classical.propDecidable _) 1 0) +
     (@ite Nat (A 1) (Classical.propDecidable _) 2 0) +
     (@ite Nat (A 2) (Classical.propDecidable _) 4 0), by split <;> split <;> split <;> omega⟩
  have hsub_inv : ∀ (A : Fin 3 → Prop) (i : Fin 3), ntToSub (fromSub A) i = true ↔ A i := by
    intro A i
    match i with
    | ⟨0, _⟩ =>
      unfold ntToSub; dsimp only [fromSub]
      by_cases h0 : A 0 <;> by_cases h1 : A 1 <;> by_cases h2 : A 2
      all_goals
        (try rw [if_pos h0]); (try rw [if_neg h0]);
        (try rw [if_pos h1]); (try rw [if_neg h1]);
        (try rw [if_pos h2]); (try rw [if_neg h2]);
        simp [h0]
    | ⟨1, _⟩ =>
      unfold ntToSub; dsimp only [fromSub]
      by_cases h0 : A 0 <;> by_cases h1 : A 1 <;> by_cases h2 : A 2
      all_goals
        (try rw [if_pos h0]); (try rw [if_neg h0]);
        (try rw [if_pos h1]); (try rw [if_neg h1]);
        (try rw [if_pos h2]); (try rw [if_neg h2]);
        simp [h1]
    | ⟨2, _⟩ =>
      unfold ntToSub; dsimp only [fromSub]
      by_cases h0 : A 0 <;> by_cases h1 : A 1 <;> by_cases h2 : A 2
      all_goals
        (try rw [if_pos h0]); (try rw [if_neg h0]);
        (try rw [if_pos h1]); (try rw [if_neg h1]);
        (try rw [if_pos h2]); (try rw [if_neg h2]);
        simp [h2]
  have hsp_eq : ∀ f g A, W.splice f A g = ntSpB f (fromSub A) g := by
    intro f g A; funext i; unfold ntSpB
    by_cases ha : A i
    · rw [W.splice_pos _ _ _ ha, if_pos ((hsub_inv A i).2 ha)]
    · rw [W.splice_neg _ _ _ ha, if_neg (fun ht => ha ((hsub_inv A i).1 ht))]
  have hcomp : W.P1_Complete R := fun f g _ _ => by
    have h := nt_comp_fin (ntFromAct f) (ntFromAct g)
    rw [hact_inv f, hact_inv g] at h; exact h
  have h2 : W.P2_UnambigSTP R := by
    intro A f g h h' ⟨c1, hc1⟩ ⟨c2, hc2⟩ ⟨c3, hc3⟩ ⟨c4, hc4⟩
    by_cases hAne : ∃ s, A s
    · let ⟨s, hs⟩ := hAne
      have e1 : W.splice f A h = W.constAct (f s) := funext (fun t => by
        rw [hc1 t, ← hc1 s, W.splice_pos _ _ _ hs]; rfl)
      have e2 : W.splice g A h = W.constAct (g s) := funext (fun t => by
        rw [hc2 t, ← hc2 s, W.splice_pos _ _ _ hs]; rfl)
      have e3 : W.splice f A h' = W.constAct (f s) := funext (fun t => by
        rw [hc3 t, ← hc3 s, W.splice_pos _ _ _ hs]; rfl)
      have e4 : W.splice g A h' = W.constAct (g s) := funext (fun t => by
        rw [hc4 t, ← hc4 s, W.splice_pos _ _ _ hs]; rfl)
      rw [e1, e2, e3, e4]
    · have h0 : ∀ t, ¬ A t := fun t ht => hAne ⟨t, ht⟩
      have e1 : W.splice f A h = W.splice g A h := funext (fun t => by rw [W.splice_neg _ _ _ (h0 t), W.splice_neg _ _ _ (h0 t)])
      have e2 : W.splice f A h' = W.splice g A h' := funext (fun t => by rw [W.splice_neg _ _ _ (h0 t), W.splice_neg _ _ _ (h0 t)])
      rw [e1, e2]
      have r1 := nt_refl_fin (ntFromAct (W.splice g A h)); rw [hact_inv] at r1
      have r2 := nt_refl_fin (ntFromAct (W.splice g A h')); rw [hact_inv] at r2
      exact ⟨fun _ => r2, fun _ => r1⟩
  have h53 : W.P5_ThreeConseq R :=
    ⟨(2 : Fin 3), (1 : Fin 3), (0 : Fin 3),
     ⟨(nt_cPref_iff 2 1).2 (by decide), fun h => absurd ((nt_cPref_iff 1 2).1 h) (by decide)⟩,
     ⟨(nt_cPref_iff 1 0).2 (by decide), fun h => absurd ((nt_cPref_iff 0 1).1 h) (by decide)⟩⟩
  have h4 : W.P4_CumDom R := by
    intro f g _ _ hcum
    have hev : ∀ (t : Nat), W.ePref R (fun s => t ≤ (f s).val) (fun s => t ≤ (g s).val) →
        ntEPrefB (ntSubGe f t) (ntSubGe g t) = true := by
      intro t ⟨α, β, hαβ, hbet⟩
      have hm1 : fromSub (fun s => t ≤ (f s).val) = ntSubGe f t := by
        apply Fin.ext; dsimp only [fromSub]; unfold ntSubGe; dsimp only []
        by_cases c0 : t ≤ (f (0 : Fin 3)).val <;> by_cases c1 : t ≤ (f (1 : Fin 3)).val <;> by_cases c2 : t ≤ (f (2 : Fin 3)).val
        all_goals
          (try simp only [if_pos c0]); (try simp only [if_neg c0]);
          (try simp only [if_pos c1]); (try simp only [if_neg c1]);
          (try simp only [if_pos c2]); (try simp only [if_neg c2])
      have hm2 : fromSub (fun s => t ≤ (g s).val) = ntSubGe g t := by
        apply Fin.ext; dsimp only [fromSub]; unfold ntSubGe; dsimp only []
        by_cases c0 : t ≤ (g (0 : Fin 3)).val <;> by_cases c1 : t ≤ (g (1 : Fin 3)).val <;> by_cases c2 : t ≤ (g (2 : Fin 3)).val
        all_goals
          (try simp only [if_pos c0]); (try simp only [if_neg c0]);
          (try simp only [if_pos c1]); (try simp only [if_neg c1]);
          (try simp only [if_pos c2]); (try simp only [if_neg c2])
      rw [hsp_eq, hsp_eq, hm1, hm2] at hbet
      have hlt : β.val < α.val := by
        have h2 : ¬ (α.val ≤ β.val) := fun h => hαβ.2 ((nt_cPref_iff β α).2 h)
        omega
      have hα_lt := α.isLt; have hβ_lt := β.isLt
      by_cases ha2 : α.val = 2
      · have eα : α = (2 : Fin 3) := Fin.ext ha2
        by_cases hb0 : β.val = 0
        · have eβ : β = (0 : Fin 3) := Fin.ext hb0
          rw [eα, eβ] at hbet
          have hb' : ntPrefB (ntSpB (fun _ => 2) (ntSubGe f t) (fun _ => 0))
                             (ntSpB (fun _ => 2) (ntSubGe g t) (fun _ => 0)) = true := hbet
          unfold ntEPrefB; simp [hb']
        · have eβ : β = (1 : Fin 3) := Fin.ext (by omega)
          rw [eα, eβ] at hbet
          have hb' : ntPrefB (ntSpB (fun _ => 2) (ntSubGe f t) (fun _ => 1))
                             (ntSpB (fun _ => 2) (ntSubGe g t) (fun _ => 1)) = true := hbet
          unfold ntEPrefB; simp [hb']
      · have eα : α = (1 : Fin 3) := Fin.ext (by omega)
        have eβ : β = (0 : Fin 3) := Fin.ext (by omega)
        rw [eα, eβ] at hbet
        have hb' : ntPrefB (ntSpB (fun _ => 1) (ntSubGe f t) (fun _ => 0))
                           (ntSpB (fun _ => 1) (ntSubGe g t) (fun _ => 0)) = true := hbet
        unfold ntEPrefB; simp [hb']
    have hE2 : W.IsCumSet R (fun c : Fin 3 => 2 ≤ c.val) := fun α β hα hβα => by
      have := (nt_cPref_iff β α).1 hβα; omega
    have hE1 : W.IsCumSet R (fun c : Fin 3 => 1 ≤ c.val) := fun α β hα hβα => by
      have := (nt_cPref_iff β α).1 hβα; omega
    have hb2 := hev 2 (hcum _ hE2)
    have hb1 := hev 1 (hcum _ hE1)
    have h := nt_P4_fin (ntFromAct f) (ntFromAct g)
    rw [hact_inv f, hact_inv g] at h
    exact h (by rw [hb2, hb1]; rfl)
  have h7 : W.P7_GSW R := by
    intro f g A _ _ _ ⟨s0, hs0⟩ hconv
    let m := fromSub A
    have hne : ntIsNeB m = true := by
      unfold ntIsNeB; dsimp only [m, fromSub]
      by_cases h0 : A (0 : Fin 3) <;> by_cases h1 : A (1 : Fin 3) <;> by_cases h2 : A (2 : Fin 3)
      all_goals
        (try rw [if_pos h0]); (try rw [if_neg h0]);
        (try rw [if_pos h1]); (try rw [if_neg h1]);
        (try rw [if_pos h2]); (try rw [if_neg h2]);
        first | decide | (exfalso; match s0 with | ⟨0, _⟩ => exact h0 hs0 | ⟨1, _⟩ => exact h1 hs0 | ⟨2, _⟩ => exact h2 hs0)
    have hconvB : ntIsConvB f m = true := by
      unfold ntIsConvB
      rw [List.all_eq_true]; intro s _
      rw [List.all_eq_true]; intro s' _
      rw [List.all_eq_true]; intro s'' _
      by_cases h1 : ntToSub m s = true ∧ ntToSub m s'' = true ∧ (f s').val ≤ (f s).val ∧ (f s'').val ≤ (f s').val
      · have hs' : A s' := hconv s s' s'' ((hsub_inv A s).1 h1.1) ((hsub_inv A s'').1 h1.2.1)
          ((nt_cPref_iff (f s) (f s')).2 h1.2.2.1) ((nt_cPref_iff (f s') (f s'')).2 h1.2.2.2)
        have hm' : ntToSub m s' = true := (hsub_inv A s').2 hs'
        rw [hm']; simp
      · cases hts : ntToSub m s <;> cases hts'' : ntToSub m s'' <;>
        by_cases hl1 : (f s').val ≤ (f s).val <;> by_cases hl2 : (f s'').val ≤ (f s').val <;>
        simp [hts, hts'', hl1, hl2]
        exact False.elim (h1 ⟨hts, hts'', hl1, hl2⟩)
    have hfin := nt_P7_fin (ntFromAct f) (ntFromAct g) m
    rw [hact_inv f, hact_inv g] at hfin
    constructor
    · intro hall
      have hprem : ntAll3.all (fun s => !ntToSub m s || ntPrefB (ntSpB (fun _ => f s) m f) g) = true := by
        rw [List.all_eq_true]; intro s _
        cases hts : ntToSub m s
        · rfl
        · have hsA : A s := (hsub_inv A s).1 hts
          have h := hall s hsA
          rw [hsp_eq] at h
          have h' : ntPrefB (ntSpB (fun _ => f s) m f) g = true := h
          simp [h']
      have h1 := hfin.1; unfold ntP7iOk at h1
      rw [hne, hconvB, hprem] at h1; simpa using h1
    · intro hall
      have hprem : ntAll3.all (fun s => !ntToSub m s || ntPrefB g (ntSpB (fun _ => f s) m f)) = true := by
        rw [List.all_eq_true]; intro s _
        cases hts : ntToSub m s
        · rfl
        · have hsA : A s := (hsub_inv A s).1 hts
          have h := hall s hsA
          rw [hsp_eq] at h
          have h' : ntPrefB g (ntSpB (fun _ => f s) m f) = true := h
          simp [h']
      have h2' := hfin.2; unfold ntP7iiOk at h2'
      rw [hne, hconvB, hprem] at h2'; simpa using h2'
  have hnotTrans : ¬ W.P1_Trans R := fun htr =>
    nt_notTrans_witness.2.2 (htr (ntToAct 24) (ntToAct 21) (ntToAct 18) trivial trivial trivial
      nt_notTrans_witness.1 nt_notTrans_witness.2.1)
  have hnot3a : ¬ W.P3a_WeakMono R := by
    intro h3a
    let A : Fin 3 → Prop := fun i => i = (1 : Fin 3)
    have hc20 : W.cPref R (2 : Fin 3) (0 : Fin 3) := (nt_cPref_iff 2 0).2 (by decide)
    have hres := h3a A (ntToAct 18) (2 : Fin 3) (0 : Fin 3) trivial trivial hc20
    have e1 : W.splice (W.constAct (2 : Fin 3)) A (ntToAct 18) = ntToAct 24 := by
      funext i; match i with
      | ⟨0, _⟩ => rw [W.splice_neg _ _ _ (show ¬ A ⟨0, by omega⟩ from by decide)]; rfl
      | ⟨1, _⟩ => rw [W.splice_pos _ _ _ (show A ⟨1, by omega⟩ from rfl)]; rfl
      | ⟨2, _⟩ => rw [W.splice_neg _ _ _ (show ¬ A ⟨2, by omega⟩ from by decide)]; rfl
    have e2 : W.splice (W.constAct (0 : Fin 3)) A (ntToAct 18) = ntToAct 18 := by
      funext i; match i with
      | ⟨0, _⟩ => rw [W.splice_neg _ _ _ (show ¬ A ⟨0, by omega⟩ from by decide)]
      | ⟨1, _⟩ => rw [W.splice_pos _ _ _ (show A ⟨1, by omega⟩ from rfl)]; rfl
      | ⟨2, _⟩ => rw [W.splice_neg _ _ _ (show ¬ A ⟨2, by omega⟩ from by decide)]
    rw [e1, e2] at hres; exact nt_notTrans_witness.2.2 hres
  exact ⟨W, R, hcomp, h2, h4, h53, h7, hnotTrans, hnot3a⟩

/-! ### Stage 2 — Countermodel 1 (`¬ P1_Complete`, keeps `P1_Trans, P2, P3, P4, P5_ThreeConseq, P6, P7`) -/

noncomputable def coinEval1 (f : CoinSpace → QUnit) : Q :=
  @dite Q (IsCylAct f) (Classical.propDecidable _)
    (fun h => cylAvg (fun ω => (f ω).val) (let ⟨k, hk⟩ := h; ⟨k, dep_comp Subtype.val hk⟩))
    (fun _ => qZero)

noncomputable def coinEval2 (f : CoinSpace → QUnit) : Q :=
  @dite Q (IsCylAct f) (Classical.propDecidable _)
    (fun h => cylAvg (fun ω => qMul (f ω).val (f ω).val)
      (let ⟨k, hk⟩ := h; ⟨k, dep_comp (fun x : QUnit => qMul x.val x.val) hk⟩))
    (fun _ => qZero)

theorem coinEval1_eq {f : CoinSpace → QUnit} {k : Nat} (hk : DependsOn k f) :
    qEq (coinEval1 f) (coinAvgQ k (fun ω => (f ω).val)) := by
  unfold coinEval1; rw [dif_pos ⟨k, hk⟩]
  exact cylAvg_eq_coinAvgQ _ (dep_comp Subtype.val hk)

theorem coinEval2_eq {f : CoinSpace → QUnit} {k : Nat} (hk : DependsOn k f) :
    qEq (coinEval2 f) (coinAvgQ k (fun ω => qMul (f ω).val (f ω).val)) := by
  unfold coinEval2; rw [dif_pos ⟨k, hk⟩]
  exact cylAvg_eq_coinAvgQ _ (dep_comp (fun x : QUnit => qMul x.val x.val) hk)

theorem qUnit_sq_bounds (x : QUnit) : qLe qZero (qMul x.val x.val) ∧ qLe (qMul x.val x.val) qOne := by
  have h1 := qMul_nonneg_mono (qLe_refl qZero) (qLe_refl qZero) x.property.1 x.property.1
  have hz : qEq (qMul qZero qZero) qZero := by decide
  have h2 := qMul_nonneg_mono x.property.1 x.property.1 x.property.2 x.property.2
  have ho : qEq (qMul qOne qOne) qOne := by decide
  exact ⟨qLe_trans (qLe_of_qEq (qEq_symm hz)) h1, qLe_trans h2 (qLe_of_qEq ho)⟩

/-- Helper: cross-sum cancellation for additive integrals on `SW_Coin`. -/
theorem coin_cross_sum_eq {C : Type} (u : C → Q) {A : CoinSpace → Prop} {f g h h' : CoinSpace → C}
    {k : Nat} :
    qEq (qAdd (coinAvgQ k (fun ω => u (spliceFn f A h ω)))
              (coinAvgQ k (fun ω => u (spliceFn g A h' ω))))
        (qAdd (coinAvgQ k (fun ω => u (spliceFn g A h ω)))
              (coinAvgQ k (fun ω => u (spliceFn f A h' ω)))) := by
  have hpt : ∀ ω, qEq (qAdd (u (spliceFn f A h ω)) (u (spliceFn g A h' ω)))
                      (qAdd (u (spliceFn g A h ω)) (u (spliceFn f A h' ω))) := by
    intro ω; unfold spliceFn; by_cases ha : A ω
    · simp only [if_pos ha]; exact qAdd_comm _ _
    · simp only [if_neg ha]; exact qEq_refl _
  have hL := coinAvgQ_add (k := k) (fun ω => u (spliceFn f A h ω)) (fun ω => u (spliceFn g A h' ω))
  have hR := coinAvgQ_add (k := k) (fun ω => u (spliceFn g A h ω)) (fun ω => u (spliceFn f A h' ω))
  have hm1 := coinAvgQ_mono (k := k) (fun ω => qLe_of_qEq (hpt ω))
  have hm2 := coinAvgQ_mono (k := k) (fun ω => qLe_of_qEq (hpt ω).symm)
  have heqM : qEq (coinAvgQ k (fun ω => qAdd (u (spliceFn f A h ω)) (u (spliceFn g A h' ω))))
                  (coinAvgQ k (fun ω => qAdd (u (spliceFn g A h ω)) (u (spliceFn f A h' ω)))) := by
    unfold qLe at hm1 hm2; unfold qEq; omega
  exact qEq_trans (qEq_symm hL) (qEq_trans heqM hR)

theorem qAdd_eq_iff_cross {a b c d : Q} (hcross : qEq (qAdd a d) (qAdd b c)) :
    (qEq a b ↔ qEq c d) ∧ (qLt b a ↔ qLt d c) := by
  have hle_iff : qLe b a ↔ qLe d c := by
    constructor
    · intro hle
      have s1 := qAdd_mono hle (qLe_refl c)
      have s2 := qLe_trans (qLe_of_qEq hcross) s1
      have s3 := qLe_trans (qLe_of_qEq (qAdd_comm d a)) (qLe_trans s2 (qLe_of_qEq (qAdd_comm a c)))
      exact qAdd_cancel_right.1 s3
    · intro hle
      have s1 := qAdd_mono (qLe_refl a) hle
      have s2 := qLe_trans (qLe_of_qEq (qEq_symm hcross)) s1
      exact qAdd_cancel_right.1 s2
  have hle_rev : qLe a b ↔ qLe c d := by
    have hcross' : qEq (qAdd b c) (qAdd a d) := qEq_symm hcross
    constructor
    · intro hle
      have s1 := qAdd_mono hle (qLe_refl d)
      have s2 := qLe_trans (qLe_of_qEq hcross') s1
      have s3 := qLe_trans (qLe_of_qEq (qAdd_comm c b)) (qLe_trans s2 (qLe_of_qEq (qAdd_comm b d)))
      exact qAdd_cancel_right.1 s3
    · intro hle
      have s1 := qAdd_mono (qLe_refl b) hle
      have s2 := qLe_trans (qLe_of_qEq (qEq_symm hcross')) s1
      exact qAdd_cancel_right.1 s2
  constructor
  · constructor
    · intro hab
      have l1 := hle_iff.1 (qLe_of_qEq hab.symm)
      have l2 := hle_rev.1 (qLe_of_qEq hab)
      unfold qLe at l1 l2; unfold qEq; omega
    · intro hcd
      have l1 := hle_iff.2 (qLe_of_qEq hcd.symm)
      have l2 := hle_rev.2 (qLe_of_qEq hcd)
      unfold qLe at l1 l2; unfold qEq; omega
  · rw [qLt_iff_not_qLe, qLt_iff_not_qLe, hle_rev]

/-- Repeated rational addition `n · x`, avoiding rational multiplication/subtraction expansion. -/
def repAdd : Nat → Q → Q
  | 0, _ => qZero
  | n + 1, x => qAdd x (repAdd n x)

theorem repAdd_add (m n : Nat) (x : Q) : qEq (repAdd (m + n) x) (qAdd (repAdd m x) (repAdd n x)) := by
  induction m with
  | zero =>
    rw [Nat.zero_add]; change qEq (repAdd n x) (qAdd qZero (repAdd n x))
    exact qEq_symm (qEq_trans (qAdd_comm qZero _) (qAdd_zero_right _))
  | succ m ih =>
    have hsucc : m + 1 + n = (m + n) + 1 := by omega
    rw [hsucc]; change qEq (qAdd x (repAdd (m + n) x)) (qAdd (qAdd x (repAdd m x)) (repAdd n x))
    exact qEq_trans (qAdd_congr (qEq_refl x) ih) (qEq_symm (qAdd_assoc x (repAdd m x) (repAdd n x)))

theorem repAdd_strict {a b : Q} (h : qLt a b) : ∀ d : Nat, qLt (repAdd (d + 1) a) (repAdd (d + 1) b)
  | 0 => by
    change qLt (qAdd a qZero) (qAdd b qZero)
    exact qLt_of_le_of_lt (qLe_of_qEq (qAdd_zero_right a)) (qLt_of_lt_of_le h (qLe_of_qEq (qEq_symm (qAdd_zero_right b))))
  | d + 1 => qAdd_strict_left h (qLe_of_qLt (repAdd_strict h d))

/-- Count of elements in a list satisfying a predicate `P`. -/
noncomputable def countPred {α : Type} (P : α → Prop) : List α → Nat
  | [] => 0
  | x :: xs => (@ite Nat (P x) (Classical.propDecidable _) 1 0) + countPred P xs

theorem countPred_le_len {α : Type} (P : α → Prop) : ∀ l : List α, countPred P l ≤ l.length
  | [] => Nat.le_refl 0
  | x :: xs => by
    unfold countPred; simp only [List.length_cons]
    have ih := countPred_le_len P xs; split <;> omega

theorem countPred_ge_eq_countGeQ (t : Q) (F : CoinSpace → Q) : ∀ l : List CoinSpace,
    countPred (fun ω => qLe t (F ω)) l = countGeQ t (l.map F)
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, countPred, countGeQ]
    rw [countPred_ge_eq_countGeQ t F xs]
    by_cases h : qLe t (F x)
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]

theorem listSumQ_bet_eq {α : Type} (P : α → Prop) (a b : Q) : ∀ l : List α,
    qEq (listSumQ (l.map (fun x => @ite Q (P x) (Classical.propDecidable _) a b)))
        (qAdd (repAdd (countPred P l) a) (repAdd (l.length - countPred P l) b))
  | [] => by simp only [List.map, listSumQ, countPred, List.length, repAdd]; exact qEq_symm (qAdd_zero_right qZero)
  | x :: xs => by
    simp only [List.map_cons, listSumQ, countPred, List.length_cons]
    have ih := listSumQ_bet_eq P a b xs
    have hle := countPred_le_len P xs
    by_cases hx : P x
    · rw [if_pos hx, if_pos hx]
      have h1 : 1 + countPred P xs = countPred P xs + 1 := by omega
      have h2 : xs.length + 1 - (1 + countPred P xs) = xs.length - countPred P xs := by omega
      rw [h2, h1]; change qEq (qAdd a _) (qAdd (qAdd a (repAdd (countPred P xs) a)) _)
      exact qEq_trans (qAdd_congr (qEq_refl a) ih) (qEq_symm (qAdd_assoc a _ _))
    · rw [if_neg hx, if_neg hx]
      have h1 : 0 + countPred P xs = countPred P xs := by omega
      have h2 : xs.length + 1 - (0 + countPred P xs) = (xs.length - countPred P xs) + 1 := by omega
      rw [h2, h1]
      change qEq (qAdd b _) (qAdd (repAdd (countPred P xs) a) (qAdd b (repAdd (xs.length - countPred P xs) b)))
      have s1 := qAdd_congr (qEq_refl b) ih
      have s2 := qEq_symm (qAdd_assoc b (repAdd (countPred P xs) a) (repAdd (xs.length - countPred P xs) b))
      have s3 := qAdd_congr (qAdd_comm b (repAdd (countPred P xs) a)) (qEq_refl (repAdd (xs.length - countPred P xs) b))
      have s4 := qAdd_assoc (repAdd (countPred P xs) a) b (repAdd (xs.length - countPred P xs) b)
      exact qEq_trans s1 (qEq_trans s2 (qEq_trans s3 s4))

/-- Master Bet-Count Monotonicity: if `b < a`, then `∑ (a on P, b off P) ≤ ∑ (a on Q, b off Q) → |P| ≤ |Q|`. -/
theorem count_le_of_bet_sum_le {α : Type} {P Q' : α → Prop} {a b : Q} (hlt : qLt b a) {l : List α}
    (hle : qLe (listSumQ (l.map (fun x => @ite Q (P x) (Classical.propDecidable _) a b)))
               (listSumQ (l.map (fun x => @ite Q (Q' x) (Classical.propDecidable _) a b)))) :
    countPred P l ≤ countPred Q' l := by
  have eP := listSumQ_bet_eq P a b l
  have eQ := listSumQ_bet_eq Q' a b l
  rw [qLe_congr eP eQ] at hle
  apply Classical.byContradiction; intro hnot
  have hleP := countPred_le_len P l
  let d := countPred P l - countPred Q' l - 1
  have hPeq : countPred P l = countPred Q' l + (d + 1) := by omega
  have hQrem : l.length - countPred Q' l = (d + 1) + (l.length - countPred P l) := by omega
  have hle' : qLe (qAdd (repAdd (countPred Q' l + (d + 1)) a) (repAdd (l.length - countPred P l) b))
                  (qAdd (repAdd (countPred Q' l) a) (repAdd ((d + 1) + (l.length - countPred P l)) b)) := by
    rw [← hPeq, ← hQrem]; exact hle
  have r1 := qAdd_congr (repAdd_add (countPred Q' l) (d + 1) a) (qEq_refl (repAdd (l.length - countPred P l) b))
  have r2 := qAdd_assoc (repAdd (countPred Q' l) a) (repAdd (d + 1) a) (repAdd (l.length - countPred P l) b)
  have r3 := qAdd_congr (qEq_refl (repAdd (countPred Q' l) a)) (repAdd_add (d + 1) (l.length - countPred P l) b)
  have hlt_rhs : qLt (qAdd (repAdd (countPred Q' l) a) (qAdd (repAdd (d + 1) b) (repAdd (l.length - countPred P l) b)))
                     (qAdd (repAdd (countPred Q' l) a) (qAdd (repAdd (d + 1) a) (repAdd (l.length - countPred P l) b))) :=
    qAdd_strict_right (qLe_refl _) (qAdd_strict_left (repAdd_strict hlt d) (qLe_refl _))
  have hlt_full := qLt_of_le_of_lt (qLe_of_qEq r3) (qLt_of_lt_of_le hlt_rhs (qLe_of_qEq (qEq_symm (qEq_trans r1 r2))))
  exact (qLt_iff_not_qLe _ _).1 hlt_full hle'

/-- Signed square on `Q`: equals `x²` for `x ≥ 0` and is strictly increasing on all of `Q`. -/
def qSignedSq (x : Q) : Q :=
  if qLe qZero x then qMul x x else ⟨-(x.num * x.num), x.den * x.den, Nat.mul_pos x.den_pos x.den_pos⟩

theorem qSignedSq_eq_mul {x : Q} (hx : qLe qZero x) : qSignedSq x = qMul x x := by
  unfold qSignedSq; rw [if_pos hx]

theorem qSignedSq_strict {a b : Q} (h : qLt a b) : qLt (qSignedSq a) (qSignedSq b) := by
  unfold qSignedSq
  by_cases ha : qLe qZero a
  · have hb : qLe qZero b := qLe_trans ha (qLe_of_qLt h)
    rw [if_pos ha, if_pos hb]; exact qSq_strict_mono ha h
  · rw [if_neg ha]
    have ha_neg : a.num < 0 := by
      unfold qLe qZero qOfInt at ha; simp only [Int.ofNat_one, Int.mul_one, Int.zero_mul] at ha; omega
    by_cases hb : qLe qZero b
    · rw [if_pos hb]
      unfold qLe qZero qOfInt at hb; simp only [Int.ofNat_one, Int.mul_one, Int.zero_mul] at hb
      unfold qLt qMul; simp only [Int.ofNat_mul]
      have hpos1 : 0 < a.num * a.num := Int.mul_pos_of_neg_of_neg ha_neg ha_neg
      have hdb := qDen_pos_int b; have hda := qDen_pos_int a
      have hpos2 : 0 < a.num * a.num * (↑b.den * ↑b.den) := Int.mul_pos hpos1 (Int.mul_pos hdb hdb)
      have hnonneg : 0 ≤ b.num * b.num * (↑a.den * ↑a.den) :=
        Int.mul_nonneg (Int.mul_nonneg hb hb) (Int.mul_nonneg (by omega) (by omega))
      have hneg : (-(a.num * a.num)) * (↑b.den * ↑b.den) = -(a.num * a.num * (↑b.den * ↑b.den)) := Int.neg_mul _ _
      omega
    · rw [if_neg hb]
      have hb_neg : b.num < 0 := by
        unfold qLe qZero qOfInt at hb; simp only [Int.ofNat_one, Int.mul_one, Int.zero_mul] at hb; omega
      let a' : Q := ⟨-a.num, a.den, a.den_pos⟩
      let b' : Q := ⟨-b.num, b.den, b.den_pos⟩
      have hb'_ge : qLe qZero b' := by unfold qLe qZero qOfInt; dsimp only [b']; simp only [Int.ofNat_one, Int.mul_one, Int.zero_mul]; omega
      have hlt' : qLt b' a' := by
        unfold qLt at h ⊢; dsimp only [a', b']
        rw [Int.neg_mul, Int.neg_mul]; omega
      have hsq := qSq_strict_mono hb'_ge hlt'
      unfold qLt qMul at hsq; unfold qLt; dsimp only [a', b'] at hsq
      simp only [Int.ofNat_mul, Int.neg_mul_neg] at hsq ⊢
      rw [Int.neg_mul, Int.neg_mul]; omega

theorem qSignedSq_mono {a b : Q} (h : qLe a b) : qLe (qSignedSq a) (qSignedSq b) := by
  by_cases heq : qEq a b
  · -- `a = b` up to `qEq` gives `qSignedSq a = qSignedSq b`!
    unfold qSignedSq
    by_cases ha : qLe qZero a
    · have hb : qLe qZero b := qLe_trans ha (qLe_of_qEq heq)
      rw [if_pos ha, if_pos hb]; exact qMul_nonneg_mono ha ha (qLe_of_qEq heq) (qLe_of_qEq heq)
    · have hb : ¬ qLe qZero b := fun hb' => ha (qLe_trans hb' (qLe_of_qEq heq.symm))
      rw [if_neg ha, if_neg hb]
      unfold qEq at heq; unfold qLe; simp only [Int.ofNat_mul]; rw [Int.neg_mul, Int.neg_mul]
      have h1 : a.num * a.num * (↑b.den * ↑b.den) = (a.num * ↑b.den) * (a.num * ↑b.den) := by
        calc a.num * a.num * (↑b.den * ↑b.den)
            = a.num * (a.num * ↑b.den) * ↑b.den := by simp only [Int.mul_assoc]
          _ = a.num * (↑b.den * a.num) * ↑b.den := by rw [Int.mul_comm a.num ↑b.den]
          _ = (a.num * ↑b.den) * (a.num * ↑b.den) := by simp only [Int.mul_assoc]
      have h2 : b.num * b.num * (↑a.den * ↑a.den) = (b.num * ↑a.den) * (b.num * ↑a.den) := by
        calc b.num * b.num * (↑a.den * ↑a.den)
            = b.num * (b.num * ↑a.den) * ↑a.den := by simp only [Int.mul_assoc]
          _ = b.num * (↑a.den * b.num) * ↑a.den := by rw [Int.mul_comm b.num ↑a.den]
          _ = (b.num * ↑a.den) * (b.num * ↑a.den) := by simp only [Int.mul_assoc]
      rw [h1, h2, heq]; exact Int.le_refl _
  · exact qLe_of_qLt (qSignedSq_strict (by unfold qLe at h; unfold qEq at heq; unfold qLt; omega))

/--
**Stage 2 — Countermodel 1 (Independence of `P1_Complete`)**:
Strict two-utility expected utility intersection `R f g ↔ (E[f] = E[g] ∧ E[f²] = E[g²]) ∨ (E[f] > E[g] ∧ E[f²] > E[g²])`
on `SW_Coin QUnit` satisfies `P1_Refl, P1_Trans, CumMeasurable, P2, P3, P4, P5_ThreeConseq, P6, P7`
while violating `P1_Complete`.
-/
theorem countermodel_drop_P1 :
    ∃ (W : SWSpace) (R : W.Pref),
      W.P1_Refl R ∧ W.P1_Trans R ∧ W.CumMeasurable R ∧ W.P2_UnambigSTP R ∧
      W.P3_Full R ∧ W.P4_CumDom R ∧ W.P5_ThreeConseq R ∧ W.P6_Fineness R ∧
      W.P7_GSW R ∧ ¬ W.P1_Complete R := by
  let W := SW_Coin QUnit
  let R : W.Pref := fun f g =>
    (qEq (coinEval1 f) (coinEval1 g) ∧ qEq (coinEval2 f) (coinEval2 g)) ∨
    (qLt (coinEval1 g) (coinEval1 f) ∧ qLt (coinEval2 g) (coinEval2 f))
  have hrefl : W.P1_Refl R := fun f _ => Or.inl ⟨qEq_refl _, qEq_refl _⟩
  have htr : W.P1_Trans R := by
    intro f g h _ _ _ h12 h23
    cases h12 with
    | inl e12 => cases h23 with
      | inl e23 => exact Or.inl ⟨qEq_trans e12.1 e23.1, qEq_trans e12.2 e23.2⟩
      | inr l23 => exact Or.inr ⟨qLt_of_lt_of_le l23.1 (qLe_of_qEq e12.1.symm),
                                 qLt_of_lt_of_le l23.2 (qLe_of_qEq e12.2.symm)⟩
    | inr l12 => cases h23 with
      | inl e23 => exact Or.inr ⟨qLt_of_le_of_lt (qLe_of_qEq e23.1.symm) l12.1,
                                 qLt_of_le_of_lt (qLe_of_qEq e23.2.symm) l12.2⟩
      | inr l23 => exact Or.inr ⟨qLt_of_lt_of_le l23.1 (qLe_of_qLt l12.1),
                                 qLt_of_lt_of_le l23.2 (qLe_of_qLt l12.2)⟩
  have hmeas : W.CumMeasurable R := SW_Coin_cumMeas QUnit R
  have hc_iff : ∀ α β : QUnit, W.cPref R α β ↔ qLe β.val α.val := by
    intro α β
    have e1α := qEq_trans (coinEval1_eq (dep_const α)) (coinAvgQ_const 0 α.val)
    have e1β := qEq_trans (coinEval1_eq (dep_const β)) (coinAvgQ_const 0 β.val)
    have e2α := qEq_trans (coinEval2_eq (dep_const α)) (coinAvgQ_const 0 (qMul α.val α.val))
    have e2β := qEq_trans (coinEval2_eq (dep_const β)) (coinAvgQ_const 0 (qMul β.val β.val))
    constructor
    · intro h; cases h with
      | inl heq => exact qLe_of_qEq (qEq_trans e1β.symm (qEq_trans heq.1.symm e1α))
      | inr hlt => exact qLe_of_qLt (qLt_of_le_of_lt (qLe_of_qEq e1β.symm) (qLt_of_lt_of_le hlt.1 (qLe_of_qEq e1α)))
    · intro hle
      by_cases heq : qEq β.val α.val
      · left
        have hsq : qEq (qMul α.val α.val) (qMul β.val β.val) := by
          have l1 := qMul_nonneg_mono β.property.1 β.property.1 (qLe_of_qEq heq) (qLe_of_qEq heq)
          have l2 := qMul_nonneg_mono α.property.1 α.property.1 (qLe_of_qEq heq.symm) (qLe_of_qEq heq.symm)
          unfold qLe at l1 l2; unfold qEq; omega
        exact ⟨qEq_trans e1α (qEq_trans heq.symm e1β.symm), qEq_trans e2α (qEq_trans hsq e2β.symm)⟩
      · right
        have hlt : qLt β.val α.val := by unfold qLe at hle; unfold qEq at heq; unfold qLt; omega
        have hlt2 := qSq_strict_mono β.property.1 hlt
        exact ⟨qLt_of_le_of_lt (qLe_of_qEq e1β) (qLt_of_lt_of_le hlt (qLe_of_qEq e1α.symm)),
               qLt_of_le_of_lt (qLe_of_qEq e2β) (qLt_of_lt_of_le hlt2 (qLe_of_qEq e2α.symm))⟩
  have h53 : W.P5_ThreeConseq R :=
    ⟨quOne, quHalf, quZero,
     ⟨(hc_iff quOne quHalf).2 (by decide), fun h => absurd ((hc_iff quHalf quOne).1 h) (by decide)⟩,
     ⟨(hc_iff quHalf quZero).2 (by decide), fun h => absurd ((hc_iff quZero quHalf).1 h) (by decide)⟩⟩
  have h2 : W.P2_UnambigSTP R := by
    intro A f g h h' ⟨k1, hk1⟩ ⟨k2, hk2⟩ ⟨k3, hk3⟩ ⟨k4, hk4⟩
    let k := Nat.max (Nat.max k1 k2) (Nat.max k3 k4)
    have d1 := dep_mono hk1 (Nat.le_trans (Nat.le_max_left k1 k2) (Nat.le_max_left (Nat.max k1 k2) (Nat.max k3 k4)))
    have d2 := dep_mono hk2 (Nat.le_trans (Nat.le_max_right k1 k2) (Nat.le_max_left (Nat.max k1 k2) (Nat.max k3 k4)))
    have d3 := dep_mono hk3 (Nat.le_trans (Nat.le_max_left k3 k4) (Nat.le_max_right (Nat.max k1 k2) (Nat.max k3 k4)))
    have d4 := dep_mono hk4 (Nat.le_trans (Nat.le_max_right k3 k4) (Nat.le_max_right (Nat.max k1 k2) (Nat.max k3 k4)))
    have c1 := qAdd_eq_iff_cross (coin_cross_sum_eq (k := k) (A := A) (f := f) (g := g) (h := h) (h' := h') (fun x : QUnit => x.val))
    have c2 := qAdd_eq_iff_cross (coin_cross_sum_eq (k := k) (A := A) (f := f) (g := g) (h := h) (h' := h') (fun x : QUnit => qMul x.val x.val))
    have eq1 : qEq (coinEval1 (W.splice f A h)) (coinEval1 (W.splice g A h)) ↔
               qEq (coinEval1 (W.splice f A h')) (coinEval1 (W.splice g A h')) := by
      have e1 := coinEval1_eq d1; have e2 := coinEval1_eq d2
      have e3 := coinEval1_eq d3; have e4 := coinEval1_eq d4
      constructor
      · intro heq; exact qEq_trans e3 (qEq_trans (c1.1.1 (qEq_trans e1.symm (qEq_trans heq e2))) e4.symm)
      · intro heq; exact qEq_trans e1 (qEq_trans (c1.1.2 (qEq_trans e3.symm (qEq_trans heq e4))) e2.symm)
    have eq2 : qEq (coinEval2 (W.splice f A h)) (coinEval2 (W.splice g A h)) ↔
               qEq (coinEval2 (W.splice f A h')) (coinEval2 (W.splice g A h')) := by
      have e1 := coinEval2_eq d1; have e2 := coinEval2_eq d2
      have e3 := coinEval2_eq d3; have e4 := coinEval2_eq d4
      constructor
      · intro heq; exact qEq_trans e3 (qEq_trans (c2.1.1 (qEq_trans e1.symm (qEq_trans heq e2))) e4.symm)
      · intro heq; exact qEq_trans e1 (qEq_trans (c2.1.2 (qEq_trans e3.symm (qEq_trans heq e4))) e2.symm)
    have lt1 : qLt (coinEval1 (W.splice g A h)) (coinEval1 (W.splice f A h)) ↔
               qLt (coinEval1 (W.splice g A h')) (coinEval1 (W.splice f A h')) := by
      have e1 := coinEval1_eq d1; have e2 := coinEval1_eq d2
      have e3 := coinEval1_eq d3; have e4 := coinEval1_eq d4
      constructor
      · intro hlt
        have h' := c1.2.1 (qLt_of_le_of_lt (qLe_of_qEq e2.symm) (qLt_of_lt_of_le hlt (qLe_of_qEq e1)))
        exact qLt_of_le_of_lt (qLe_of_qEq e4) (qLt_of_lt_of_le h' (qLe_of_qEq e3.symm))
      · intro hlt
        have h' := c1.2.2 (qLt_of_le_of_lt (qLe_of_qEq e4.symm) (qLt_of_lt_of_le hlt (qLe_of_qEq e3)))
        exact qLt_of_le_of_lt (qLe_of_qEq e2) (qLt_of_lt_of_le h' (qLe_of_qEq e1.symm))
    have lt2 : qLt (coinEval2 (W.splice g A h)) (coinEval2 (W.splice f A h)) ↔
               qLt (coinEval2 (W.splice g A h')) (coinEval2 (W.splice f A h')) := by
      have e1 := coinEval2_eq d1; have e2 := coinEval2_eq d2
      have e3 := coinEval2_eq d3; have e4 := coinEval2_eq d4
      constructor
      · intro hlt
        have h' := c2.2.1 (qLt_of_le_of_lt (qLe_of_qEq e2.symm) (qLt_of_lt_of_le hlt (qLe_of_qEq e1)))
        exact qLt_of_le_of_lt (qLe_of_qEq e4) (qLt_of_lt_of_le h' (qLe_of_qEq e3.symm))
      · intro hlt
        have h' := c2.2.2 (qLt_of_le_of_lt (qLe_of_qEq e4.symm) (qLt_of_lt_of_le hlt (qLe_of_qEq e3)))
        exact qLt_of_le_of_lt (qLe_of_qEq e2) (qLt_of_lt_of_le h' (qLe_of_qEq e1.symm))
    exact or_congr (and_congr eq1 eq2) (and_congr lt1 lt2)
  have h4 : W.P4_CumDom R := by
    intro f g ⟨kf, hkf⟩ ⟨kg, hkg⟩ hcum
    let k := Nat.max kf kg
    have df : DependsOn k f := dep_mono hkf (Nat.le_max_left kf kg)
    have dg : DependsOn k g := dep_mono hkg (Nat.le_max_right kf kg)
    have hdom : ∀ t : Q, countGeQ t ((allPrefixes k).map (fun ω => (g ω).val)) ≤
                         countGeQ t ((allPrefixes k).map (fun ω => (f ω).val)) := by
      intro t
      let E : QUnit → Prop := fun q => qLe t q.val
      have hE : W.IsCumSet R E := fun α β hα hβα => qLe_trans hα ((hc_iff β α).1 hβα)
      let ⟨α, β, hαβ, hbet⟩ := hcum E hE
      have hltαβ : qLt β.val α.val := (qLt_iff_not_qLe _ _).2 (fun h => hαβ.2 ((hc_iff β α).2 h))
      have hle1 : qLe (coinEval1 (W.splice (W.constAct α) (fun ω => qLe t (g ω).val) (W.constAct β)))
                      (coinEval1 (W.splice (W.constAct α) (fun ω => qLe t (f ω).val) (W.constAct β))) := by
        cases hbet with | inl heq => exact qLe_of_qEq heq.1.symm | inr hlt => exact qLe_of_qLt hlt.1
      have dA : DependsOn k (fun ω => qLe t (f ω).val) := dep_comp (fun x : QUnit => qLe t x.val) df
      have dB : DependsOn k (fun ω => qLe t (g ω).val) := dep_comp (fun x : QUnit => qLe t x.val) dg
      have dsA : DependsOn k (W.splice (W.constAct α) (fun ω => qLe t (f ω).val) (W.constAct β)) :=
        dep_mono (dep_splice (dep_const α) (dep_const β) dA)
          (Nat.max_le.2 ⟨Nat.zero_le k, Nat.max_le.2 ⟨Nat.zero_le k, Nat.le_refl k⟩⟩)
      have dsB : DependsOn k (W.splice (W.constAct α) (fun ω => qLe t (g ω).val) (W.constAct β)) :=
        dep_mono (dep_splice (dep_const α) (dep_const β) dB)
          (Nat.max_le.2 ⟨Nat.zero_le k, Nat.max_le.2 ⟨Nat.zero_le k, Nat.le_refl k⟩⟩)
      have hle1' : qLe (coinAvgQ k (fun ω => (W.splice (W.constAct α) (fun s => qLe t (g s).val) (W.constAct β) ω).val))
                       (coinAvgQ k (fun ω => (W.splice (W.constAct α) (fun s => qLe t (f s).val) (W.constAct β) ω).val)) :=
        (qLe_congr (coinEval1_eq dsB) (coinEval1_eq dsA)).1 hle1
      unfold coinAvgQ coinSumQ at hle1'; rw [qDivPow2_le_iff] at hle1'
      have hmapA : (fun ω : CoinSpace => (W.splice (W.constAct α) (fun s => qLe t (f s).val) (W.constAct β) ω).val) =
                   (fun ω : CoinSpace => @ite Q (qLe t (f ω).val) (Classical.propDecidable _) α.val β.val) := by
        funext ω; by_cases h : qLe t (f ω).val
        · rw [W.splice_pos _ _ _ h, if_pos h]; rfl
        · rw [W.splice_neg _ _ _ h, if_neg h]; rfl
      have hmapB : (fun ω : CoinSpace => (W.splice (W.constAct α) (fun s => qLe t (g s).val) (W.constAct β) ω).val) =
                   (fun ω : CoinSpace => @ite Q (qLe t (g ω).val) (Classical.propDecidable _) α.val β.val) := by
        funext ω; by_cases h : qLe t (g ω).val
        · rw [W.splice_pos _ _ _ h, if_pos h]; rfl
        · rw [W.splice_neg _ _ _ h, if_neg h]; rfl
      rw [hmapA, hmapB] at hle1'
      rw [← countPred_ge_eq_countGeQ, ← countPred_ge_eq_countGeQ]
      exact count_le_of_bet_sum_le hltαβ hle1'
    have hres := list_fsd_sum_strict_or_eq (xs := (allPrefixes k).map (fun ω => (f ω).val))
      (ys := (allPrefixes k).map (fun ω => (g ω).val))
      (by rw [List.length_map, List.length_map]) hdom
      id qSignedSq (fun _ _ h => h) (fun _ _ h => h)
      (fun _ _ h => qSignedSq_mono h) (fun _ _ h => qSignedSq_strict h)
    have hsq_eq : ∀ H : W.S → W.C,
        ((allPrefixes k).map (fun ω => (H ω).val)).map qSignedSq =
        (allPrefixes k).map (fun ω => qMul (H ω).val (H ω).val) := by
      intro H; rw [List.map_map]
      have : (qSignedSq ∘ fun ω => (H ω).val) = (fun ω => qMul (H ω).val (H ω).val) :=
        funext (fun ω => qSignedSq_eq_mul (H ω).property.1)
      rw [this]
    simp only [List.map_id, hsq_eq] at hres
    have e1f := coinEval1_eq df; have e1g := coinEval1_eq dg
    have e2f := coinEval2_eq df; have e2g := coinEval2_eq dg
    cases hres with
    | inl heq =>
      left
      have q1 := (qDivPow2_eq_iff k).2 heq.1
      have q2 := (qDivPow2_eq_iff k).2 heq.2
      exact ⟨qEq_trans e1f (qEq_trans q1.symm e1g.symm), qEq_trans e2f (qEq_trans q2.symm e2g.symm)⟩
    | inr hlt =>
      right
      have q1 := (qDivPow2_lt_iff k).2 hlt.1
      have q2 := (qDivPow2_lt_iff k).2 hlt.2
      exact ⟨qLt_of_le_of_lt (qLe_of_qEq e1g) (qLt_of_lt_of_le q1 (qLe_of_qEq e1f.symm)),
             qLt_of_le_of_lt (qLe_of_qEq e2g) (qLt_of_lt_of_le q2 (qLe_of_qEq e2f.symm))⟩
  -- P7 via `dep_attains_min_max` + pointwise dominance!
  have h7 : W.P7_GSW R := by
    intro f g A ⟨kf, hkf⟩ hg ⟨kA, hkA⟩ hne _
    let k := Nat.max kf kA
    have df : DependsOn k f := dep_mono hkf (Nat.le_max_left kf kA)
    have dA : DependsOn k A := dep_mono hkA (Nat.le_max_right kf kA)
    let ⟨ωmin, ωmax, hAmin, hAmax, hbounds⟩ := dep_attains_min_max (dep_comp Subtype.val df) dA hne
    have hpt_order : ∀ (h1 h2 : CoinSpace → QUnit), DependsOn k h1 → DependsOn k h2 →
        (∀ ω, qLe (h1 ω).val (h2 ω).val) → R h2 h1 := by
      intro h1 h2 dh1 dh2 hle
      have e1a := coinEval1_eq dh1; have e1b := coinEval1_eq dh2
      have e2a := coinEval2_eq dh1; have e2b := coinEval2_eq dh2
      by_cases hstrict : ∃ ω, qLt (h1 ω).val (h2 ω).val
      · right
        let ⟨ω0, hω0⟩ := hstrict
        have l1 := coinAvgQ_strict_mono (dep_comp Subtype.val dh1) (dep_comp Subtype.val dh2) hle ⟨ω0, hω0⟩
        have l2 := coinAvgQ_strict_mono
          (dep_comp (fun x : QUnit => qMul x.val x.val) dh1)
          (dep_comp (fun x : QUnit => qMul x.val x.val) dh2)
          (fun ω => qMul_nonneg_mono (h1 ω).property.1 (h1 ω).property.1 (hle ω) (hle ω))
          ⟨ω0, qSq_strict_mono (h1 ω0).property.1 hω0⟩
        exact ⟨qLt_of_le_of_lt (qLe_of_qEq e1a) (qLt_of_lt_of_le l1 (qLe_of_qEq e1b.symm)),
               qLt_of_le_of_lt (qLe_of_qEq e2a) (qLt_of_lt_of_le l2 (qLe_of_qEq e2b.symm))⟩
      · left
        have hrev : ∀ ω, qLe (h2 ω).val (h1 ω).val := fun ω =>
          Classical.byContradiction (fun hnot => hstrict ⟨ω, (qLt_iff_not_qLe _ _).2 hnot⟩)
        have m1a := coinAvgQ_mono (k := k) (F := fun ω => (h1 ω).val) (G := fun ω => (h2 ω).val) hle
        have m1b := coinAvgQ_mono (k := k) (F := fun ω => (h2 ω).val) (G := fun ω => (h1 ω).val) hrev
        have m2a := coinAvgQ_mono (k := k) (F := fun ω => qMul (h1 ω).val (h1 ω).val)
          (G := fun ω => qMul (h2 ω).val (h2 ω).val) (fun ω => qMul_nonneg_mono (h1 ω).property.1 (h1 ω).property.1 (hle ω) (hle ω))
        have m2b := coinAvgQ_mono (k := k) (F := fun ω => qMul (h2 ω).val (h2 ω).val)
          (G := fun ω => qMul (h1 ω).val (h1 ω).val) (fun ω => qMul_nonneg_mono (h2 ω).property.1 (h2 ω).property.1 (hrev ω) (hrev ω))
        have q1 : qEq (coinAvgQ k (fun ω => (h2 ω).val)) (coinAvgQ k (fun ω => (h1 ω).val)) := by
          unfold qLe at m1a m1b; unfold qEq; omega
        have q2 : qEq (coinAvgQ k (fun ω => qMul (h2 ω).val (h2 ω).val)) (coinAvgQ k (fun ω => qMul (h1 ω).val (h1 ω).val)) := by
          unfold qLe at m2a m2b; unfold qEq; omega
        exact ⟨qEq_trans e1b (qEq_trans q1 e1a.symm), qEq_trans e2b (qEq_trans q2 e2a.symm)⟩
    have dmin : DependsOn k (W.splice (W.constAct (f ωmin)) A f) :=
      dep_mono (dep_splice (dep_const (f ωmin)) df dA)
        (Nat.max_le.2 ⟨Nat.zero_le k, Nat.max_le.2 ⟨Nat.le_refl k, Nat.le_refl k⟩⟩)
    have dmax : DependsOn k (W.splice (W.constAct (f ωmax)) A f) :=
      dep_mono (dep_splice (dep_const (f ωmax)) df dA)
        (Nat.max_le.2 ⟨Nat.zero_le k, Nat.max_le.2 ⟨Nat.le_refl k, Nat.le_refl k⟩⟩)
    constructor
    · intro hall
      have hge : R f (W.splice (W.constAct (f ωmin)) A f) := hpt_order _ _ dmin df (fun ω => by
        by_cases ha : A ω
        · rw [W.splice_pos _ _ _ ha]; exact (hbounds ω ha).1
        · rw [W.splice_neg _ _ _ ha]; exact qLe_refl _)
      exact htr _ _ _ ⟨k, df⟩ ⟨k, dmin⟩ hg hge (hall ωmin hAmin)
    · intro hall
      have hle : R (W.splice (W.constAct (f ωmax)) A f) f := hpt_order _ _ df dmax (fun ω => by
        by_cases ha : A ω
        · rw [W.splice_pos _ _ _ ha]; exact (hbounds ω ha).2
        · rw [W.splice_neg _ _ _ ha]; exact qLe_refl _)
      exact htr _ _ _ hg ⟨k, dmax⟩ ⟨k, df⟩ (hall ωmax hAmax) hle
  -- P3: `P3a` directly from our Theorem 1A (NO Completeness!), and `P3b` directly from `hc_iff` + `P3b_strict`!
  have h3 : W.P3_Full R := by
    have h3a := W.P3a_from_preorder_P4_P5three_P7step3 hrefl htr hmeas h4 h53 (W.P7_implies_P7_Step3 h7)
    have h3bs := W.P3b_strict_from_preorder_P2_P4_P5three_P7step3 hrefl htr hmeas h2 h4 h53 (W.P7_implies_P7_Step3 h7)
    refine ⟨h3a, fun A f α β hA hnn hf hbet => ?_⟩
    rw [hc_iff]; apply Classical.byContradiction; intro hnot
    have hlt : qLt α.val β.val := (qLt_iff_not_qLe _ _).2 hnot
    have hβα : W.cStrict R β α := ⟨(hc_iff β α).2 (qLe_of_qLt hlt), fun h => hnot ((hc_iff α β).1 h)⟩
    exact (h3bs A f β α hA hnn hf hβα).2 hbet
  -- P6: `strict R f g` implies BOTH `E1 f > E1 g` AND `E2 f > E2 g` strictly!
  have h6 : W.P6_Fineness R := by
    intro α f g ⟨kf, hkf⟩ _
    have hstrict_iff : ∀ h1 h2 : CoinSpace → QUnit, W.strict R h1 h2 →
        qLt (coinEval1 h2) (coinEval1 h1) ∧ qLt (coinEval2 h2) (coinEval2 h1) := by
      intro h1 h2 ⟨h12, hn21⟩
      cases h12 with
      | inl heq => exact False.elim (hn21 (Or.inl ⟨heq.1.symm, heq.2.symm⟩))
      | inr hlt => exact hlt
    constructor
    · intro hfg
      let ⟨hlt1, hlt2⟩ := hstrict_iff f g hfg
      let ⟨m1, hm1⟩ := exists_invPow2_lt hlt1
      let ⟨m2, hm2⟩ := exists_invPow2_lt hlt2
      let m := Nat.max m1 m2
      have hinv_le : ∀ a b : Nat, a ≤ b → qLe (qInvPow2 b) (qInvPow2 a) := by
        intro a b hab
        have hpow : ∀ n d : Nat, pow2 n ≤ pow2 (n + d) := by
          intro n d; induction d with
          | zero => exact Nat.le_refl _
          | succ d ih => rw [← Nat.add_assoc, pow2_succ]; omega
        have hle : pow2 a ≤ pow2 b := by
          have : a + (b - a) = b := by omega
          rw [← this]; exact hpow a (b - a)
        unfold qLe qInvPow2; simp only [Int.one_mul]; omega
      have hm1' := qLt_of_le_of_lt (qAdd_mono (qLe_refl _) (hinv_le m1 m (Nat.le_max_left m1 m2))) hm1
      have hm2' := qLt_of_le_of_lt (qAdd_mono (qLe_refl _) (hinv_le m2 m (Nat.le_max_right m1 m2))) hm2
      refine ⟨pow2 m, coinCell m,
        ⟨fun j => ⟨m, dep_coinCell m j⟩, coinCell_cover m, coinCell_disjoint m⟩, fun j => ?_⟩
      let h := W.splice (W.constAct α) (coinCell m j) f
      have dh : DependsOn (Nat.max kf m) h :=
        dep_mono (dep_splice (dep_const α) hkf (dep_coinCell m j))
          (Nat.max_le.2 ⟨Nat.zero_le _, Nat.max_le.2 ⟨Nat.le_max_left kf m, Nat.le_max_right kf m⟩⟩)
      have df' : DependsOn (Nat.max kf m) f := dep_mono hkf (Nat.le_max_left kf m)
      have bd1 := coinAvgQ_change_on_cell (k := Nat.max kf m) (m := m) (j := j)
        (dep_comp Subtype.val df') (dep_comp Subtype.val dh)
        (fun ω => (f ω).property) (fun ω => (h ω).property)
        (fun ω hnc => by dsimp only [h]; rw [W.splice_neg _ _ _ hnc])
      have bd2 := coinAvgQ_change_on_cell (k := Nat.max kf m) (m := m) (j := j)
        (dep_comp (fun x : QUnit => qMul x.val x.val) df') (dep_comp (fun x : QUnit => qMul x.val x.val) dh)
        (fun ω => qUnit_sq_bounds (f ω)) (fun ω => qUnit_sq_bounds (h ω))
        (fun ω hnc => by dsimp only [h]; rw [W.splice_neg _ _ _ hnc])
      have g1 : qLt (coinEval1 g) (coinEval1 h) := by
        rw [qLt_iff_not_qLe]; intro hle
        have s1 := qLe_trans (qLe_of_qEq (coinEval1_eq df')) bd1.1
        have s2 := qLe_trans s1 (qAdd_mono (qLe_trans (qLe_of_qEq (coinEval1_eq dh).symm) hle) (qLe_refl _))
        exact (qLt_iff_not_qLe _ _).1 hm1' s2
      have g2 : qLt (coinEval2 g) (coinEval2 h) := by
        rw [qLt_iff_not_qLe]; intro hle
        have s1 := qLe_trans (qLe_of_qEq (coinEval2_eq df')) bd2.1
        have s2 := qLe_trans s1 (qAdd_mono (qLe_trans (qLe_of_qEq (coinEval2_eq dh).symm) hle) (qLe_refl _))
        exact (qLt_iff_not_qLe _ _).1 hm2' s2
      exact ⟨Or.inr ⟨g1, g2⟩, fun hgh => match hgh with
        | Or.inl heq => (qLt_iff_not_qLe _ _).1 g1 (qLe_of_qEq heq.1.symm)
        | Or.inr hlt => (qLt_iff_not_qLe _ _).1 g1 (qLe_of_qLt hlt.1)⟩
    · intro hgf
      let ⟨hlt1, hlt2⟩ := hstrict_iff g f hgf
      let ⟨m1, hm1⟩ := exists_invPow2_lt hlt1
      let ⟨m2, hm2⟩ := exists_invPow2_lt hlt2
      let m := Nat.max m1 m2
      have hinv_le : ∀ a b : Nat, a ≤ b → qLe (qInvPow2 b) (qInvPow2 a) := by
        intro a b hab
        have hpow : ∀ n d : Nat, pow2 n ≤ pow2 (n + d) := by
          intro n d; induction d with
          | zero => exact Nat.le_refl _
          | succ d ih => rw [← Nat.add_assoc, pow2_succ]; omega
        have hle : pow2 a ≤ pow2 b := by
          have : a + (b - a) = b := by omega
          rw [← this]; exact hpow a (b - a)
        unfold qLe qInvPow2; simp only [Int.one_mul]; omega
      have hm1' := qLt_of_le_of_lt (qAdd_mono (qLe_refl _) (hinv_le m1 m (Nat.le_max_left m1 m2))) hm1
      have hm2' := qLt_of_le_of_lt (qAdd_mono (qLe_refl _) (hinv_le m2 m (Nat.le_max_right m1 m2))) hm2
      refine ⟨pow2 m, coinCell m,
        ⟨fun j => ⟨m, dep_coinCell m j⟩, coinCell_cover m, coinCell_disjoint m⟩, fun j => ?_⟩
      let h := W.splice (W.constAct α) (coinCell m j) f
      have dh : DependsOn (Nat.max kf m) h :=
        dep_mono (dep_splice (dep_const α) hkf (dep_coinCell m j))
          (Nat.max_le.2 ⟨Nat.zero_le _, Nat.max_le.2 ⟨Nat.le_max_left kf m, Nat.le_max_right kf m⟩⟩)
      have df' : DependsOn (Nat.max kf m) f := dep_mono hkf (Nat.le_max_left kf m)
      have bd1 := coinAvgQ_change_on_cell (k := Nat.max kf m) (m := m) (j := j)
        (dep_comp Subtype.val df') (dep_comp Subtype.val dh)
        (fun ω => (f ω).property) (fun ω => (h ω).property)
        (fun ω hnc => by dsimp only [h]; rw [W.splice_neg _ _ _ hnc])
      have bd2 := coinAvgQ_change_on_cell (k := Nat.max kf m) (m := m) (j := j)
        (dep_comp (fun x : QUnit => qMul x.val x.val) df') (dep_comp (fun x : QUnit => qMul x.val x.val) dh)
        (fun ω => qUnit_sq_bounds (f ω)) (fun ω => qUnit_sq_bounds (h ω))
        (fun ω hnc => by dsimp only [h]; rw [W.splice_neg _ _ _ hnc])
      have g1 : qLt (coinEval1 h) (coinEval1 g) :=
        qLt_of_le_of_lt (qLe_trans (qLe_of_qEq (coinEval1_eq dh))
          (qLe_trans bd1.2 (qAdd_mono (qLe_of_qEq (coinEval1_eq df').symm) (qLe_refl _)))) hm1'
      have g2 : qLt (coinEval2 h) (coinEval2 g) :=
        qLt_of_le_of_lt (qLe_trans (qLe_of_qEq (coinEval2_eq dh))
          (qLe_trans bd2.2 (qAdd_mono (qLe_of_qEq (coinEval2_eq df').symm) (qLe_refl _)))) hm2'
      exact ⟨Or.inr ⟨g1, g2⟩, fun hhg => match hhg with
        | Or.inl heq => (qLt_iff_not_qLe _ _).1 g1 (qLe_of_qEq heq.1.symm)
        | Or.inr hlt => (qLt_iff_not_qLe _ _).1 g1 (qLe_of_qLt hlt.1)⟩
  -- ¬ P1_Complete: `f = const (2/5)` (`E1 = 2/5, E2 = 4/25`) vs `g = 1_{ω 0 = false ∧ ω 1 = false}` (`E1 = 1/4, E2 = 1/4`)!
  have hnotComp : ¬ W.P1_Complete R := by
    intro hcomp
    let f := W.constAct quTwoFifths
    let g : CoinSpace → QUnit := fun ω => if ω 0 = false ∧ ω 1 = false then quOne else quZero
    have df : DependsOn 0 f := dep_const quTwoFifths
    have dg : DependsOn 2 g := fun ω₁ ω₂ heq => by
      dsimp only [g]; rw [heq 0 (by omega), heq 1 (by omega)]
    have e1f : qEq (coinEval1 f) ⟨2, 5, by omega⟩ := qEq_trans (coinEval1_eq df) (coinAvgQ_const 0 _)
    have e2f : qEq (coinEval2 f) ⟨4, 25, by omega⟩ :=
      qEq_trans (coinEval2_eq df) (qEq_trans (coinAvgQ_const 0 _) (show qEq (qMul quTwoFifths.val quTwoFifths.val) ⟨4, 25, by omega⟩ from by decide))
    have e1g : qEq (coinEval1 g) ⟨1, 4, by omega⟩ := by
      have h := coinEval1_eq dg
      have hc : qEq (coinAvgQ 2 (fun ω => (g ω).val)) ⟨1, 4, by omega⟩ := by
        unfold coinAvgQ coinSumQ allPrefixes listSumQ
        dsimp only [g, quOne, quZero, consBit, List.map, List.append]
        decide
      exact qEq_trans h hc
    have e2g : qEq (coinEval2 g) ⟨1, 4, by omega⟩ := by
      have h := coinEval2_eq dg
      have hc : qEq (coinAvgQ 2 (fun ω => qMul (g ω).val (g ω).val)) ⟨1, 4, by omega⟩ := by
        unfold coinAvgQ coinSumQ allPrefixes listSumQ
        dsimp only [g, quOne, quZero, consBit, List.map, List.append]
        decide
      exact qEq_trans h hc
    cases hcomp f g ⟨0, df⟩ ⟨2, dg⟩ with
    | inl hfg => cases hfg with
      | inl heq =>
        have h := qEq_trans e1f.symm (qEq_trans heq.1 e1g)
        exact absurd h (by decide)
      | inr hlt =>
        have h := qLt_of_le_of_lt (qLe_of_qEq e2g.symm) (qLt_of_lt_of_le hlt.2 (qLe_of_qEq e2f))
        exact absurd h (by decide)
    | inr hgf => cases hgf with
      | inl heq =>
        have h := qEq_trans e1g.symm (qEq_trans heq.1 e1f)
        exact absurd h (by decide)
      | inr hlt =>
        have h := qLt_of_le_of_lt (qLe_of_qEq e1f.symm) (qLt_of_lt_of_le hlt.1 (qLe_of_qEq e1g))
        exact absurd h (by decide)
  exact ⟨W, R, hrefl, htr, hmeas, h2, h3, h4, h53, h6, h7, hnotComp⟩

/-! ### Stage 2 — Countermodel 2 (`¬ P2`, keeps `P1, P3, P4, P5_ThreeConseq, P6, P7`) -/

/-- Exact double-min average `E_{ω₁, ω₂}[min(F ω₁, F ω₂)]` = Choquet integral with capacity `v(E) = μ(E)²`. -/
def doubleMinAvgQ (k : Nat) (F : CoinSpace → Q) : Q :=
  coinAvgQ k (fun ω₁ => coinAvgQ k (fun ω₂ => qMin (F ω₁) (F ω₂)))

theorem doubleMinAvgQ_eq_of_dep {k₁ k₂ : Nat} {F : CoinSpace → Q}
    (h1 : DependsOn k₁ F) (h2 : DependsOn k₂ F) :
    qEq (doubleMinAvgQ k₁ F) (doubleMinAvgQ k₂ F) := by
  unfold doubleMinAvgQ
  -- First replace inner `k₁` by `k₂`, then outer `k₁` by `k₂`!
  have hinner : ∀ ω₁, qEq (coinAvgQ k₁ (fun ω₂ => qMin (F ω₁) (F ω₂)))
                          (coinAvgQ k₂ (fun ω₂ => qMin (F ω₁) (F ω₂))) :=
    fun ω₁ => coinAvgQ_eq_of_dep (dep_comp (qMin (F ω₁)) h1) (dep_comp (qMin (F ω₁)) h2)
  have hstep1 : qEq (coinAvgQ k₁ (fun ω₁ => coinAvgQ k₁ (fun ω₂ => qMin (F ω₁) (F ω₂))))
                    (coinAvgQ k₁ (fun ω₁ => coinAvgQ k₂ (fun ω₂ => qMin (F ω₁) (F ω₂)))) := by
    have l1 := coinAvgQ_mono (k := k₁) (fun ω₁ => qLe_of_qEq (hinner ω₁))
    have l2 := coinAvgQ_mono (k := k₁) (fun ω₁ => qLe_of_qEq (hinner ω₁).symm)
    unfold qLe at l1 l2; unfold qEq; omega
  have houter_d1 : DependsOn k₁ (fun ω₁ => coinAvgQ k₂ (fun ω₂ => qMin (F ω₁) (F ω₂))) :=
    fun ωa ωb heq => by dsimp only []; rw [h1 ωa ωb heq]
  have houter_d2 : DependsOn k₂ (fun ω₁ => coinAvgQ k₂ (fun ω₂ => qMin (F ω₁) (F ω₂))) :=
    fun ωa ωb heq => by dsimp only []; rw [h2 ωa ωb heq]
  exact qEq_trans hstep1 (coinAvgQ_eq_of_dep houter_d1 houter_d2)

noncomputable def valConvexCEU (f : CoinSpace → QUnit) : Q :=
  @dite Q (IsCylAct f) (Classical.propDecidable _)
    (fun h => doubleMinAvgQ (Classical.choose h) (fun ω => (f ω).val))
    (fun _ => qZero)

theorem valConvexCEU_eq {f : CoinSpace → QUnit} {k : Nat} (hk : DependsOn k f) :
    qEq (valConvexCEU f) (doubleMinAvgQ k (fun ω => (f ω).val)) := by
  unfold valConvexCEU; rw [dif_pos ⟨k, hk⟩]
  exact doubleMinAvgQ_eq_of_dep (dep_comp Subtype.val (Classical.choose_spec (⟨k, hk⟩ : IsCylAct f)))
    (dep_comp Subtype.val hk)

/--
**Stage 2 — Countermodel 2 (Independence of `P2`)**:
Convex Choquet Expected Utility with `v(E) = μ(E)²` (represented via `E[min(f(ω₁), f(ω₂))]`)
on `SW_Coin QUnit` satisfies `P1, CumMeasurable, P3, P4, P5_ThreeConseq, P6, P7` while violating `P2`.
-/
theorem countermodel_drop_P2 :
    ∃ (W : SWSpace) (R : W.Pref),
      W.P1_WeakOrder R ∧ W.CumMeasurable R ∧ W.P3_Full R ∧ W.P4_CumDom R ∧
      W.P5_ThreeConseq R ∧ W.P6_Fineness R ∧ W.P7_GSW R ∧ ¬ W.P2_UnambigSTP R := by
  let W := SW_Coin QUnit
  let R : W.Pref := fun f g => qLe (valConvexCEU g) (valConvexCEU f)
  have h1 : W.P1_WeakOrder R :=
    ⟨fun f g _ _ => qLe_total (valConvexCEU g) (valConvexCEU f),
     fun _ _ _ _ _ _ h12 h23 => qLe_trans h23 h12⟩
  have hmeas : W.CumMeasurable R := SW_Coin_cumMeas QUnit R
  have hval_const : ∀ c : QUnit, qEq (valConvexCEU (W.constAct c)) c.val := by
    intro c
    have hv := valConvexCEU_eq (dep_const c)
    unfold doubleMinAvgQ at hv
    have hmin : qMin c.val c.val = c.val := by unfold qMin; rw [if_pos (qLe_refl _)]
    have h0 : qEq (coinAvgQ 0 (fun _ => coinAvgQ 0 (fun _ => qMin c.val c.val))) c.val := by
      have hi : qEq (coinAvgQ 0 (fun _ => c.val)) c.val := coinAvgQ_const 0 c.val
      have ho : qEq (coinAvgQ 0 (fun _ => coinAvgQ 0 (fun _ => c.val))) (coinAvgQ 0 (fun _ => c.val)) :=
        coinAvgQ_const 0 _
      rw [hmin]; exact qEq_trans ho hi
    exact qEq_trans hv h0
  have hc_iff : ∀ α β : QUnit, W.cPref R α β ↔ qLe β.val α.val := fun α β =>
    qLe_congr (hval_const β) (hval_const α)
  have h53 : W.P5_ThreeConseq R :=
    ⟨quOne, quHalf, quZero,
     ⟨(hc_iff quOne quHalf).2 (by decide), fun h => absurd ((hc_iff quHalf quOne).1 h) (by decide)⟩,
     ⟨(hc_iff quHalf quZero).2 (by decide), fun h => absurd ((hc_iff quZero quHalf).1 h) (by decide)⟩⟩
  -- P7 via `dep_attains_min_max` + pointwise monotonicity of `doubleMinAvgQ`!
  have h7 : W.P7_GSW R := by
    intro f g A ⟨kf, hkf⟩ _ ⟨kA, hkA⟩ hne _
    let k := Nat.max kf kA
    have df : DependsOn k f := dep_mono hkf (Nat.le_max_left kf kA)
    have dA : DependsOn k A := dep_mono hkA (Nat.le_max_right kf kA)
    let ⟨ωmin, ωmax, hAmin, hAmax, hbounds⟩ := dep_attains_min_max (dep_comp Subtype.val df) dA hne
    have dmin : DependsOn k (W.splice (W.constAct (f ωmin)) A f) :=
      dep_mono (dep_splice (dep_const (f ωmin)) df dA)
        (Nat.max_le.2 ⟨Nat.zero_le k, Nat.max_le.2 ⟨Nat.le_refl k, Nat.le_refl k⟩⟩)
    have dmax : DependsOn k (W.splice (W.constAct (f ωmax)) A f) :=
      dep_mono (dep_splice (dep_const (f ωmax)) df dA)
        (Nat.max_le.2 ⟨Nat.zero_le k, Nat.max_le.2 ⟨Nat.le_refl k, Nat.le_refl k⟩⟩)
    have hdm_mono : ∀ h1 h2 : CoinSpace → QUnit, DependsOn k h1 → DependsOn k h2 →
        (∀ ω, qLe (h1 ω).val (h2 ω).val) → R h2 h1 := by
      intro h1 h2 dh1 dh2 hle
      change qLe (valConvexCEU h1) (valConvexCEU h2)
      rw [qLe_congr (valConvexCEU_eq dh1) (valConvexCEU_eq dh2)]
      unfold doubleMinAvgQ
      exact coinAvgQ_mono (fun ω₁ => coinAvgQ_mono (fun ω₂ => qMin_mono (hle ω₁) (hle ω₂)))
    constructor
    · intro hall
      have hge := hdm_mono _ _ dmin df (fun ω => by
        by_cases ha : A ω
        · rw [W.splice_pos _ _ _ ha]; exact (hbounds ω ha).1
        · rw [W.splice_neg _ _ _ ha]; exact qLe_refl _)
      exact qLe_trans (hall ωmin hAmin) hge
    · intro hall
      have hle := hdm_mono _ _ df dmax (fun ω => by
        by_cases ha : A ω
        · rw [W.splice_pos _ _ _ ha]; exact (hbounds ω ha).2
        · rw [W.splice_neg _ _ _ ha]; exact qLe_refl _)
      exact qLe_trans hle (hall ωmax hAmax)
  -- Helper: double list sum over `xs × xs` is preserved by `sortQ` and monotonic under pointwise `≤`!
  have hdbl_sort : ∀ (xs : List Q),
      qEq (listSumQ (xs.map (fun a => listSumQ (xs.map (fun b => qMin a b)))))
          (listSumQ ((sortQ xs).map (fun a => listSumQ ((sortQ xs).map (fun b => qMin a b))))) := by
    intro xs
    have h1 := qEq_symm (sortQ_sum_map (fun a => listSumQ (xs.map (fun b => qMin a b))) xs)
    have h2 : qEq (listSumQ ((sortQ xs).map (fun a => listSumQ (xs.map (fun b => qMin a b)))))
                  (listSumQ ((sortQ xs).map (fun a => listSumQ ((sortQ xs).map (fun b => qMin a b))))) := by
      have hm1 : qLe (listSumQ ((sortQ xs).map (fun a => listSumQ (xs.map (fun b => qMin a b)))))
                     (listSumQ ((sortQ xs).map (fun a => listSumQ ((sortQ xs).map (fun b => qMin a b))))) := by
        apply listSumQ_mono (by rw [List.length_map, List.length_map])
        intro i hi; simp only [List.get_eq_getElem, List.getElem_map]
        exact qLe_of_qEq (qEq_symm (sortQ_sum_map (fun b => qMin _ b) xs))
      have hm2 : qLe (listSumQ ((sortQ xs).map (fun a => listSumQ ((sortQ xs).map (fun b => qMin a b)))))
                     (listSumQ ((sortQ xs).map (fun a => listSumQ (xs.map (fun b => qMin a b))))) := by
        apply listSumQ_mono (by rw [List.length_map, List.length_map])
        intro i hi; simp only [List.get_eq_getElem, List.getElem_map]
        exact qLe_of_qEq (sortQ_sum_map (fun b => qMin _ b) xs)
      unfold qLe at hm1 hm2; unfold qEq; omega
    exact qEq_trans h1 h2
  -- Helper: pull `qDivPow2` out of outer `coinAvgQ`!
  have hdiv_listSum : ∀ (k : Nat) (l : List Q),
      qEq (listSumQ (l.map (fun x => qDivPow2 x k))) (qDivPow2 (listSumQ l) k) := by
    intro k l; induction l with
    | nil =>
      simp only [List.map, listSumQ]
      unfold qEq qDivPow2 qZero qOfInt; simp
    | cons x xs ih =>
      simp only [List.map_cons, listSumQ]
      have s1 := qAdd_congr (qEq_refl (qDivPow2 x k)) ih
      have hdiv_add : ∀ a b : Q, qEq (qAdd (qDivPow2 a k) (qDivPow2 b k)) (qDivPow2 (qAdd a b) k) := by
        intro a b; unfold qEq qDivPow2 qAdd; simp only [Int.ofNat_mul, Int.add_mul]
        have e1 : a.num * ↑b.den * (↑a.den * ↑(pow2 k) * (↑b.den * ↑(pow2 k))) =
                  a.num * (↑b.den * ↑(pow2 k)) * (↑a.den * ↑b.den * ↑(pow2 k)) := by
          calc a.num * ↑b.den * (↑a.den * ↑(pow2 k) * (↑b.den * ↑(pow2 k)))
              = a.num * (↑b.den * (↑a.den * ↑(pow2 k) * ↑b.den)) * ↑(pow2 k) := by simp only [Int.mul_assoc]
            _ = a.num * (↑b.den * (↑(pow2 k) * (↑a.den * ↑b.den))) * ↑(pow2 k) := by
                rw [Int.mul_comm (↑a.den) (↑(pow2 k)), Int.mul_assoc (↑(pow2 k)) (↑a.den) (↑b.den)]
            _ = a.num * (↑b.den * ↑(pow2 k)) * (↑a.den * ↑b.den * ↑(pow2 k)) := by simp only [Int.mul_assoc]
        have e2 : b.num * ↑a.den * (↑a.den * ↑(pow2 k) * (↑b.den * ↑(pow2 k))) =
                  b.num * (↑a.den * ↑(pow2 k)) * (↑a.den * ↑b.den * ↑(pow2 k)) := by
          calc b.num * ↑a.den * (↑a.den * ↑(pow2 k) * (↑b.den * ↑(pow2 k)))
              = b.num * (↑a.den * (↑a.den * ↑(pow2 k) * ↑b.den)) * ↑(pow2 k) := by simp only [Int.mul_assoc]
            _ = b.num * (↑a.den * (↑(pow2 k) * (↑a.den * ↑b.den))) * ↑(pow2 k) := by
                rw [Int.mul_comm (↑a.den) (↑(pow2 k)), Int.mul_assoc (↑(pow2 k)) (↑a.den) (↑b.den)]
            _ = b.num * (↑a.den * ↑(pow2 k)) * (↑a.den * ↑b.den * ↑(pow2 k)) := by simp only [Int.mul_assoc]
        omega
      exact qEq_trans s1 (hdiv_add x (listSumQ xs))
  -- Double sum `∑_{x ∈ l} ∑_{y ∈ l} min(F x, F y)` scales identically to `doubleMinAvgQ`!
  have hdbl_le_iff : ∀ (k : Nat) (F G : CoinSpace → Q),
      qLe (doubleMinAvgQ k G) (doubleMinAvgQ k F) ↔
      qLe (listSumQ (((allPrefixes k).map G).map (fun a => listSumQ (((allPrefixes k).map G).map (fun b => qMin a b)))))
          (listSumQ (((allPrefixes k).map F).map (fun a => listSumQ (((allPrefixes k).map F).map (fun b => qMin a b))))) := by
    intro k F G
    unfold doubleMinAvgQ coinAvgQ coinSumQ
    rw [qDivPow2_le_iff]
    have hmap : ∀ H : CoinSpace → Q,
        (allPrefixes k).map (fun ω₁ => qDivPow2 (listSumQ ((allPrefixes k).map (fun ω₂ => qMin (H ω₁) (H ω₂)))) k) =
        (((allPrefixes k).map H).map (fun a => listSumQ (((allPrefixes k).map H).map (fun b => qMin a b)))).map (fun x => qDivPow2 x k) := by
      intro H; rw [List.map_map, List.map_map]
      congr 1; funext ω₁; dsimp only [Function.comp]; rw [List.map_map]; rfl
    rw [hmap F, hmap G, qLe_congr (hdiv_listSum k _) (hdiv_listSum k _), qDivPow2_le_iff]
  -- P4: `ePref R A B → count(A)² ≥ count(B)² → count(A) ≥ count(B)`, then `fsd_sorted_pointwise`!
  have h4 : W.P4_CumDom R := by
    intro f g ⟨kf, hkf⟩ ⟨kg, hkg⟩ hcum
    let k := Nat.max kf kg
    have df : DependsOn k f := dep_mono hkf (Nat.le_max_left kf kg)
    have dg : DependsOn k g := dep_mono hkg (Nat.le_max_right kf kg)
    -- Helper: double sum of `(a on P, b off P)` equals `repAdd (c^2) a + repAdd (N^2 - c^2) b`!
    have hbet_dbl : ∀ (P : CoinSpace → Prop) (a b : Q), qLt b a →
        let l := allPrefixes k
        let h := fun ω => @ite Q (P ω) (Classical.propDecidable _) a b
        qEq (listSumQ ((l.map h).map (fun x => listSumQ ((l.map h).map (fun y => qMin x y)))))
            (qAdd (repAdd (countPred P l * countPred P l) a)
                  (repAdd (l.length * l.length - countPred P l * countPred P l) b)) := by
      intro P a b hlt l h
      -- Flatten `l × l` via induction on outer list `l₁`!
      have hmin_eq : ∀ ω₁ ω₂, qMin (h ω₁) (h ω₂) = @ite Q (P ω₁ ∧ P ω₂) (Classical.propDecidable _) a b := by
        intro ω₁ ω₂; dsimp only [h]
        by_cases p1 : P ω₁ <;> by_cases p2 : P ω₂
        · rw [if_pos p1, if_pos p2, if_pos ⟨p1, p2⟩]; unfold qMin; rw [if_pos (qLe_refl a)]
        · rw [if_pos p1, if_neg p2, if_neg (fun hp => p2 hp.2)]; unfold qMin; rw [if_neg ((qLt_iff_not_qLe _ _).1 hlt)]
        · rw [if_neg p1, if_pos p2, if_neg (fun hp => p1 hp.1)]; unfold qMin; rw [if_pos (qLe_of_qLt hlt)]
        · rw [if_neg p1, if_neg p2, if_neg (fun hp => p1 hp.1)]; unfold qMin; rw [if_pos (qLe_refl b)]
      -- Prove for ANY `l₁ l₂ : List CoinSpace`:
      have haux : ∀ (l₁ l₂ : List CoinSpace),
          qEq (listSumQ (l₁.map (fun ω₁ => listSumQ (l₂.map (fun ω₂ => qMin (h ω₁) (h ω₂))))))
              (qAdd (repAdd (countPred P l₁ * countPred P l₂) a)
                    (repAdd (l₁.length * l₂.length - countPred P l₁ * countPred P l₂) b)) := by
        intro l₁ l₂; induction l₁ with
        | nil => simp only [List.map, listSumQ, countPred, List.length, Nat.zero_mul, Nat.zero_sub, repAdd]
                 exact qEq_symm (qAdd_zero_right qZero)
        | cons x xs ih =>
          simp only [List.map_cons, listSumQ, countPred, List.length_cons]
          have hle1 := countPred_le_len P xs; have hle2 := countPred_le_len P l₂
          by_cases hx : P x
          · rw [if_pos hx]
            have hrow : qEq (listSumQ (l₂.map (fun ω₂ => qMin (h x) (h ω₂))))
                            (qAdd (repAdd (countPred P l₂) a) (repAdd (l₂.length - countPred P l₂) b)) := by
              have hmap : l₂.map (fun ω₂ => qMin (h x) (h ω₂)) =
                          l₂.map (fun ω₂ => @ite Q (P ω₂) (Classical.propDecidable _) a b) := by
                congr 1; funext ω₂; rw [hmin_eq x ω₂]
                by_cases p2 : P ω₂
                · rw [if_pos ⟨hx, p2⟩, if_pos p2]
                · rw [if_neg (fun hp => p2 hp.2), if_neg p2]
              rw [hmap]; exact listSumQ_bet_eq P a b l₂
            have hprod1 : (1 + countPred P xs) * countPred P l₂ = countPred P l₂ + countPred P xs * countPred P l₂ := by
              rw [Nat.add_mul, Nat.one_mul]
            have hprod2 : (xs.length + 1) * l₂.length - (1 + countPred P xs) * countPred P l₂ =
                          (l₂.length - countPred P l₂) + (xs.length * l₂.length - countPred P xs * countPred P l₂) := by
              have h1 : countPred P xs * countPred P l₂ ≤ xs.length * l₂.length := Nat.mul_le_mul hle1 hle2
              rw [Nat.add_mul xs.length 1 l₂.length, Nat.one_mul, hprod1]; omega
            rw [hprod2, hprod1]
            have s1 := qAdd_congr hrow ih
            have rA := repAdd_add (countPred P l₂) (countPred P xs * countPred P l₂) a
            have rB := repAdd_add (l₂.length - countPred P l₂) (xs.length * l₂.length - countPred P xs * countPred P l₂) b
            have swap4 : ∀ p q r s : Q, qEq (qAdd (qAdd p q) (qAdd r s)) (qAdd (qAdd p r) (qAdd q s)) := by
              intro p q r s
              have t1 := qAdd_assoc p q (qAdd r s)
              have t2 := qAdd_congr (qEq_refl p) (qEq_symm (qAdd_assoc q r s))
              have t3 := qAdd_congr (qEq_refl p) (qAdd_congr (qAdd_comm q r) (qEq_refl s))
              have t4 := qAdd_congr (qEq_refl p) (qAdd_assoc r q s)
              have t5 := qEq_symm (qAdd_assoc p r (qAdd q s))
              exact qEq_trans t1 (qEq_trans t2 (qEq_trans t3 (qEq_trans t4 t5)))
            exact qEq_trans s1 (qEq_trans (swap4 _ _ _ _) (qAdd_congr rA.symm rB.symm))
          · rw [if_neg hx]
            have hrow : qEq (listSumQ (l₂.map (fun ω₂ => qMin (h x) (h ω₂)))) (repAdd l₂.length b) := by
              have hmap : l₂.map (fun ω₂ => qMin (h x) (h ω₂)) = l₂.map (fun _ => b) := by
                congr 1; funext ω₂; rw [hmin_eq x ω₂, if_neg (fun hp => hx hp.1)]
              rw [hmap]
              have hrep : ∀ ys : List CoinSpace, qEq (listSumQ (ys.map (fun _ => b))) (repAdd ys.length b) := by
                intro ys; induction ys with
                | nil => exact qEq_refl qZero
                | cons _ tl iht => simp only [List.map_cons, listSumQ, List.length_cons]
                                   change qEq (qAdd b _) (qAdd b (repAdd tl.length b))
                                   exact qAdd_congr (qEq_refl b) iht
              exact hrep l₂
            have hprod1 : (0 + countPred P xs) * countPred P l₂ = countPred P xs * countPred P l₂ := by simp
            have hprod2 : (xs.length + 1) * l₂.length - (0 + countPred P xs) * countPred P l₂ =
                          l₂.length + (xs.length * l₂.length - countPred P xs * countPred P l₂) := by
              have h1 : countPred P xs * countPred P l₂ ≤ xs.length * l₂.length := Nat.mul_le_mul hle1 hle2
              rw [Nat.add_mul xs.length 1 l₂.length, Nat.one_mul, hprod1]; omega
            rw [hprod2, hprod1]
            have s1 := qAdd_congr hrow ih
            have rB := repAdd_add l₂.length (xs.length * l₂.length - countPred P xs * countPred P l₂) b
            have s2 := qEq_symm (qAdd_assoc (repAdd l₂.length b) (repAdd (countPred P xs * countPred P l₂) a)
              (repAdd (xs.length * l₂.length - countPred P xs * countPred P l₂) b))
            have s3 := qAdd_congr (qAdd_comm (repAdd l₂.length b) (repAdd (countPred P xs * countPred P l₂) a))
              (qEq_refl (repAdd (xs.length * l₂.length - countPred P xs * countPred P l₂) b))
            have s4 := qAdd_assoc (repAdd (countPred P xs * countPred P l₂) a) (repAdd l₂.length b)
              (repAdd (xs.length * l₂.length - countPred P xs * countPred P l₂) b)
            exact qEq_trans s1 (qEq_trans s2 (qEq_trans s3 (qEq_trans s4 (qAdd_congr (qEq_refl _) rB.symm))))
      have hrewrite : (l.map h).map (fun x => listSumQ ((l.map h).map (fun y => qMin x y))) =
                      l.map (fun ω₁ => listSumQ (l.map (fun ω₂ => qMin (h ω₁) (h ω₂)))) := by
        rw [List.map_map]; congr 1; funext ω₁; change listSumQ ((l.map h).map (fun y => qMin (h ω₁) y)) = _; rw [List.map_map]; rfl
      rw [hrewrite]; exact haux l l
    have hdom : ∀ t : Q, countGeQ t ((allPrefixes k).map (fun ω => (g ω).val)) ≤
                         countGeQ t ((allPrefixes k).map (fun ω => (f ω).val)) := by
      intro t
      let E : QUnit → Prop := fun q => qLe t q.val
      have hE : W.IsCumSet R E := fun α β hα hβα => qLe_trans hα ((hc_iff β α).1 hβα)
      let ⟨α, β, hαβ, hbet⟩ := hcum E hE
      have hltαβ : qLt β.val α.val := (qLt_iff_not_qLe _ _).2 (fun h => hαβ.2 ((hc_iff β α).2 h))
      have dA : DependsOn k (fun ω => qLe t (f ω).val) := dep_comp (fun x : QUnit => qLe t x.val) df
      have dB : DependsOn k (fun ω => qLe t (g ω).val) := dep_comp (fun x : QUnit => qLe t x.val) dg
      have dsA : DependsOn k (W.splice (W.constAct α) (fun ω => qLe t (f ω).val) (W.constAct β)) :=
        dep_mono (dep_splice (dep_const α) (dep_const β) dA)
          (Nat.max_le.2 ⟨Nat.zero_le k, Nat.max_le.2 ⟨Nat.zero_le k, Nat.le_refl k⟩⟩)
      have dsB : DependsOn k (W.splice (W.constAct α) (fun ω => qLe t (g ω).val) (W.constAct β)) :=
        dep_mono (dep_splice (dep_const α) (dep_const β) dB)
          (Nat.max_le.2 ⟨Nat.zero_le k, Nat.max_le.2 ⟨Nat.zero_le k, Nat.le_refl k⟩⟩)
      have hbet' : qLe (doubleMinAvgQ k (fun ω => (W.splice (W.constAct α) (fun s => qLe t (g s).val) (W.constAct β) ω).val))
                       (doubleMinAvgQ k (fun ω => (W.splice (W.constAct α) (fun s => qLe t (f s).val) (W.constAct β) ω).val)) :=
        (qLe_congr (valConvexCEU_eq dsB) (valConvexCEU_eq dsA)).1 hbet
      rw [hdbl_le_iff] at hbet'
      have hmapA : (fun ω : CoinSpace => (W.splice (W.constAct α) (fun s => qLe t (f s).val) (W.constAct β) ω).val) =
                   (fun ω : CoinSpace => @ite Q (qLe t (f ω).val) (Classical.propDecidable _) α.val β.val) := by
        funext ω; by_cases h : qLe t (f ω).val
        · rw [W.splice_pos _ _ _ h, if_pos h]; rfl
        · rw [W.splice_neg _ _ _ h, if_neg h]; rfl
      have hmapB : (fun ω : CoinSpace => (W.splice (W.constAct α) (fun s => qLe t (g s).val) (W.constAct β) ω).val) =
                   (fun ω : CoinSpace => @ite Q (qLe t (g ω).val) (Classical.propDecidable _) α.val β.val) := by
        funext ω; by_cases h : qLe t (g ω).val
        · rw [W.splice_pos _ _ _ h, if_pos h]; rfl
        · rw [W.splice_neg _ _ _ h, if_neg h]; rfl
      rw [hmapA, hmapB] at hbet'
      have hbet'' := (qLe_congr (hbet_dbl _ α.val β.val hltαβ) (hbet_dbl _ α.val β.val hltαβ)).1 hbet'
      rw [← countPred_ge_eq_countGeQ, ← countPred_ge_eq_countGeQ]
      apply Classical.byContradiction; intro hnot
      let cA := countPred (fun ω => qLe t (f ω).val) (allPrefixes k)
      let cB := countPred (fun ω => qLe t (g ω).val) (allPrefixes k)
      have hsq_lt : cA * cA < cB * cB := by
        have h1 : cA < cB := Nat.lt_of_not_ge hnot
        have h2 : cA * cA ≤ cA * cB := Nat.mul_le_mul_left cA (Nat.le_of_lt h1)
        have h3 : cA * cB < cB * cB := Nat.mul_lt_mul_of_pos_right h1 (by omega)
        omega
      have hleB := countPred_le_len (fun ω => qLe t (g ω).val) (allPrefixes k)
      have hsq_le : cB * cB ≤ (allPrefixes k).length * (allPrefixes k).length := Nat.mul_le_mul hleB hleB
      let d := cB * cB - cA * cA - 1
      have hBeq : cB * cB = cA * cA + (d + 1) := by omega
      have hArem : (allPrefixes k).length * (allPrefixes k).length - cA * cA =
                   (d + 1) + ((allPrefixes k).length * (allPrefixes k).length - cB * cB) := by omega
      have hbet3 : qLe (qAdd (repAdd (cA * cA + (d + 1)) α.val) (repAdd ((allPrefixes k).length * (allPrefixes k).length - cB * cB) β.val))
                       (qAdd (repAdd (cA * cA) α.val) (repAdd ((d + 1) + ((allPrefixes k).length * (allPrefixes k).length - cB * cB)) β.val)) := by
        rw [← hBeq, ← hArem]; exact hbet''
      have r1 := qAdd_congr (repAdd_add (cA * cA) (d + 1) α.val) (qEq_refl (repAdd ((allPrefixes k).length * (allPrefixes k).length - cB * cB) β.val))
      have r2 := qAdd_assoc (repAdd (cA * cA) α.val) (repAdd (d + 1) α.val) (repAdd ((allPrefixes k).length * (allPrefixes k).length - cB * cB) β.val)
      have r3 := qAdd_congr (qEq_refl (repAdd (cA * cA) α.val)) (repAdd_add (d + 1) ((allPrefixes k).length * (allPrefixes k).length - cB * cB) β.val)
      have hlt_rhs := qAdd_strict_right (qLe_refl (repAdd (cA * cA) α.val))
        (qAdd_strict_left (repAdd_strict hltαβ d) (qLe_refl (repAdd ((allPrefixes k).length * (allPrefixes k).length - cB * cB) β.val)))
      have hlt_full := qLt_of_le_of_lt (qLe_of_qEq r3) (qLt_of_lt_of_le hlt_rhs (qLe_of_qEq (qEq_symm (qEq_trans r1 r2))))
      exact (qLt_iff_not_qLe _ _).1 hlt_full hbet3
    -- Now `fsd_sorted_pointwise` immediately gives `doubleMinAvgQ k g ≤ doubleMinAvgQ k f`!
    change qLe (valConvexCEU g) (valConvexCEU f)
    rw [qLe_congr (valConvexCEU_eq dg) (valConvexCEU_eq df), hdbl_le_iff]
    rw [qLe_congr (hdbl_sort _) (hdbl_sort _)]
    have hpt := fsd_sorted_pointwise (xs := (allPrefixes k).map (fun ω : CoinSpace => (f ω).val))
      (ys := (allPrefixes k).map (fun ω : CoinSpace => (g ω).val))
      (by rw [List.length_map, List.length_map]) hdom
    have hlenS : (sortQ ((allPrefixes k).map (fun ω : CoinSpace => (g ω).val))).length =
                 (sortQ ((allPrefixes k).map (fun ω : CoinSpace => (f ω).val))).length := by
      rw [sortQ_len, sortQ_len, List.length_map, List.length_map]
    apply listSumQ_mono (by rw [List.length_map, List.length_map, hlenS])
    intro i hi; rw [List.length_map] at hi; simp only [List.get_eq_getElem, List.getElem_map]
    apply listSumQ_mono (by rw [List.length_map, List.length_map, hlenS])
    intro j hj; rw [List.length_map] at hj; simp only [List.get_eq_getElem, List.getElem_map]
    exact qMin_mono (hpt i hi) (hpt j hj)
  -- P3: `P3a` directly from Theorem 1A (NO P2 needed!), and `P3b` directly from strict positivity of `doubleMinAvgQ`!
  have h3a : W.P3a_WeakMono R :=
    W.P3a_from_preorder_P4_P5three_P7step3 (W.P1_refl_of_complete h1.1) h1.2 hmeas h4 h53 (W.P7_implies_P7_Step3 h7)
  have h3b : W.P3b_StrictUAMono R := by
    intro A f α β ⟨kA, hkA⟩ hnn ⟨kf, hkf⟩ hbet
    rw [hc_iff]; apply Classical.byContradiction; intro hnot
    have hlt : qLt α.val β.val := (qLt_iff_not_qLe _ _).2 hnot
    -- If `A` is empty, `A` is null, contradicting `hnn`!
    have hAne : ∃ ω, A ω := by
      apply Classical.byContradiction; intro hemp
      apply hnn; intro g1 g2 h _ _ _
      have heq : W.splice g1 A h = W.splice g2 A h := funext (fun ω => by
        rw [W.splice_neg _ _ _ (fun ha => hemp ⟨ω, ha⟩), W.splice_neg _ _ _ (fun ha => hemp ⟨ω, ha⟩)])
      rw [heq]; exact ⟨qLe_refl _, qLe_refl _⟩
    let ⟨ω0, hA0⟩ := hAne
    let k := Nat.max kA kf
    have dA := dep_mono hkA (Nat.le_max_left kA kf)
    have df := dep_mono hkf (Nat.le_max_right kA kf)
    have d1 : DependsOn k (W.splice (W.constAct α) A f) :=
      dep_mono (dep_splice (dep_const α) df dA)
        (Nat.max_le.2 ⟨Nat.zero_le k, Nat.max_le.2 ⟨Nat.le_refl k, Nat.le_refl k⟩⟩)
    have d2 : DependsOn k (W.splice (W.constAct β) A f) :=
      dep_mono (dep_splice (dep_const β) df dA)
        (Nat.max_le.2 ⟨Nat.zero_le k, Nat.max_le.2 ⟨Nat.le_refl k, Nat.le_refl k⟩⟩)
    change qLe (valConvexCEU (W.splice (W.constAct β) A f)) (valConvexCEU (W.splice (W.constAct α) A f)) at hbet
    rw [qLe_congr (valConvexCEU_eq d2) (valConvexCEU_eq d1)] at hbet
    have hstrict : qLt (doubleMinAvgQ k (fun ω => (W.splice (W.constAct α) A f ω).val))
                       (doubleMinAvgQ k (fun ω => (W.splice (W.constAct β) A f ω).val)) := by
      unfold doubleMinAvgQ
      have hpt : ∀ ω, qLe (W.splice (W.constAct α) A f ω).val (W.splice (W.constAct β) A f ω).val := fun ω => by
        by_cases ha : A ω
        · rw [W.splice_pos _ _ _ ha, W.splice_pos _ _ _ ha]; exact qLe_of_qLt hlt
        · rw [W.splice_neg _ _ _ ha, W.splice_neg _ _ _ ha]; exact qLe_refl _
      apply coinAvgQ_strict_mono
        (fun ωa ωb heq => by rw [d1 ωa ωb heq])
        (fun ωa ωb heq => by rw [d2 ωa ωb heq])
        (fun ω₁ => coinAvgQ_mono (fun ω₂ => qMin_mono (hpt ω₁) (hpt ω₂)))
      refine ⟨ω0, coinAvgQ_strict_mono
        (dep_comp (fun x : QUnit => qMin (W.splice (W.constAct α) A f ω0).val x.val) d1)
        (dep_comp (fun x : QUnit => qMin (W.splice (W.constAct β) A f ω0).val x.val) d2)
        (fun ω₂ => qMin_mono (hpt ω0) (hpt ω₂)) ⟨ω0, ?_⟩⟩
      rw [W.splice_pos _ _ _ hA0, W.splice_pos _ _ _ hA0]
      unfold qMin; rw [if_pos (qLe_refl _), if_pos (qLe_refl _)]; exact hlt
    exact (qLt_iff_not_qLe _ _).1 hstrict hbet
  -- P6: Changing `f` on `coinCell m j` changes `doubleMinAvgQ` by at most `2 / 2^m`!
  have h6 : W.P6_Fineness R := by
    intro α f g ⟨kf, hkf⟩ _
    have hchange : ∀ (m : Nat) (j : Fin (pow2 m)),
        let h := W.splice (W.constAct α) (coinCell m j) f
        qLe (valConvexCEU f) (qAdd (valConvexCEU h) (qAdd (qInvPow2 m) (qInvPow2 m))) ∧
        qLe (valConvexCEU h) (qAdd (valConvexCEU f) (qAdd (qInvPow2 m) (qInvPow2 m))) := by
      intro m j h
      let k := Nat.max kf m
      have df' := dep_mono hkf (Nat.le_max_left kf m)
      have dh' : DependsOn k h := dep_mono (dep_splice (dep_const α) hkf (dep_coinCell m j))
        (Nat.max_le.2 ⟨Nat.zero_le k, Nat.max_le.2 ⟨Nat.le_max_left kf m, Nat.le_max_right kf m⟩⟩)
      have hmid : ∀ A B : CoinSpace → QUnit, DependsOn k A → DependsOn k B →
          (∀ ω, ¬ coinCell m j ω → A ω = B ω) →
          qLe (doubleMinAvgQ k (fun ω => (A ω).val))
              (qAdd (doubleMinAvgQ k (fun ω => (B ω).val)) (qAdd (qInvPow2 m) (qInvPow2 m))) := by
        intro A B dA dB hag
        have hmin01 : ∀ x y : QUnit, qLe qZero (qMin x.val y.val) ∧ qLe (qMin x.val y.val) qOne := fun x y => by
          unfold qMin; split
          · exact x.property
          · exact y.property
        have s1' := (coinAvgQ_change_on_cell (k := k) (m := m) (j := j)
          (F := fun ω₁ => coinAvgQ k (fun ω₂ => qMin (A ω₁).val (A ω₂).val))
          (G := fun ω₁ => coinAvgQ k (fun ω₂ => qMin (B ω₁).val (A ω₂).val))
          (fun ωa ωb heq => by dsimp only []; rw [dA ωa ωb heq])
          (fun ωa ωb heq => by dsimp only []; rw [dB ωa ωb heq])
          (fun ω₁ => coinAvgQ_01 (fun ω₂ => hmin01 (A ω₁) (A ω₂)))
          (fun ω₁ => coinAvgQ_01 (fun ω₂ => hmin01 (B ω₁) (A ω₂)))
          (fun ω₁ hnc => by dsimp only []; rw [hag ω₁ hnc])).1
        -- Step 2: for EACH fixed `ω₁`, change inner `A ω₂` to `B ω₂` → error `≤ 1/2^m`!
        have s2_pt : ∀ ω₁, qLe (coinAvgQ k (fun ω₂ => qMin (B ω₁).val (A ω₂).val))
                               (qAdd (coinAvgQ k (fun ω₂ => qMin (B ω₁).val (B ω₂).val)) (qInvPow2 m)) :=
          fun ω₁ => (coinAvgQ_change_on_cell (k := k) (m := m) (j := j)
            (dep_comp (fun x : QUnit => qMin (B ω₁).val x.val) dA)
            (dep_comp (fun x : QUnit => qMin (B ω₁).val x.val) dB)
            (fun ω₂ => hmin01 (B ω₁) (A ω₂)) (fun ω₂ => hmin01 (B ω₁) (B ω₂))
            (fun ω₂ hnc => by dsimp only []; rw [hag ω₂ hnc])).1
        have s2 : qLe (coinAvgQ k (fun ω₁ => coinAvgQ k (fun ω₂ => qMin (B ω₁).val (A ω₂).val)))
                      (qAdd (doubleMinAvgQ k (fun ω => (B ω).val)) (qInvPow2 m)) := by
          have m1 := coinAvgQ_mono (k := k) s2_pt
          have m2 := coinAvgQ_add (k := k) (fun ω₁ => coinAvgQ k (fun ω₂ => qMin (B ω₁).val (B ω₂).val)) (fun _ => qInvPow2 m)
          have m3 := qAdd_congr (qEq_refl (doubleMinAvgQ k (fun ω => (B ω).val))) (coinAvgQ_const k (qInvPow2 m))
          exact qLe_trans m1 (qLe_of_qEq (qEq_trans m2 m3))
        exact qLe_trans s1' (qLe_trans (qAdd_mono s2 (qLe_refl _)) (qLe_of_qEq (qAdd_assoc _ _ _)))
      constructor
      · rw [qLe_congr (valConvexCEU_eq df') (qAdd_congr (valConvexCEU_eq dh') (qEq_refl _))]
        exact hmid f h df' dh' (fun ω hnc => by dsimp only [h]; rw [W.splice_neg _ _ _ hnc])
      · rw [qLe_congr (valConvexCEU_eq dh') (qAdd_congr (valConvexCEU_eq df') (qEq_refl _))]
        exact hmid h f dh' df' (fun ω hnc => by dsimp only [h]; rw [W.splice_neg _ _ _ hnc])
    constructor
    · intro hfg
      have hlt : qLt (valConvexCEU g) (valConvexCEU f) := (qLt_iff_not_qLe _ _).2 hfg.2
      let ⟨m, hm⟩ := exists_two_invPow2_lt hlt
      refine ⟨pow2 m, coinCell m, ⟨fun j => ⟨m, dep_coinCell m j⟩, coinCell_cover m, coinCell_disjoint m⟩, fun j => ?_⟩
      have hgt : qLt (valConvexCEU g) (valConvexCEU (W.splice (W.constAct α) (coinCell m j) f)) := by
        rw [qLt_iff_not_qLe]; intro hle
        exact (qLt_iff_not_qLe _ _).1 hm (qLe_trans (hchange m j).1 (qAdd_mono hle (qLe_refl _)))
      exact ⟨qLe_of_qLt hgt, (qLt_iff_not_qLe _ _).1 hgt⟩
    · intro hgf
      have hlt : qLt (valConvexCEU f) (valConvexCEU g) := (qLt_iff_not_qLe _ _).2 hgf.2
      let ⟨m, hm⟩ := exists_two_invPow2_lt hlt
      refine ⟨pow2 m, coinCell m, ⟨fun j => ⟨m, dep_coinCell m j⟩, coinCell_cover m, coinCell_disjoint m⟩, fun j => ?_⟩
      have hgt : qLt (valConvexCEU (W.splice (W.constAct α) (coinCell m j) f)) (valConvexCEU g) :=
        qLt_of_le_of_lt (hchange m j).2 hm
      exact ⟨qLe_of_qLt hgt, (qLt_iff_not_qLe _ _).1 hgt⟩
  -- ¬ P2: `A = {ω | ω 0 = false}` (`μ = 1/2`), `f = 1_{ω 0 = false ∧ ω 1 = false}`, `g = (1/4) on A`,
  -- `h = 0`, `h' = 1`: `V(f A h) = 1/16 = V(g A h)`, yet `V(f A h') = 9/16 > 7/16 = V(g A h')`!
  have hnot2 : ¬ W.P2_UnambigSTP R := by
    intro h2
    let A : CoinSpace → Prop := fun ω => ω 0 = false
    let f : CoinSpace → QUnit := fun ω => if ω 0 = false ∧ ω 1 = false then quOne else quZero
    let g : CoinSpace → QUnit := fun ω => if ω 0 = false then quQuarter else quZero
    let h := W.constAct quZero
    let h' := W.constAct quOne
    have dA : DependsOn 1 A := fun ω₁ ω₂ heq => by dsimp only [A]; rw [heq 0 Nat.zero_lt_one]
    have df : DependsOn 2 f := fun ω₁ ω₂ heq => by dsimp only [f]; rw [heq 0 (by omega), heq 1 (by omega)]
    have dg : DependsOn 1 g := fun ω₁ ω₂ heq => by dsimp only [g]; rw [heq 0 Nat.zero_lt_one]
    have d1 : DependsOn 2 (W.splice f A h) :=
      dep_mono (dep_splice df (dep_const quZero) dA) (by decide)
    have d2 : DependsOn 2 (W.splice g A h) :=
      dep_mono (dep_splice dg (dep_const quZero) dA) (by decide)
    have d3 : DependsOn 2 (W.splice f A h') :=
      dep_mono (dep_splice df (dep_const quOne) dA) (by decide)
    have d4 : DependsOn 2 (W.splice g A h') :=
      dep_mono (dep_splice dg (dep_const quOne) dA) (by decide)
    have e1 : qEq (valConvexCEU (W.splice f A h)) ⟨1, 16, by omega⟩ := by
      have hv := valConvexCEU_eq d1
      have hsp : ∀ ω, (W.splice f A h ω).val = (if ω 0 = false ∧ ω 1 = false then qOne else qZero) := fun ω => by
        by_cases ha : A ω
        · rw [W.splice_pos _ _ _ ha]; dsimp only [f]; split <;> rfl
        · rw [W.splice_neg _ _ _ ha]; rw [if_neg (fun hp => ha hp.1)]; rfl
      have hfn : (fun ω : CoinSpace => (W.splice f A h ω).val) = (fun ω : CoinSpace => if ω 0 = false ∧ ω 1 = false then qOne else qZero) := funext hsp
      rw [hfn] at hv
      have hc : qEq (doubleMinAvgQ 2 (fun ω => if ω 0 = false ∧ ω 1 = false then qOne else qZero)) ⟨1, 16, by omega⟩ := by
        unfold doubleMinAvgQ coinAvgQ coinSumQ allPrefixes listSumQ; dsimp only [consBit, List.map, List.append]; decide
      exact qEq_trans hv hc
    have e2 : qEq (valConvexCEU (W.splice g A h)) ⟨1, 16, by omega⟩ := by
      have hv := valConvexCEU_eq d2
      have hfn : (fun ω : CoinSpace => (W.splice g A h ω).val) = (fun ω : CoinSpace => if ω 0 = false then quQuarter.val else qZero) := funext (fun ω => by
        by_cases ha : A ω
        · rw [W.splice_pos _ _ _ ha]; dsimp only [g]; rw [if_pos ha, if_pos ha]
        · rw [W.splice_neg _ _ _ ha]; rw [if_neg ha]; rfl)
      rw [hfn] at hv
      have hc : qEq (doubleMinAvgQ 2 (fun ω => if ω 0 = false then quQuarter.val else qZero)) ⟨1, 16, by omega⟩ := by
        unfold doubleMinAvgQ coinAvgQ coinSumQ allPrefixes listSumQ; dsimp only [consBit, List.map, List.append]; decide
      exact qEq_trans hv hc
    have e3 : qEq (valConvexCEU (W.splice f A h')) ⟨9, 16, by omega⟩ := by
      have hv := valConvexCEU_eq d3
      have hfn : (fun ω : CoinSpace => (W.splice f A h' ω).val) = (fun ω : CoinSpace => if ω 0 = false then (if ω 1 = false then qOne else qZero) else qOne) :=
        funext (fun ω => by
          by_cases ha : A ω
          · rw [W.splice_pos _ _ _ ha]; dsimp only [f]; rw [if_pos ha]
            by_cases h1' : ω 1 = false
            · rw [if_pos ⟨ha, h1'⟩, if_pos h1']; rfl
            · rw [if_neg (fun hp => h1' hp.2), if_neg h1']; rfl
          · rw [W.splice_neg _ _ _ ha, if_neg ha]; rfl)
      rw [hfn] at hv
      have hc : qEq (doubleMinAvgQ 2 (fun ω => if ω 0 = false then (if ω 1 = false then qOne else qZero) else qOne)) ⟨9, 16, by omega⟩ := by
        unfold doubleMinAvgQ coinAvgQ coinSumQ allPrefixes listSumQ; dsimp only [consBit, List.map, List.append]; decide
      exact qEq_trans hv hc
    have e4 : qEq (valConvexCEU (W.splice g A h')) ⟨7, 16, by omega⟩ := by
      have hv := valConvexCEU_eq d4
      have hfn : (fun ω : CoinSpace => (W.splice g A h' ω).val) = (fun ω : CoinSpace => if ω 0 = false then quQuarter.val else qOne) := funext (fun ω => by
        by_cases ha : A ω
        · rw [W.splice_pos _ _ _ ha]; dsimp only [g]; rw [if_pos ha, if_pos ha]
        · rw [W.splice_neg _ _ _ ha, if_neg ha]; rfl)
      rw [hfn] at hv
      have hc : qEq (doubleMinAvgQ 2 (fun ω => if ω 0 = false then quQuarter.val else qOne)) ⟨7, 16, by omega⟩ := by
        unfold doubleMinAvgQ coinAvgQ coinSumQ allPrefixes listSumQ; dsimp only [consBit, List.map, List.append]; decide
      exact qEq_trans hv hc
    have hiff := h2 A g f h h' ⟨2, d2⟩ ⟨2, d1⟩ ⟨2, d4⟩ ⟨2, d3⟩
    have hL : R (W.splice g A h) (W.splice f A h) := by
      change qLe (valConvexCEU _) (valConvexCEU _); rw [qLe_congr e1 e2]; decide
    have hR := hiff.1 hL
    change qLe (valConvexCEU _) (valConvexCEU _) at hR
    rw [qLe_congr e3 e4] at hR; exact absurd hR (by decide)
  exact ⟨W, R, h1, hmeas, ⟨h3a, h3b⟩, h4, h53, h6, h7, hnot2⟩

/-! ### Stage 2 — Countermodel 3 (`¬ P4`, keeps `P1, P2, P3, P5_ThreeConseq, P6, P7`) -/

noncomputable def valMaxmin (f : Bool × CoinSpace → QUnit) : Q :=
  @dite Q ((SW_TwoSlice QUnit).isAct f) (Classical.propDecidable _)
    (fun h =>
      let e0 := cylAvg (fun ω => (f (false, ω)).val) (let ⟨k, hk⟩ := h.1; ⟨k, dep_comp Subtype.val hk⟩)
      let e1 := cylAvg (fun ω => (f (true, ω)).val) (let ⟨k, hk⟩ := h.2; ⟨k, dep_comp Subtype.val hk⟩)
      qMin e0 e1)
    (fun _ => qZero)

theorem valMaxmin_eq {f : Bool × CoinSpace → QUnit} {k0 k1 : Nat}
    (h0 : DependsOn k0 (fun ω => f (false, ω))) (h1 : DependsOn k1 (fun ω => f (true, ω))) :
    qEq (valMaxmin f)
        (qMin (coinAvgQ k0 (fun ω => (f (false, ω)).val))
              (coinAvgQ k1 (fun ω => (f (true, ω)).val))) := by
  have hact : (SW_TwoSlice QUnit).isAct f := ⟨⟨k0, h0⟩, ⟨k1, h1⟩⟩
  unfold valMaxmin; rw [dif_pos hact]
  have qMin_congr : ∀ {a a' b b' : Q}, qEq a a' → qEq b b' → qEq (qMin a b) (qMin a' b') := by
    intro a a' b b' ha hb
    have l1 := qMin_mono (qLe_of_qEq ha) (qLe_of_qEq hb)
    have l2 := qMin_mono (qLe_of_qEq ha.symm) (qLe_of_qEq hb.symm)
    unfold qLe at l1 l2; unfold qEq; omega
  exact qMin_congr
    (cylAvg_eq_coinAvgQ _ (dep_comp Subtype.val h0))
    (cylAvg_eq_coinAvgQ _ (dep_comp Subtype.val h1))

theorem valMaxmin_ua {f : Bool × CoinSpace → QUnit} {f₀ : CoinSpace → QUnit} {k : Nat}
    (hf₀ : DependsOn k f₀) (heq : ∀ b ω, f (b, ω) = f₀ ω) :
    qEq (valMaxmin f) (coinAvgQ k (fun ω => (f₀ ω).val)) := by
  have h0 : DependsOn k (fun ω => f (false, ω)) := fun ω₁ ω₂ h => by dsimp only []; rw [heq, heq]; exact hf₀ ω₁ ω₂ h
  have h1 : DependsOn k (fun ω => f (true, ω)) := fun ω₁ ω₂ h => by dsimp only []; rw [heq, heq]; exact hf₀ ω₁ ω₂ h
  have e0 : (fun ω => (f (false, ω)).val) = (fun ω => (f₀ ω).val) := funext (fun ω => by rw [heq])
  have e1 : (fun ω => (f (true, ω)).val) = (fun ω => (f₀ ω).val) := funext (fun ω => by rw [heq])
  have hv := valMaxmin_eq h0 h1
  rw [e0, e1] at hv
  have hmin : qMin (coinAvgQ k (fun ω => (f₀ ω).val)) (coinAvgQ k (fun ω => (f₀ ω).val)) =
              coinAvgQ k (fun ω => (f₀ ω).val) := by unfold qMin; rw [if_pos (qLe_refl _)]
  rw [hmin] at hv; exact hv

/--
**Stage 2 — Countermodel 3 (Independence of `P4`)**:
Gilboa–Schmeidler Maxmin Expected Utility `V(f) = min(E[f(false, ·)], E[f(true, ·)])`
on `SW_TwoSlice QUnit` satisfies `P1, CumMeasurable, P2, P3, P5_ThreeConseq, P6, P7` while violating `P4`.
-/
theorem countermodel_drop_P4 :
    ∃ (W : SWSpace) (R : W.Pref),
      W.P1_WeakOrder R ∧ W.CumMeasurable R ∧ W.P2_UnambigSTP R ∧ W.P3_Full R ∧
      W.P5_ThreeConseq R ∧ W.P6_Fineness R ∧ W.P7_GSW R ∧ ¬ W.P4_CumDom R := by
  let W := SW_TwoSlice QUnit
  let R : W.Pref := fun f g => qLe (valMaxmin g) (valMaxmin f)
  have h1 : W.P1_WeakOrder R :=
    ⟨fun f g _ _ => qLe_total (valMaxmin g) (valMaxmin f),
     fun _ _ _ _ _ _ h12 h23 => qLe_trans h23 h12⟩
  have hmeas : W.CumMeasurable R := SW_TwoSlice_cumMeas QUnit R
  have hval_const : ∀ c : QUnit, qEq (valMaxmin (W.constAct c)) c.val := fun c =>
    qEq_trans (valMaxmin_ua (dep_const c) (fun _ _ => rfl)) (coinAvgQ_const 0 c.val)
  have hc_iff : ∀ α β : QUnit, W.cPref R α β ↔ qLe β.val α.val := fun α β =>
    qLe_congr (hval_const β) (hval_const α)
  have h53 : W.P5_ThreeConseq R :=
    ⟨quOne, quHalf, quZero,
     ⟨(hc_iff quOne quHalf).2 (by decide), fun h => absurd ((hc_iff quHalf quOne).1 h) (by decide)⟩,
     ⟨(hc_iff quHalf quZero).2 (by decide), fun h => absurd ((hc_iff quZero quHalf).1 h) (by decide)⟩⟩
  -- P2: on `F_ua`, `valMaxmin = coinAvgQ`, additive!
  have h2 : W.P2_UnambigSTP R := by
    intro A f g h h' ⟨fa₀, ⟨k1, hk1⟩, e1⟩ ⟨ga₀, ⟨k2, hk2⟩, e2⟩ ⟨fa₀', ⟨k3, hk3⟩, e3⟩ ⟨ga₀', ⟨k4, hk4⟩, e4⟩
    let k := Nat.max (Nat.max k1 k2) (Nat.max k3 k4)
    have d1 := dep_mono hk1 (Nat.le_trans (Nat.le_max_left k1 k2) (Nat.le_max_left (Nat.max k1 k2) (Nat.max k3 k4)))
    have d2 := dep_mono hk2 (Nat.le_trans (Nat.le_max_right k1 k2) (Nat.le_max_left (Nat.max k1 k2) (Nat.max k3 k4)))
    have d3 := dep_mono hk3 (Nat.le_trans (Nat.le_max_left k3 k4) (Nat.le_max_right (Nat.max k1 k2) (Nat.max k3 k4)))
    have d4 := dep_mono hk4 (Nat.le_trans (Nat.le_max_right k3 k4) (Nat.le_max_right (Nat.max k1 k2) (Nat.max k3 k4)))
    have hpt : ∀ ω, qEq (qAdd (fa₀ ω).val (ga₀' ω).val) (qAdd (ga₀ ω).val (fa₀' ω).val) := by
      intro ω; by_cases ha : A (false, ω)
      · have h1' : fa₀ ω = f (false, ω) := by rw [← e1 false ω]; exact W.splice_pos f h A ha
        have h2' : ga₀ ω = g (false, ω) := by rw [← e2 false ω]; exact W.splice_pos g h A ha
        have h3' : fa₀' ω = f (false, ω) := by rw [← e3 false ω]; exact W.splice_pos f h' A ha
        have h4' : ga₀' ω = g (false, ω) := by rw [← e4 false ω]; exact W.splice_pos g h' A ha
        rw [h1', h2', h3', h4']; exact qAdd_comm _ _
      · have h1' : fa₀ ω = h (false, ω) := by rw [← e1 false ω]; exact W.splice_neg f h A ha
        have h2' : ga₀ ω = h (false, ω) := by rw [← e2 false ω]; exact W.splice_neg g h A ha
        have h3' : fa₀' ω = h' (false, ω) := by rw [← e3 false ω]; exact W.splice_neg f h' A ha
        have h4' : ga₀' ω = h' (false, ω) := by rw [← e4 false ω]; exact W.splice_neg g h' A ha
        rw [h1', h2', h3', h4']; exact qEq_refl _
    have havg_eq : qEq (qAdd (coinAvgQ k (fun ω => (fa₀ ω).val)) (coinAvgQ k (fun ω => (ga₀' ω).val)))
                       (qAdd (coinAvgQ k (fun ω => (ga₀ ω).val)) (coinAvgQ k (fun ω => (fa₀' ω).val))) := by
      have hL := coinAvgQ_add (k := k) (fun ω => (fa₀ ω).val) (fun ω => (ga₀' ω).val)
      have hR := coinAvgQ_add (k := k) (fun ω => (ga₀ ω).val) (fun ω => (fa₀' ω).val)
      have m1 := coinAvgQ_mono (k := k) (fun ω => qLe_of_qEq (hpt ω))
      have m2 := coinAvgQ_mono (k := k) (fun ω => qLe_of_qEq (hpt ω).symm)
      have hM : qEq (coinAvgQ k (fun ω => qAdd (fa₀ ω).val (ga₀' ω).val))
                    (coinAvgQ k (fun ω => qAdd (ga₀ ω).val (fa₀' ω).val)) := by
        unfold qLe at m1 m2; unfold qEq; omega
      exact qEq_trans (qEq_symm hL) (qEq_trans hM hR)
    change qLe (valMaxmin _) (valMaxmin _) ↔ qLe (valMaxmin _) (valMaxmin _)
    rw [qLe_congr (valMaxmin_ua d2 e2) (valMaxmin_ua d1 e1),
        qLe_congr (valMaxmin_ua d4 e4) (valMaxmin_ua d3 e3)]
    -- Use `a2 ≤ a1 ↔ a4 ≤ a3` from `havg_eq` directly:
    constructor
    · intro hle
      have s1 := qAdd_mono hle (qLe_refl (coinAvgQ k (fun ω => (fa₀' ω).val)))
      have s2 := qLe_trans (qLe_of_qEq havg_eq) s1
      have s3 := qLe_trans (qLe_of_qEq (qAdd_comm _ _)) (qLe_trans s2 (qLe_of_qEq (qAdd_comm _ _)))
      exact qAdd_cancel_right.1 s3
    · intro hle
      have s1 := qAdd_mono (qLe_refl (coinAvgQ k (fun ω => (fa₀ ω).val))) hle
      have s2 := qLe_trans (qLe_of_qEq (qEq_symm havg_eq)) s1
      exact qAdd_cancel_right.1 s2
  -- P3: pointwise monotonicity for `P3a`, strict positivity on `F_ua` for `P3b`!
  have h3a : W.P3a_WeakMono R := by
    intro A f α β hA hf hαβ
    have hle : qLe β.val α.val := (hc_iff α β).1 hαβ
    let ⟨⟨k0, hk0⟩, ⟨k1, hk1⟩⟩ := W.isAct_splice (W.const_act α) hf hA
    let ⟨⟨k0', hk0'⟩, ⟨k1', hk1'⟩⟩ := W.isAct_splice (W.const_act β) hf hA
    change qLe (valMaxmin _) (valMaxmin _)
    rw [qLe_congr (valMaxmin_eq (dep_mono hk0' (Nat.le_max_right _ _)) (dep_mono hk1' (Nat.le_max_right _ _)))
                  (valMaxmin_eq (dep_mono hk0 (Nat.le_max_left _ _)) (dep_mono hk1 (Nat.le_max_left _ _)))]
    apply qMin_mono
    · apply coinAvgQ_mono; intro ω; by_cases ha : A (false, ω)
      · rw [W.splice_pos _ _ _ ha, W.splice_pos _ _ _ ha]; exact hle
      · rw [W.splice_neg _ _ _ ha, W.splice_neg _ _ _ ha]; exact qLe_refl _
    · apply coinAvgQ_mono; intro ω; by_cases ha : A (true, ω)
      · rw [W.splice_pos _ _ _ ha, W.splice_pos _ _ _ ha]; exact hle
      · rw [W.splice_neg _ _ _ ha, W.splice_neg _ _ _ ha]; exact qLe_refl _
  have h3b : W.P3b_StrictUAMono R := by
    intro A f α β ⟨A₀, ⟨kA, hkA⟩, hiffA⟩ hnn ⟨f₀, ⟨kf, hkf⟩, ef⟩ hbet
    rw [hc_iff]; apply Classical.byContradiction; intro hnot
    have hlt : qLt α.val β.val := (qLt_iff_not_qLe _ _).2 hnot
    have hAne : ∃ ω, A₀ ω := by
      apply Classical.byContradiction; intro hemp
      apply hnn; intro g1 g2 h _ _ _
      have heq : W.splice g1 A h = W.splice g2 A h := funext (fun ⟨b, ω⟩ => by
        rw [W.splice_neg g1 h A (fun ha => hemp ⟨ω, (hiffA b ω).1 ha⟩),
            W.splice_neg g2 h A (fun ha => hemp ⟨ω, (hiffA b ω).1 ha⟩)])
      rw [heq]; exact ⟨qLe_refl _, qLe_refl _⟩
    let ⟨ω0, hA0⟩ := hAne
    let k := Nat.max kA kf
    have dA := dep_mono hkA (Nat.le_max_left kA kf)
    have df := dep_mono hkf (Nat.le_max_right kA kf)
    let h1₀ := spliceFn (fun _ => α) A₀ f₀
    let h2₀ := spliceFn (fun _ => β) A₀ f₀
    have dh1 : DependsOn k h1₀ := dep_mono (dep_splice (dep_const α) df dA)
      (Nat.max_le.2 ⟨Nat.zero_le k, Nat.max_le.2 ⟨Nat.le_refl k, Nat.le_refl k⟩⟩)
    have dh2 : DependsOn k h2₀ := dep_mono (dep_splice (dep_const β) df dA)
      (Nat.max_le.2 ⟨Nat.zero_le k, Nat.max_le.2 ⟨Nat.le_refl k, Nat.le_refl k⟩⟩)
    have e1 : ∀ b ω, W.splice (W.constAct α) A f (b, ω) = h1₀ ω := fun b ω => by
      dsimp only [h1₀]; unfold SWSpace.splice spliceFn; rw [ef b ω, propext (hiffA b ω)]; rfl
    have e2 : ∀ b ω, W.splice (W.constAct β) A f (b, ω) = h2₀ ω := fun b ω => by
      dsimp only [h2₀]; unfold SWSpace.splice spliceFn; rw [ef b ω, propext (hiffA b ω)]; rfl
    change qLe (valMaxmin _) (valMaxmin _) at hbet
    rw [qLe_congr (valMaxmin_ua dh2 e2) (valMaxmin_ua dh1 e1)] at hbet
    have hst : qLt (coinAvgQ k (fun ω => (h1₀ ω).val)) (coinAvgQ k (fun ω => (h2₀ ω).val)) := by
      apply coinAvgQ_strict_mono (dep_comp Subtype.val dh1) (dep_comp Subtype.val dh2)
      · intro ω; dsimp only [h1₀, h2₀]; unfold spliceFn; by_cases ha : A₀ ω
        · rw [if_pos ha, if_pos ha]; exact qLe_of_qLt hlt
        · rw [if_neg ha, if_neg ha]; exact qLe_refl _
      · refine ⟨ω0, ?_⟩; dsimp only [h1₀, h2₀]; unfold spliceFn; rw [if_pos hA0, if_pos hA0]; exact hlt
    exact (qLt_iff_not_qLe _ _).1 hst hbet
  -- P6: on `F_ua`, `valMaxmin = coinAvgQ`!
  have h6 : W.P6_Fineness R := by
    intro α f g ⟨f₀, ⟨kf, hkf⟩, ef⟩ _
    have hvf := valMaxmin_ua hkf ef
    constructor
    · intro hfg
      have hlt : qLt (valMaxmin g) (coinAvgQ kf (fun ω => (f₀ ω).val)) :=
        qLt_of_lt_of_le ((qLt_iff_not_qLe _ _).2 hfg.2) (qLe_of_qEq hvf)
      let ⟨m, hm⟩ := exists_invPow2_lt hlt
      let P : Fin (pow2 m) → Bool × CoinSpace → Prop := fun j s => coinCell m j s.2
      refine ⟨pow2 m, P, ⟨fun j => ⟨coinCell m j, ⟨m, dep_coinCell m j⟩, fun _ _ => Iff.rfl⟩,
        fun s => coinCell_cover m s.2, fun j k s hj hk => coinCell_disjoint m j k s.2 hj hk⟩, fun j => ?_⟩
      let h₀ := spliceFn (fun _ => α) (coinCell m j) f₀
      have dh₀ : DependsOn (Nat.max kf m) h₀ := dep_mono (dep_splice (dep_const α) hkf (dep_coinCell m j))
        (Nat.max_le.2 ⟨Nat.zero_le _, Nat.max_le.2 ⟨Nat.le_max_left kf m, Nat.le_max_right kf m⟩⟩)
      have eh : ∀ b ω, W.splice (W.constAct α) (P j) f (b, ω) = h₀ ω := fun b ω => by
        dsimp only [h₀, P]; unfold SWSpace.splice spliceFn; rw [ef b ω]; rfl
      have bd := (coinAvgQ_change_on_cell (k := Nat.max kf m) (m := m) (j := j)
        (dep_mono (dep_comp Subtype.val hkf) (Nat.le_max_left kf m)) (dep_comp Subtype.val dh₀)
        (fun ω => (f₀ ω).property) (fun ω => (h₀ ω).property)
        (fun ω hnc => by dsimp only [h₀]; unfold spliceFn; rw [if_neg hnc])).1
      have ef_eq := coinAvgQ_eq_of_dep (dep_comp Subtype.val hkf) (dep_mono (dep_comp Subtype.val hkf) (Nat.le_max_left kf m))
      have hgt : qLt (valMaxmin g) (valMaxmin (W.splice (W.constAct α) (P j) f)) := by
        rw [qLt_iff_not_qLe]; intro hle
        have s1 := qLe_trans (qLe_of_qEq ef_eq) (qLe_trans bd (qAdd_mono (qLe_trans (qLe_of_qEq (valMaxmin_ua dh₀ eh).symm) hle) (qLe_refl _)))
        exact (qLt_iff_not_qLe _ _).1 hm s1
      exact ⟨qLe_of_qLt hgt, (qLt_iff_not_qLe _ _).1 hgt⟩
    · intro hgf
      have hlt : qLt (coinAvgQ kf (fun ω => (f₀ ω).val)) (valMaxmin g) :=
        qLt_of_le_of_lt (qLe_of_qEq hvf.symm) ((qLt_iff_not_qLe _ _).2 hgf.2)
      let ⟨m, hm⟩ := exists_invPow2_lt hlt
      let P : Fin (pow2 m) → Bool × CoinSpace → Prop := fun j s => coinCell m j s.2
      refine ⟨pow2 m, P, ⟨fun j => ⟨coinCell m j, ⟨m, dep_coinCell m j⟩, fun _ _ => Iff.rfl⟩,
        fun s => coinCell_cover m s.2, fun j k s hj hk => coinCell_disjoint m j k s.2 hj hk⟩, fun j => ?_⟩
      let h₀ := spliceFn (fun _ => α) (coinCell m j) f₀
      have dh₀ : DependsOn (Nat.max kf m) h₀ := dep_mono (dep_splice (dep_const α) hkf (dep_coinCell m j))
        (Nat.max_le.2 ⟨Nat.zero_le _, Nat.max_le.2 ⟨Nat.le_max_left kf m, Nat.le_max_right kf m⟩⟩)
      have eh : ∀ b ω, W.splice (W.constAct α) (P j) f (b, ω) = h₀ ω := fun b ω => by
        dsimp only [h₀, P]; unfold SWSpace.splice spliceFn; rw [ef b ω]; rfl
      have bd := (coinAvgQ_change_on_cell (k := Nat.max kf m) (m := m) (j := j)
        (dep_mono (dep_comp Subtype.val hkf) (Nat.le_max_left kf m)) (dep_comp Subtype.val dh₀)
        (fun ω => (f₀ ω).property) (fun ω => (h₀ ω).property)
        (fun ω hnc => by dsimp only [h₀]; unfold spliceFn; rw [if_neg hnc])).2
      have ef_eq := coinAvgQ_eq_of_dep (dep_mono (dep_comp Subtype.val hkf) (Nat.le_max_left kf m)) (dep_comp Subtype.val hkf)
      have hgt : qLt (valMaxmin (W.splice (W.constAct α) (P j) f)) (valMaxmin g) :=
        qLt_of_le_of_lt (qLe_trans (qLe_of_qEq (valMaxmin_ua dh₀ eh))
          (qLe_trans bd (qAdd_mono (qLe_of_qEq ef_eq) (qLe_refl _)))) hm
      exact ⟨qLe_of_qLt hgt, (qLt_iff_not_qLe _ _).1 hgt⟩
  -- P7: `f` attains min and max on nonempty `A` across the two slices (`false` and `true`)!
  have h7 : W.P7_GSW R := by
    intro f g A ⟨⟨kf0, hkf0⟩, ⟨kf1, hkf1⟩⟩ _ ⟨⟨kA0, hkA0⟩, ⟨kA1, hkA1⟩⟩ ⟨s0, hs0⟩ _
    have df0 := dep_mono hkf0 (Nat.le_max_left kf0 kA0)
    have dA0 := dep_mono hkA0 (Nat.le_max_right kf0 kA0)
    have df1 := dep_mono hkf1 (Nat.le_max_left kf1 kA1)
    have dA1 := dep_mono hkA1 (Nat.le_max_right kf1 kA1)
    have hmin_max_two : ∃ smin smax : Bool × CoinSpace, A smin ∧ A smax ∧
        ∀ s, A s → qLe (f smin).val (f s).val ∧ qLe (f s).val (f smax).val := by
      by_cases hne0 : ∃ ω, A (false, ω)
      · let ⟨mn0, mx0, hAmn0, hAmx0, hb0⟩ := dep_attains_min_max (dep_comp Subtype.val df0) dA0 hne0
        by_cases hne1 : ∃ ω, A (true, ω)
        · let ⟨mn1, mx1, hAmn1, hAmx1, hb1⟩ := dep_attains_min_max (dep_comp Subtype.val df1) dA1 hne1
          let smin := if qLe (f (false, mn0)).val (f (true, mn1)).val then (false, mn0) else (true, mn1)
          let smax := if qLe (f (false, mx0)).val (f (true, mx1)).val then (true, mx1) else (false, mx0)
          refine ⟨smin, smax, by dsimp only [smin]; split <;> assumption, by dsimp only [smax]; split <;> assumption, fun s hs => ?_⟩
          cases s with | mk b ω => cases b with
          | false =>
            have h0 := hb0 ω hs
            constructor
            · dsimp only [smin]; split
              · exact h0.1
              · rename_i h; exact qLe_trans (qLe_of_qLt ((qLt_iff_not_qLe _ _).2 h)) h0.1
            · dsimp only [smax]; split
              · rename_i h; exact qLe_trans h0.2 h
              · exact h0.2
          | true =>
            have h1' := hb1 ω hs
            constructor
            · dsimp only [smin]; split
              · rename_i h; exact qLe_trans h h1'.1
              · exact h1'.1
            · dsimp only [smax]; split
              · exact h1'.2
              · rename_i h; exact qLe_trans h1'.2 (qLe_of_qLt ((qLt_iff_not_qLe _ _).2 h))
        · refine ⟨(false, mn0), (false, mx0), hAmn0, hAmx0, fun s hs => ?_⟩
          cases s with | mk b ω => cases b with
          | false => exact hb0 ω hs
          | true => exact False.elim (hne1 ⟨ω, hs⟩)
      · have hne1 : ∃ ω, A (true, ω) := by
          cases s0 with | mk b ω => cases b with
          | false => exact False.elim (hne0 ⟨ω, hs0⟩)
          | true => exact ⟨ω, hs0⟩
        let ⟨mn1, mx1, hAmn1, hAmx1, hb1⟩ := dep_attains_min_max (dep_comp Subtype.val df1) dA1 hne1
        refine ⟨(true, mn1), (true, mx1), hAmn1, hAmx1, fun s hs => ?_⟩
        cases s with | mk b ω => cases b with
        | false => exact False.elim (hne0 ⟨ω, hs⟩)
        | true => exact hb1 ω hs
    let ⟨smin, smax, hAmin, hAmax, hbounds⟩ := hmin_max_two
    have hpt_le : ∀ h1 h2 : Bool × CoinSpace → QUnit, W.isAct h1 → W.isAct h2 →
        (∀ s, qLe (h1 s).val (h2 s).val) → R h2 h1 := by
      intro h1 h2 ⟨⟨a0, ha0⟩, ⟨a1, ha1⟩⟩ ⟨⟨b0, hb0⟩, ⟨b1, hb1⟩⟩ hle
      change qLe (valMaxmin h1) (valMaxmin h2)
      rw [qLe_congr (valMaxmin_eq (dep_mono ha0 (Nat.le_max_left a0 b0)) (dep_mono ha1 (Nat.le_max_left a1 b1)))
                    (valMaxmin_eq (dep_mono hb0 (Nat.le_max_right a0 b0)) (dep_mono hb1 (Nat.le_max_right a1 b1)))]
      exact qMin_mono (coinAvgQ_mono (fun ω => hle (false, ω))) (coinAvgQ_mono (fun ω => hle (true, ω)))
    have hf_act : W.isAct f := ⟨⟨kf0, hkf0⟩, ⟨kf1, hkf1⟩⟩
    have hA_ev : W.isEvent A := ⟨⟨kA0, hkA0⟩, ⟨kA1, hkA1⟩⟩
    constructor
    · intro hall
      have hge := hpt_le _ _ (W.isAct_splice (W.const_act (f smin)) hf_act hA_ev) hf_act (fun s => by
        by_cases ha : A s
        · rw [W.splice_pos _ _ _ ha]; exact (hbounds s ha).1
        · rw [W.splice_neg _ _ _ ha]; exact qLe_refl _)
      exact qLe_trans (hall smin hAmin) hge
    · intro hall
      have hle := hpt_le _ _ hf_act (W.isAct_splice (W.const_act (f smax)) hf_act hA_ev) (fun s => by
        by_cases ha : A s
        · rw [W.splice_pos _ _ _ ha]; exact (hbounds s ha).2
        · rw [W.splice_neg _ _ _ ha]; exact qLe_refl _)
      exact qLe_trans hle (hall smax hAmax)
  -- ¬ P4: 3-outcome hedging act `f` (`V = 1/2`) vs unambiguous `g` (`V = 1/4`) with identical cumulative capacities!
  have hnot4 : ¬ W.P4_CumDom R := by
    intro h4
    let f : Bool × CoinSpace → QUnit := fun s =>
      if s.1 = false then (if s.2 0 = true then quOne else quZero) else quHalf
    let g : Bool × CoinSpace → QUnit := fun s =>
      if s.2 0 = true then quHalf else quZero
    have df0 : DependsOn 1 (fun ω => f (false, ω)) := fun ω₁ ω₂ heq => by
      dsimp only [f]; rw [heq 0 Nat.zero_lt_one]
    have df1 : DependsOn 0 (fun ω => f (true, ω)) := dep_const quHalf
    have dg0 : DependsOn 1 (fun ω => g (false, ω)) := fun ω₁ ω₂ heq => by
      dsimp only [g]; rw [heq 0 Nat.zero_lt_one]
    have dg1 : DependsOn 1 (fun ω => g (true, ω)) := fun ω₁ ω₂ heq => by
      dsimp only [g]; rw [heq 0 Nat.zero_lt_one]
    have hvf : qEq (valMaxmin f) qHalf := by
      have hv := valMaxmin_eq df0 df1
      have hc : qEq (qMin (coinAvgQ 1 (fun ω => (f (false, ω)).val)) (coinAvgQ 0 (fun ω => (f (true, ω)).val))) qHalf := by
        unfold coinAvgQ coinSumQ allPrefixes listSumQ; dsimp only [f, consBit, List.map, List.append]; decide
      exact qEq_trans hv hc
    have hvg : qEq (valMaxmin g) quQuarter.val := by
      have hv := valMaxmin_eq dg0 dg1
      have hc : qEq (qMin (coinAvgQ 1 (fun ω => (g (false, ω)).val)) (coinAvgQ 1 (fun ω => (g (true, ω)).val))) quQuarter.val := by
        unfold coinAvgQ coinSumQ allPrefixes listSumQ; dsimp only [g, consBit, List.map, List.append]; decide
      exact qEq_trans hv hc
    have hres : R g f := by
      apply h4 g f ⟨⟨1, dg0⟩, ⟨1, dg1⟩⟩ ⟨⟨1, df0⟩, ⟨0, df1⟩⟩
      intro E hE
      refine ⟨quOne, quZero, ⟨(hc_iff quOne quZero).2 (by decide), fun h => absurd ((hc_iff quZero quOne).1 h) (by decide)⟩, ?_⟩
      -- Case split on `E quZero`, `E quHalf`, `E quOne`!
      by_cases e0 : E quZero
      · have ehalf : E quHalf := hE quZero quHalf e0 ((hc_iff quHalf quZero).2 (by decide))
        have e1 : E quOne := hE quZero quOne e0 ((hc_iff quOne quZero).2 (by decide))
        have h1' : W.splice (W.constAct quOne) (fun s => E (g s)) (W.constAct quZero) = W.constAct quOne := by
          funext s; rw [W.splice_pos _ _ _ (by dsimp only [g]; split <;> assumption)]
        have h2' : W.splice (W.constAct quOne) (fun s => E (f s)) (W.constAct quZero) = W.constAct quOne := by
          funext s; rw [W.splice_pos _ _ _ (by dsimp only [f]; split <;> (try split) <;> assumption)]
        rw [h1', h2']; exact qLe_refl _
      · by_cases eh : E quHalf
        · have e1 : E quOne := hE quHalf quOne eh ((hc_iff quOne quHalf).2 (by decide))
          have h1' : W.splice (W.constAct quOne) (fun s => E (g s)) (W.constAct quZero) =
                     (fun s => if s.2 0 = true then quOne else quZero) := by
            funext s; dsimp only [g]; by_cases hbit : s.2 0 = true
            · rw [W.splice_pos _ _ _ (by rw [if_pos hbit]; exact eh), if_pos hbit]; rfl
            · rw [W.splice_neg _ _ _ (by rw [if_neg hbit]; exact e0), if_neg hbit]; rfl
          have h2' : W.splice (W.constAct quOne) (fun s => E (f s)) (W.constAct quZero) =
                     (fun s => if s.1 = false then (if s.2 0 = true then quOne else quZero) else quOne) := by
            funext s; dsimp only [f]; by_cases hb : s.1 = false
            · by_cases hbit : s.2 0 = true
              · rw [W.splice_pos _ _ _ (by rw [if_pos hb, if_pos hbit]; exact e1), if_pos hb, if_pos hbit]; rfl
              · rw [W.splice_neg _ _ _ (by rw [if_pos hb, if_neg hbit]; exact e0), if_pos hb, if_neg hbit]; rfl
            · rw [W.splice_pos _ _ _ (by rw [if_neg hb]; exact eh), if_neg hb]; rfl
          rw [h1', h2']
          have v1 : qEq (valMaxmin (fun s => if s.2 0 = true then quOne else quZero)) qHalf := by
            have hv := valMaxmin_eq (f := fun s => if s.2 0 = true then quOne else quZero)
              (fun ω₁ ω₂ heq => by dsimp only []; rw [heq 0 Nat.zero_lt_one])
              (fun ω₁ ω₂ heq => by dsimp only []; rw [heq 0 Nat.zero_lt_one])
            have hc : qEq (qMin (coinAvgQ 1 (fun ω => (if ω 0 = true then quOne else quZero).val))
                                (coinAvgQ 1 (fun ω => (if ω 0 = true then quOne else quZero).val))) qHalf := by
              unfold coinAvgQ coinSumQ allPrefixes listSumQ; dsimp only [consBit, List.map, List.append]; decide
            exact qEq_trans hv hc
          have v2 : qEq (valMaxmin (fun s => if s.1 = false then (if s.2 0 = true then quOne else quZero) else quOne)) qHalf := by
            have hv := valMaxmin_eq (f := fun s => if s.1 = false then (if s.2 0 = true then quOne else quZero) else quOne)
              (fun ω₁ ω₂ heq => by dsimp only []; rw [heq 0 Nat.zero_lt_one])
              (dep_const quOne)
            have hc : qEq (qMin (coinAvgQ 1 (fun ω => (if ω 0 = true then quOne else quZero).val))
                                (coinAvgQ 0 (fun _ => quOne.val))) qHalf := by
              unfold coinAvgQ coinSumQ allPrefixes listSumQ; dsimp only [consBit, List.map, List.append]; decide
            exact qEq_trans hv hc
          exact (qLe_congr v2 v1).2 (qLe_refl qHalf)
        · by_cases e1 : E quOne
          · have h1' : W.splice (W.constAct quOne) (fun s => E (g s)) (W.constAct quZero) = W.constAct quZero := by
              funext s; rw [W.splice_neg _ _ _ (by dsimp only [g]; split <;> assumption)]
            have h2' : W.splice (W.constAct quOne) (fun s => E (f s)) (W.constAct quZero) =
                       (fun s => if s.1 = false ∧ s.2 0 = true then quOne else quZero) := by
              funext s; dsimp only [f]; by_cases hb : s.1 = false
              · by_cases hbit : s.2 0 = true
                · rw [W.splice_pos _ _ _ (by rw [if_pos hb, if_pos hbit]; exact e1), if_pos ⟨hb, hbit⟩]; rfl
                · rw [W.splice_neg _ _ _ (by rw [if_pos hb, if_neg hbit]; exact e0), if_neg (fun hp => hbit hp.2)]; rfl
              · rw [W.splice_neg _ _ _ (by rw [if_neg hb]; exact eh), if_neg (fun hp => hb hp.1)]; rfl
            rw [h1', h2']
            have v1 : qEq (valMaxmin (W.constAct quZero)) qZero := hval_const quZero
            have v2 : qEq (valMaxmin (fun s => if s.1 = false ∧ s.2 0 = true then quOne else quZero)) qZero := by
              have hv := valMaxmin_eq (f := fun s => if s.1 = false ∧ s.2 0 = true then quOne else quZero)
                (k0 := 1) (k1 := 0)
                (fun ω₁ ω₂ heq => by dsimp only []; rw [heq 0 Nat.zero_lt_one])
                (fun _ _ _ => rfl)
              have hc : qEq (qMin (coinAvgQ 1 (fun ω => (if (false = false ∧ ω 0 = true) then quOne else quZero).val))
                                  (coinAvgQ 0 (fun ω => (if (true = false ∧ ω 0 = true) then quOne else quZero).val))) qZero := by
                unfold coinAvgQ coinSumQ allPrefixes listSumQ; dsimp only [consBit, List.map, List.append]; decide
              exact qEq_trans hv hc
            exact (qLe_congr v2 v1).2 (qLe_refl qZero)
          · have h1' : W.splice (W.constAct quOne) (fun s => E (g s)) (W.constAct quZero) = W.constAct quZero := by
              funext s; rw [W.splice_neg _ _ _ (by dsimp only [g]; split <;> assumption)]
            have h2' : W.splice (W.constAct quOne) (fun s => E (f s)) (W.constAct quZero) = W.constAct quZero := by
              funext s; rw [W.splice_neg _ _ _ (by dsimp only [f]; split <;> (try split) <;> assumption)]
            rw [h1', h2']; exact qLe_refl _
    change qLe (valMaxmin f) (valMaxmin g) at hres
    rw [qLe_congr hvf hvg] at hres; exact absurd hres (by decide)
  exact ⟨W, R, h1, hmeas, h2, ⟨h3a, h3b⟩, h53, h6, h7, hnot4⟩

/-! ### Stage 2 — Countermodel 6 (`¬ P7`, keeps `P1, P2, P3, P4, P5_ThreeConseq, P6`) -/

/-- Climbing sequence `climbQ n = 1 - 1 / 2^(n + 1)` in `[0, 1)`. -/
def climbQ (n : Nat) : QOpen :=
  ⟨⟨(pow2 (n + 1) : Int) - 1, pow2 (n + 1), pow2_pos (n + 1)⟩,
   by unfold qLe qZero qOfInt; have := pow2_pos (n + 1); simp only [Int.ofNat_one, Int.mul_one, Int.zero_mul]; omega,
   by unfold qLt qOne qOfInt; simp only [Int.ofNat_one, Int.mul_one, Int.one_mul]; omega⟩

theorem climbQ_ne_succ (n : Nat) : climbQ (n + 1) ≠ climbQ n := by
  intro heq
  have hval : (climbQ (n + 1)).val = (climbQ n).val := congrArg Subtype.val heq
  have hden : pow2 (n + 2) = pow2 (n + 1) := congrArg Q.den hval
  rw [pow2_succ] at hden
  have := pow2_pos (n + 1); omega

theorem exists_climbQ_ge (q : QOpen) : ∃ N : Nat, ∀ n : Nat, N ≤ n → qLe q.val (climbQ n).val := by
  refine ⟨q.val.den, fun n hn => ?_⟩
  unfold qLe climbQ; dsimp only []
  have hlt1 : qLt q.val qOne := q.property.2
  unfold qLt qOne qOfInt at hlt1; simp only [Int.ofNat_one, Int.mul_one, Int.one_mul] at hlt1
  have hdiff : (1 : Int) ≤ ↑q.val.den - q.val.num := by omega
  have hgt : n + 1 < pow2 (n + 1) := pow2_gt (n + 1)
  have hpos : (0 : Int) < ↑(pow2 (n + 1)) := by have := pow2_pos (n + 1); omega
  have hmul : (1 : Int) * ↑(pow2 (n + 1)) ≤ (↑q.val.den - q.val.num) * ↑(pow2 (n + 1)) :=
    Int.mul_le_mul_of_nonneg_right hdiff (by omega)
  rw [Int.sub_mul, Int.one_mul] at hmul
  rw [Int.sub_mul, Int.one_mul, Int.mul_comm (↑(pow2 (n + 1)) : Int) ↑q.val.den]
  omega

def isClimbAt (f : Nat × CoinSpace → QOpen) (N : Nat) (ω : CoinSpace) : Prop :=
  ∀ n : Nat, N ≤ n → f (n, ω) = climbQ n

def isStatAt (f : Nat × CoinSpace → QOpen) (N : Nat) (ω : CoinSpace) : Prop :=
  ∀ n : Nat, N ≤ n → f (n, ω) = f (N, ω)

/-- Tail-jump Sarin–Wakker space `(Nat × CoinSpace, QOpen)` with eventually-constant events and stationary-or-climbing acts. -/
def SW_TailJump : SWSpace where
  S := Nat × CoinSpace
  s0 := (0, fun _ => false)
  C := QOpen
  isEvent A := ∃ k N : Nat, (∀ n, DependsOn k (fun ω => A (n, ω))) ∧ (∀ n, N ≤ n → ∀ ω, A (n, ω) ↔ A (N, ω))
  isUAEvent A := ∃ A₀ : CoinSpace → Prop, IsCylEvent A₀ ∧ ∀ n ω, A (n, ω) ↔ A₀ ω
  ua_sub A h := let ⟨A₀, ⟨k, hk⟩, hiff⟩ := h
    ⟨k, 0, fun n ω₁ ω₂ heq => by dsimp only []; rw [propext (hiff n ω₁), propext (hiff n ω₂)]; exact hk ω₁ ω₂ heq,
     fun n _ ω => (hiff n ω).trans (hiff 0 ω).symm⟩
  ua_empty := ⟨fun _ => False, ⟨0, dep_const False⟩, fun _ _ => Iff.rfl⟩
  ua_univ := ⟨fun _ => True, ⟨0, dep_const True⟩, fun _ _ => Iff.rfl⟩
  ua_compl A h := let ⟨A₀, ⟨k, hk⟩, hiff⟩ := h
    ⟨fun ω => ¬ A₀ ω, ⟨k, fun ω₁ ω₂ heq => congrArg Not (hk ω₁ ω₂ heq)⟩, fun n ω => not_congr (hiff n ω)⟩
  ua_inter A B hA hB :=
    let ⟨A₀, ⟨kA, hkA⟩, hiffA⟩ := hA; let ⟨B₀, ⟨kB, hkB⟩, hiffB⟩ := hB
    ⟨fun ω => A₀ ω ∧ B₀ ω,
     ⟨Nat.max kA kB, fun ω₁ ω₂ heq => by
       dsimp only []
       rw [dep_mono hkA (Nat.le_max_left kA kB) ω₁ ω₂ heq, dep_mono hkB (Nat.le_max_right kA kB) ω₁ ω₂ heq]⟩,
     fun n ω => and_congr (hiffA n ω) (hiffB n ω)⟩
  ua_union A B hA hB :=
    let ⟨A₀, ⟨kA, hkA⟩, hiffA⟩ := hA; let ⟨B₀, ⟨kB, hkB⟩, hiffB⟩ := hB
    ⟨fun ω => A₀ ω ∨ B₀ ω,
     ⟨Nat.max kA kB, fun ω₁ ω₂ heq => by
       dsimp only []
       rw [dep_mono hkA (Nat.le_max_left kA kB) ω₁ ω₂ heq, dep_mono hkB (Nat.le_max_right kA kB) ω₁ ω₂ heq]⟩,
     fun n ω => or_congr (hiffA n ω) (hiffB n ω)⟩
  ev_compl A h := let ⟨k, N, hk, hN⟩ := h
    ⟨k, N, fun n ω₁ ω₂ heq => congrArg Not (hk n ω₁ ω₂ heq), fun n hn ω => not_congr (hN n hn ω)⟩
  ev_inter A B hA hB :=
    let ⟨kA, NA, hkA, hNA⟩ := hA; let ⟨kB, NB, hkB, hNB⟩ := hB
    ⟨Nat.max kA kB, Nat.max NA NB,
     fun n ω₁ ω₂ heq => by
       have e1 : A (n, ω₁) = A (n, ω₂) := dep_mono (hkA n) (Nat.le_max_left kA kB) ω₁ ω₂ heq
       have e2 : B (n, ω₁) = B (n, ω₂) := dep_mono (hkB n) (Nat.le_max_right kA kB) ω₁ ω₂ heq
       change (A (n, ω₁) ∧ B (n, ω₁)) = (A (n, ω₂) ∧ B (n, ω₂)); rw [e1, e2],
     fun n hn ω =>
       and_congr ((hNA n (Nat.le_trans (Nat.le_max_left NA NB) hn) ω).trans (hNA (Nat.max NA NB) (Nat.le_max_left NA NB) ω).symm)
                 ((hNB n (Nat.le_trans (Nat.le_max_right NA NB) hn) ω).trans (hNB (Nat.max NA NB) (Nat.le_max_right NA NB) ω).symm)⟩
  ev_union A B hA hB :=
    let ⟨kA, NA, hkA, hNA⟩ := hA; let ⟨kB, NB, hkB, hNB⟩ := hB
    ⟨Nat.max kA kB, Nat.max NA NB,
     fun n ω₁ ω₂ heq => by
       have e1 : A (n, ω₁) = A (n, ω₂) := dep_mono (hkA n) (Nat.le_max_left kA kB) ω₁ ω₂ heq
       have e2 : B (n, ω₁) = B (n, ω₂) := dep_mono (hkB n) (Nat.le_max_right kA kB) ω₁ ω₂ heq
       change (A (n, ω₁) ∨ B (n, ω₁)) = (A (n, ω₂) ∨ B (n, ω₂)); rw [e1, e2],
     fun n hn ω =>
       or_congr ((hNA n (Nat.le_trans (Nat.le_max_left NA NB) hn) ω).trans (hNA (Nat.max NA NB) (Nat.le_max_left NA NB) ω).symm)
                ((hNB n (Nat.le_trans (Nat.le_max_right NA NB) hn) ω).trans (hNB (Nat.max NA NB) (Nat.le_max_right NA NB) ω).symm)⟩
  isAct f := ∃ k N : Nat, (∀ n, DependsOn k (fun ω => f (n, ω))) ∧
    (∀ ω, isStatAt f N ω ∨ isClimbAt f N ω)
  isUAAct f := ∃ f₀ : CoinSpace → QOpen, IsCylAct f₀ ∧ ∀ n ω, f (n, ω) = f₀ ω
  uaAct_sub f h := let ⟨f₀, ⟨k, hk⟩, heq⟩ := h
    ⟨k, 0, fun n ω₁ ω₂ h' => by dsimp only []; rw [heq n ω₁, heq n ω₂]; exact hk ω₁ ω₂ h',
     fun ω => Or.inl (fun n _ => by rw [heq n ω, heq 0 ω])⟩
  const_uaAct α := ⟨fun _ => α, ⟨0, dep_const α⟩, fun _ _ => rfl⟩
  splice_act f g A hf hg hA :=
    let ⟨kf, Nf, hkf, hNf⟩ := hf; let ⟨kg, Ng, hkg, hNg⟩ := hg; let ⟨kA, NA, hkA, hNA⟩ := hA
    ⟨Nat.max kf (Nat.max kg kA), Nat.max Nf (Nat.max Ng NA),
     fun n => dep_splice (hkf n) (hkg n) (hkA n),
     fun ω => by
       let M := Nat.max Nf (Nat.max Ng NA)
       have hMf : Nf ≤ M := Nat.le_max_left _ _
       have hMg : Ng ≤ M := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
       have hMA : NA ≤ M := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
       have hAeq : ∀ n, M ≤ n → (A (n, ω) ↔ A (M, ω)) := fun n hn =>
         (hNA n (Nat.le_trans hMA hn) ω).trans (hNA M hMA ω).symm
       by_cases hAM : A (M, ω)
       · cases hNf ω with
         | inl hst => left; intro n hn
                      have hAn : A (n, ω) := (hAeq n hn).2 hAM
                      unfold spliceFn; rw [if_pos hAn, if_pos hAM, hst n (Nat.le_trans hMf hn), hst M hMf]
         | inr hcl => right; intro n hn
                      have hAn : A (n, ω) := (hAeq n hn).2 hAM
                      unfold spliceFn; rw [if_pos hAn, hcl n (Nat.le_trans hMf hn)]
       · cases hNg ω with
         | inl hst => left; intro n hn
                      have hnAn : ¬ A (n, ω) := fun h => hAM ((hAeq n hn).1 h)
                      unfold spliceFn; rw [if_neg hnAn, if_neg hAM, hst n (Nat.le_trans hMg hn), hst M hMg]
         | inr hcl => right; intro n hn
                      have hnAn : ¬ A (n, ω) := fun h => hAM ((hAeq n hn).1 h)
                      unfold spliceFn; rw [if_neg hnAn, hcl n (Nat.le_trans hMg hn)]⟩
  splice_uaAct f g A hf hg hA :=
    let ⟨f₀, ⟨kf, hkf⟩, ef⟩ := hf; let ⟨g₀, ⟨kg, hkg⟩, eg⟩ := hg; let ⟨A₀, ⟨kA, hkA⟩, eA⟩ := hA
    ⟨spliceFn f₀ A₀ g₀, ⟨Nat.max kf (Nat.max kg kA), dep_splice hkf hkg hkA⟩,
     fun n ω => by unfold spliceFn; rw [ef n ω, eg n ω, propext (eA n ω)]⟩

noncomputable def tailLim (f : Nat × CoinSpace → QOpen) (N : Nat) (ω : CoinSpace) : Q :=
  @ite Q (isClimbAt f N ω) (Classical.propDecidable _) qOne (f (N, ω)).val

noncomputable def tailJump (f : Nat × CoinSpace → QOpen) (N : Nat) (ω : CoinSpace) : Q :=
  @ite Q (isClimbAt f N ω) (Classical.propDecidable _) qOne qZero

theorem isClimbAt_not_stat {f : Nat × CoinSpace → QOpen} {N : Nat} {ω : CoinSpace}
    (hcl : isClimbAt f N ω) (hst : isStatAt f N ω) : False := by
  have h1 := hcl N (Nat.le_refl N)
  have h2 := hcl (N + 1) (Nat.le_succ N)
  have h3 := hst (N + 1) (Nat.le_succ N)
  rw [h2, h1] at h3; exact climbQ_ne_succ N h3

theorem tail_indep_N {f : Nat × CoinSpace → QOpen} {N₁ N₂ : Nat} {ω : CoinSpace}
    (h1 : isStatAt f N₁ ω ∨ isClimbAt f N₁ ω) (h2 : isStatAt f N₂ ω ∨ isClimbAt f N₂ ω) :
    (isClimbAt f N₁ ω ↔ isClimbAt f N₂ ω) ∧ tailLim f N₁ ω = tailLim f N₂ ω ∧ tailJump f N₁ ω = tailJump f N₂ ω := by
  let M := Nat.max N₁ N₂
  have hm1 : N₁ ≤ M := Nat.le_max_left N₁ N₂
  have hm2 : N₂ ≤ M := Nat.le_max_right N₁ N₂
  have hiff : isClimbAt f N₁ ω ↔ isClimbAt f N₂ ω := by
    constructor
    · intro hc1; cases h2 with
      | inr hc2 => exact hc2
      | inl hs2 =>
        exfalso
        have e1 := hc1 M hm1; have e2 := hc1 (M + 1) (Nat.le_trans hm1 (Nat.le_succ M))
        have s1 := hs2 M hm2; have s2 := hs2 (M + 1) (Nat.le_trans hm2 (Nat.le_succ M))
        rw [e1] at s1; rw [e2, ← s1] at s2; exact climbQ_ne_succ M s2
    · intro hc2; cases h1 with
      | inr hc1 => exact hc1
      | inl hs1 =>
        exfalso
        have e1 := hc2 M hm2; have e2 := hc2 (M + 1) (Nat.le_trans hm2 (Nat.le_succ M))
        have s1 := hs1 M hm1; have s2 := hs1 (M + 1) (Nat.le_trans hm1 (Nat.le_succ M))
        rw [e1] at s1; rw [e2, ← s1] at s2; exact climbQ_ne_succ M s2
  refine ⟨hiff, ?_, ?_⟩
  · unfold tailLim; by_cases hc : isClimbAt f N₁ ω
    · rw [if_pos hc, if_pos (hiff.1 hc)]
    · rw [if_neg hc, if_neg (fun h => hc (hiff.2 h))]
      have hs1 : isStatAt f N₁ ω := match h1 with | Or.inl h => h | Or.inr h => False.elim (hc h)
      have hs2 : isStatAt f N₂ ω := match h2 with | Or.inl h => h | Or.inr h => False.elim (hc (hiff.2 h))
      have heq : f (N₁, ω) = f (N₂, ω) := (hs1 M hm1).symm.trans (hs2 M hm2)
      rw [heq]
  · unfold tailJump; by_cases hc : isClimbAt f N₁ ω
    · rw [if_pos hc, if_pos (hiff.1 hc)]
    · rw [if_neg hc, if_neg (fun h => hc (hiff.2 h))]

theorem tailLim_dep {f : Nat × CoinSpace → QOpen} {k N : Nat}
    (hk : ∀ n, DependsOn k (fun ω => f (n, ω))) :
    DependsOn k (tailLim f N) ∧ DependsOn k (tailJump f N) := by
  have hcl : ∀ ω₁ ω₂, (∀ i, i < k → ω₁ i = ω₂ i) → (isClimbAt f N ω₁ ↔ isClimbAt f N ω₂) := by
    intro ω₁ ω₂ heq; unfold isClimbAt
    constructor
    · intro h n hn; have hfn : f (n, ω₁) = f (n, ω₂) := hk n ω₁ ω₂ heq; rw [← hfn]; exact h n hn
    · intro h n hn; have hfn : f (n, ω₁) = f (n, ω₂) := hk n ω₁ ω₂ heq; rw [hfn]; exact h n hn
  constructor
  · intro ω₁ ω₂ heq; unfold tailLim
    have hfN : f (N, ω₁) = f (N, ω₂) := hk N ω₁ ω₂ heq
    rw [propext (hcl ω₁ ω₂ heq), hfN]
  · intro ω₁ ω₂ heq; unfold tailJump
    rw [propext (hcl ω₁ ω₂ heq)]

noncomputable def valTailJump (f : Nat × CoinSpace → QOpen) : Q :=
  @dite Q (SW_TailJump.isAct f) (Classical.propDecidable _)
    (fun h =>
      let k := Classical.choose h
      let N := Classical.choose (Classical.choose_spec h)
      qAdd (coinAvgQ k (tailLim f N)) (coinAvgQ k (tailJump f N)))
    (fun _ => qZero)

theorem valTailJump_eq {f : Nat × CoinSpace → QOpen} {k N : Nat}
    (hk : ∀ n, DependsOn k (fun ω => f (n, ω)))
    (hN : ∀ ω, isStatAt f N ω ∨ isClimbAt f N ω) :
    qEq (valTailJump f) (qAdd (coinAvgQ k (tailLim f N)) (coinAvgQ k (tailJump f N))) := by
  have hact : SW_TailJump.isAct f := ⟨k, N, hk, hN⟩
  unfold valTailJump; rw [dif_pos hact]
  let k0 := Classical.choose hact
  let N0 := Classical.choose (Classical.choose_spec hact)
  have hspec := Classical.choose_spec (Classical.choose_spec hact)
  have hL_eq : tailLim f N0 = tailLim f N := funext (fun ω => (tail_indep_N (hspec.2 ω) (hN ω)).2.1)
  have hJ_eq : tailJump f N0 = tailJump f N := funext (fun ω => (tail_indep_N (hspec.2 ω) (hN ω)).2.2)
  change qEq (qAdd (coinAvgQ k0 (tailLim f N0)) (coinAvgQ k0 (tailJump f N0))) _
  rw [hL_eq, hJ_eq]
  have dL0 : DependsOn k0 (tailLim f N) := by rw [← hL_eq]; exact (tailLim_dep hspec.1).1
  have dJ0 : DependsOn k0 (tailJump f N) := by rw [← hJ_eq]; exact (tailLim_dep hspec.1).2
  exact qAdd_congr (coinAvgQ_eq_of_dep dL0 (tailLim_dep hk).1) (coinAvgQ_eq_of_dep dJ0 (tailLim_dep hk).2)

theorem valTailJump_ua {f : Nat × CoinSpace → QOpen} {f₀ : CoinSpace → QOpen} {k : Nat}
    (hk : DependsOn k f₀) (heq : ∀ n ω, f (n, ω) = f₀ ω) :
    qEq (valTailJump f) (coinAvgQ k (fun ω => (f₀ ω).val)) := by
  have hdep : ∀ n, DependsOn k (fun ω => f (n, ω)) := fun n ω₁ ω₂ h => by
    dsimp only []; rw [heq n ω₁, heq n ω₂]; exact hk ω₁ ω₂ h
  have hst : ∀ ω, isStatAt f 0 ω ∨ isClimbAt f 0 ω := fun ω => Or.inl (fun n _ => by rw [heq n ω, heq 0 ω])
  have hv := valTailJump_eq hdep hst
  have hnoClimb : ∀ ω, ¬ isClimbAt f 0 ω := fun ω hcl =>
    isClimbAt_not_stat hcl (fun n _ => by rw [heq n ω, heq 0 ω])
  have eL : tailLim f 0 = (fun ω => (f₀ ω).val) := funext (fun ω => by
    unfold tailLim; rw [if_neg (hnoClimb ω), heq 0 ω])
  have eJ : tailJump f 0 = (fun _ => qZero) := funext (fun ω => by
    unfold tailJump; rw [if_neg (hnoClimb ω)])
  rw [eL, eJ] at hv
  exact qEq_trans hv (qEq_trans (qAdd_congr (qEq_refl _) (coinAvgQ_const k qZero)) (qAdd_zero_right _))

/--
**Stage 2 — Countermodel 6 (Independence of `P7`)**:
The constructive tail-jump functional `V(f) = E[L_f] + E[J_f]` on `SW_TailJump` (`S = Nat × CoinSpace`,
`C = QOpen = [0, 1)`) satisfies `P1, CumMeasurable, P2, P3, P4, P5_ThreeConseq, P6` while violating `P7`
(and even strict-premise `P7w`!).
-/
theorem countermodel_drop_P7 :
    ∃ (W : SWSpace) (R : W.Pref),
      W.P1_WeakOrder R ∧ W.CumMeasurable R ∧ W.P2_UnambigSTP R ∧ W.P3_Full R ∧
      W.P4_CumDom R ∧ W.P5_ThreeConseq R ∧ W.P6_Fineness R ∧ ¬ W.P7_GSW R := by
  let W := SW_TailJump
  let R : W.Pref := fun f g => qLe (valTailJump g) (valTailJump f)
  have h1 : W.P1_WeakOrder R :=
    ⟨fun f g _ _ => qLe_total (valTailJump g) (valTailJump f),
     fun _ _ _ _ _ _ h12 h23 => qLe_trans h23 h12⟩
  have hval_const : ∀ c : QOpen, qEq (valTailJump (W.constAct c)) c.val := fun c =>
    qEq_trans (valTailJump_ua (dep_const c) (fun _ _ => rfl)) (coinAvgQ_const 0 c.val)
  have hc_iff : ∀ α β : QOpen, W.cPref R α β ↔ qLe β.val α.val := fun α β =>
    qLe_congr (hval_const β) (hval_const α)
  -- CumMeasurable: any upward-closed `E` pulls back to an eventually-constant cylinder event!
  have hmeas : W.CumMeasurable R := by
    constructor
    · intro f E ⟨k, N, hk, hN⟩ hE
      by_cases hEne : ∃ q0 : QOpen, E q0
      · let ⟨q0, hq0⟩ := hEne
        let ⟨Nc, hNc⟩ := exists_climbQ_ge q0
        let M := Nat.max N Nc
        refine ⟨k, M, fun n => dep_comp E (hk n), fun n hn ω => ?_⟩
        dsimp only []
        cases hN ω with
        | inl hst => rw [hst n (Nat.le_trans (Nat.le_max_left N Nc) hn), hst M (Nat.le_max_left N Nc)]
        | inr hcl =>
          rw [hcl n (Nat.le_trans (Nat.le_max_left N Nc) hn), hcl M (Nat.le_max_left N Nc)]
          have h1' : E (climbQ n) := hE q0 (climbQ n) hq0 ((hc_iff (climbQ n) q0).2 (hNc n (Nat.le_trans (Nat.le_max_right N Nc) hn)))
          have h2' : E (climbQ M) := hE q0 (climbQ M) hq0 ((hc_iff (climbQ M) q0).2 (hNc M (Nat.le_max_right N Nc)))
          exact ⟨fun _ => h2', fun _ => h1'⟩
      · refine ⟨k, 0, fun n => dep_comp E (hk n), fun n _ ω => ?_⟩
        exact ⟨fun h => False.elim (hEne ⟨f (n, ω), h⟩), fun h => False.elim (hEne ⟨f (0, ω), h⟩)⟩
    · intro f E ⟨f₀, ⟨k, hk⟩, ef⟩ _
      exact ⟨fun ω => E (f₀ ω), ⟨k, dep_comp E hk⟩, fun n ω => by dsimp only []; rw [ef n ω]⟩
  have h53 : W.P5_ThreeConseq R :=
    ⟨qoHalf, qoQuarter, qoZero,
     ⟨(hc_iff qoHalf qoQuarter).2 (by decide), fun h => absurd ((hc_iff qoQuarter qoHalf).1 h) (by decide)⟩,
     ⟨(hc_iff qoQuarter qoZero).2 (by decide), fun h => absurd ((hc_iff qoZero qoQuarter).1 h) (by decide)⟩⟩
  -- P2: on `F_ua`, `valTailJump = coinAvgQ`, additive!
  have h2 : W.P2_UnambigSTP R := by
    intro A f g h h' ⟨fa₀, ⟨k1, hk1⟩, e1⟩ ⟨ga₀, ⟨k2, hk2⟩, e2⟩ ⟨fa₀', ⟨k3, hk3⟩, e3⟩ ⟨ga₀', ⟨k4, hk4⟩, e4⟩
    let k := Nat.max (Nat.max k1 k2) (Nat.max k3 k4)
    have d1 := dep_mono hk1 (Nat.le_trans (Nat.le_max_left k1 k2) (Nat.le_max_left (Nat.max k1 k2) (Nat.max k3 k4)))
    have d2 := dep_mono hk2 (Nat.le_trans (Nat.le_max_right k1 k2) (Nat.le_max_left (Nat.max k1 k2) (Nat.max k3 k4)))
    have d3 := dep_mono hk3 (Nat.le_trans (Nat.le_max_left k3 k4) (Nat.le_max_right (Nat.max k1 k2) (Nat.max k3 k4)))
    have d4 := dep_mono hk4 (Nat.le_trans (Nat.le_max_right k3 k4) (Nat.le_max_right (Nat.max k1 k2) (Nat.max k3 k4)))
    have hpt : ∀ ω, qEq (qAdd (fa₀ ω).val (ga₀' ω).val) (qAdd (ga₀ ω).val (fa₀' ω).val) := by
      intro ω; by_cases ha : A (0, ω)
      · have h1' : fa₀ ω = f (0, ω) := by rw [← e1 0 ω]; exact W.splice_pos f h A ha
        have h2' : ga₀ ω = g (0, ω) := by rw [← e2 0 ω]; exact W.splice_pos g h A ha
        have h3' : fa₀' ω = f (0, ω) := by rw [← e3 0 ω]; exact W.splice_pos f h' A ha
        have h4' : ga₀' ω = g (0, ω) := by rw [← e4 0 ω]; exact W.splice_pos g h' A ha
        rw [h1', h2', h3', h4']; exact qAdd_comm _ _
      · have h1' : fa₀ ω = h (0, ω) := by rw [← e1 0 ω]; exact W.splice_neg f h A ha
        have h2' : ga₀ ω = h (0, ω) := by rw [← e2 0 ω]; exact W.splice_neg g h A ha
        have h3' : fa₀' ω = h' (0, ω) := by rw [← e3 0 ω]; exact W.splice_neg f h' A ha
        have h4' : ga₀' ω = h' (0, ω) := by rw [← e4 0 ω]; exact W.splice_neg g h' A ha
        rw [h1', h2', h3', h4']; exact qEq_refl _
    have havg_eq : qEq (qAdd (coinAvgQ k (fun ω => (fa₀ ω).val)) (coinAvgQ k (fun ω => (ga₀' ω).val)))
                       (qAdd (coinAvgQ k (fun ω => (ga₀ ω).val)) (coinAvgQ k (fun ω => (fa₀' ω).val))) := by
      have hL := coinAvgQ_add (k := k) (fun ω => (fa₀ ω).val) (fun ω => (ga₀' ω).val)
      have hR := coinAvgQ_add (k := k) (fun ω => (ga₀ ω).val) (fun ω => (fa₀' ω).val)
      have m1 := coinAvgQ_mono (k := k) (fun ω => qLe_of_qEq (hpt ω))
      have m2 := coinAvgQ_mono (k := k) (fun ω => qLe_of_qEq (hpt ω).symm)
      have hM : qEq (coinAvgQ k (fun ω => qAdd (fa₀ ω).val (ga₀' ω).val))
                    (coinAvgQ k (fun ω => qAdd (ga₀ ω).val (fa₀' ω).val)) := by
        unfold qLe at m1 m2; unfold qEq; omega
      exact qEq_trans (qEq_symm hL) (qEq_trans hM hR)
    change qLe (valTailJump _) (valTailJump _) ↔ qLe (valTailJump _) (valTailJump _)
    rw [qLe_congr (valTailJump_ua d2 e2) (valTailJump_ua d1 e1),
        qLe_congr (valTailJump_ua d4 e4) (valTailJump_ua d3 e3)]
    constructor
    · intro hle
      have s1 := qAdd_mono hle (qLe_refl (coinAvgQ k (fun ω => (fa₀' ω).val)))
      have s2 := qLe_trans (qLe_of_qEq havg_eq) s1
      have s3 := qLe_trans (qLe_of_qEq (qAdd_comm _ _)) (qLe_trans s2 (qLe_of_qEq (qAdd_comm _ _)))
      exact qAdd_cancel_right.1 s3
    · intro hle
      have s1 := qAdd_mono (qLe_refl (coinAvgQ k (fun ω => (fa₀ ω).val))) hle
      have s2 := qLe_trans (qLe_of_qEq (qEq_symm havg_eq)) s1
      exact qAdd_cancel_right.1 s2
  -- P3a & P3b:
  have h3a : W.P3a_WeakMono R := by
    intro A f α β ⟨kA, NA, hkA, hNA⟩ ⟨kf, Nf, hkf, hNf⟩ hαβ
    have hle : qLe β.val α.val := (hc_iff α β).1 hαβ
    let k := Nat.max kA kf; let M := Nat.max NA Nf
    have hMA : NA ≤ M := Nat.le_max_left NA Nf
    have hMf : Nf ≤ M := Nat.le_max_right NA Nf
    have hAeq : ∀ n, M ≤ n → ∀ ω, A (n, ω) ↔ A (M, ω) := fun n hn ω =>
      (hNA n (Nat.le_trans hMA hn) ω).trans (hNA M hMA ω).symm
    have hsp_prop : ∀ (c : QOpen),
        (∀ n, DependsOn k (fun ω => W.splice (W.constAct c) A f (n, ω))) ∧
        (∀ ω, isStatAt (W.splice (W.constAct c) A f) M ω ∨ isClimbAt (W.splice (W.constAct c) A f) M ω) := by
      intro c; constructor
      · intro n; exact dep_mono (dep_splice (dep_const c) (hkf n) (hkA n))
          (Nat.max_le.2 ⟨Nat.zero_le k, Nat.max_le.2 ⟨Nat.le_max_right kA kf, Nat.le_max_left kA kf⟩⟩)
      · intro ω; by_cases hAM : A (M, ω)
        · left; intro n hn
          rw [W.splice_pos _ _ _ ((hAeq n hn ω).2 hAM), W.splice_pos _ _ _ hAM]; rfl
        · cases hNf ω with
          | inl hst => left; intro n hn
                       rw [W.splice_neg _ _ _ (fun h => hAM ((hAeq n hn ω).1 h)), W.splice_neg _ _ _ hAM,
                           hst n (Nat.le_trans hMf hn), hst M hMf]
          | inr hcl => right; intro n hn
                       rw [W.splice_neg _ _ _ (fun h => hAM ((hAeq n hn ω).1 h)), hcl n (Nat.le_trans hMf hn)]
    have eα := valTailJump_eq (hsp_prop α).1 (hsp_prop α).2
    have eβ := valTailJump_eq (hsp_prop β).1 (hsp_prop β).2
    change qLe (valTailJump _) (valTailJump _)
    rw [qLe_congr eβ eα]
    apply qAdd_mono
    · apply coinAvgQ_mono; intro ω; unfold tailLim
      by_cases hAM : A (M, ω)
      · have hncα : ¬ isClimbAt (W.splice (W.constAct α) A f) M ω := fun hcl =>
          isClimbAt_not_stat hcl (fun n hn => by rw [W.splice_pos _ _ _ ((hAeq n hn ω).2 hAM), W.splice_pos _ _ _ hAM]; rfl)
        have hncβ : ¬ isClimbAt (W.splice (W.constAct β) A f) M ω := fun hcl =>
          isClimbAt_not_stat hcl (fun n hn => by rw [W.splice_pos _ _ _ ((hAeq n hn ω).2 hAM), W.splice_pos _ _ _ hAM]; rfl)
        rw [if_neg hncβ, if_neg hncα, W.splice_pos _ _ _ hAM, W.splice_pos _ _ _ hAM]; exact hle
      · have hiff : isClimbAt (W.splice (W.constAct β) A f) M ω ↔ isClimbAt (W.splice (W.constAct α) A f) M ω := by
          unfold isClimbAt; constructor
          · intro hc n hn; have hnAn : ¬ A (n, ω) := fun h => hAM ((hAeq n hn ω).1 h)
            rw [W.splice_neg _ _ _ hnAn]; have := hc n hn; rw [W.splice_neg _ _ _ hnAn] at this; exact this
          · intro hc n hn; have hnAn : ¬ A (n, ω) := fun h => hAM ((hAeq n hn ω).1 h)
            rw [W.splice_neg _ _ _ hnAn]; have := hc n hn; rw [W.splice_neg _ _ _ hnAn] at this; exact this
        rw [propext hiff, W.splice_neg _ _ _ hAM, W.splice_neg _ _ _ hAM]; exact qLe_refl _
    · apply coinAvgQ_mono; intro ω; unfold tailJump
      by_cases hAM : A (M, ω)
      · have hncα : ¬ isClimbAt (W.splice (W.constAct α) A f) M ω := fun hcl =>
          isClimbAt_not_stat hcl (fun n hn => by rw [W.splice_pos _ _ _ ((hAeq n hn ω).2 hAM), W.splice_pos _ _ _ hAM]; rfl)
        have hncβ : ¬ isClimbAt (W.splice (W.constAct β) A f) M ω := fun hcl =>
          isClimbAt_not_stat hcl (fun n hn => by rw [W.splice_pos _ _ _ ((hAeq n hn ω).2 hAM), W.splice_pos _ _ _ hAM]; rfl)
        rw [if_neg hncβ, if_neg hncα]; exact qLe_refl qZero
      · have hiff : isClimbAt (W.splice (W.constAct β) A f) M ω ↔ isClimbAt (W.splice (W.constAct α) A f) M ω := by
          unfold isClimbAt; constructor
          · intro hc n hn; have hnAn : ¬ A (n, ω) := fun h => hAM ((hAeq n hn ω).1 h)
            rw [W.splice_neg _ _ _ hnAn]; have := hc n hn; rw [W.splice_neg _ _ _ hnAn] at this; exact this
          · intro hc n hn; have hnAn : ¬ A (n, ω) := fun h => hAM ((hAeq n hn ω).1 h)
            rw [W.splice_neg _ _ _ hnAn]; have := hc n hn; rw [W.splice_neg _ _ _ hnAn] at this; exact this
        rw [propext hiff]; exact qLe_refl _
  have h3b : W.P3b_StrictUAMono R := by
    intro A f α β ⟨A₀, ⟨kA, hkA⟩, hiffA⟩ hnn ⟨f₀, ⟨kf, hkf⟩, ef⟩ hbet
    rw [hc_iff]; apply Classical.byContradiction; intro hnot
    have hlt : qLt α.val β.val := (qLt_iff_not_qLe _ _).2 hnot
    have hAne : ∃ ω, A₀ ω := by
      apply Classical.byContradiction; intro hemp
      apply hnn; intro g1 g2 h _ _ _
      have heq : W.splice g1 A h = W.splice g2 A h := funext (fun ⟨n, ω⟩ => by
        rw [W.splice_neg g1 h A (fun ha => hemp ⟨ω, (hiffA n ω).1 ha⟩),
            W.splice_neg g2 h A (fun ha => hemp ⟨ω, (hiffA n ω).1 ha⟩)])
      rw [heq]; exact ⟨qLe_refl _, qLe_refl _⟩
    let ⟨ω0, hA0⟩ := hAne
    let k := Nat.max kA kf
    have dA := dep_mono hkA (Nat.le_max_left kA kf)
    have df := dep_mono hkf (Nat.le_max_right kA kf)
    let h1₀ := spliceFn (fun _ => α) A₀ f₀
    let h2₀ := spliceFn (fun _ => β) A₀ f₀
    have dh1 : DependsOn k h1₀ := dep_mono (dep_splice (dep_const α) df dA)
      (Nat.max_le.2 ⟨Nat.zero_le k, Nat.max_le.2 ⟨Nat.le_refl k, Nat.le_refl k⟩⟩)
    have dh2 : DependsOn k h2₀ := dep_mono (dep_splice (dep_const β) df dA)
      (Nat.max_le.2 ⟨Nat.zero_le k, Nat.max_le.2 ⟨Nat.le_refl k, Nat.le_refl k⟩⟩)
    have e1 : ∀ n ω, W.splice (W.constAct α) A f (n, ω) = h1₀ ω := fun n ω => by
      dsimp only [h1₀]; unfold SWSpace.splice spliceFn; rw [ef n ω, propext (hiffA n ω)]; rfl
    have e2 : ∀ n ω, W.splice (W.constAct β) A f (n, ω) = h2₀ ω := fun n ω => by
      dsimp only [h2₀]; unfold SWSpace.splice spliceFn; rw [ef n ω, propext (hiffA n ω)]; rfl
    change qLe (valTailJump _) (valTailJump _) at hbet
    rw [qLe_congr (valTailJump_ua dh2 e2) (valTailJump_ua dh1 e1)] at hbet
    have hst : qLt (coinAvgQ k (fun ω => (h1₀ ω).val)) (coinAvgQ k (fun ω => (h2₀ ω).val)) := by
      apply coinAvgQ_strict_mono (dep_comp Subtype.val dh1) (dep_comp Subtype.val dh2)
      · intro ω; dsimp only [h1₀, h2₀]; unfold spliceFn; by_cases ha : A₀ ω
        · rw [if_pos ha, if_pos ha]; exact qLe_of_qLt hlt
        · rw [if_neg ha, if_neg ha]; exact qLe_refl _
      · refine ⟨ω0, ?_⟩; dsimp only [h1₀, h2₀]; unfold spliceFn; rw [if_pos hA0, if_pos hA0]; exact hlt
    exact (qLt_iff_not_qLe _ _).1 hst hbet
  -- P4: `ePref` on `E_t` (for `t < 1`) and on `E_{q*}` (above all stationary values) implies `E[L_f] ≥ E[L_g]` AND `E[J_f] ≥ E[J_g]`!
  have h4 : W.P4_CumDom R := by
    intro f g ⟨kf, Nf, hkf, hNf⟩ ⟨kg, Ng, hkg, hNg⟩ hcum
    let k := Nat.max kf kg; let M := Nat.max Nf Ng
    have df : ∀ n, DependsOn k (fun ω => f (n, ω)) := fun n => dep_mono (hkf n) (Nat.le_max_left kf kg)
    have dg : ∀ n, DependsOn k (fun ω => g (n, ω)) := fun n => dep_mono (hkg n) (Nat.le_max_right kf kg)
    have hMf : ∀ ω, isStatAt f M ω ∨ isClimbAt f M ω := fun ω => match hNf ω with
      | Or.inl hst => Or.inl (fun n hn => (hst n (Nat.le_trans (Nat.le_max_left Nf Ng) hn)).trans (hst M (Nat.le_max_left Nf Ng)).symm)
      | Or.inr hcl => Or.inr (fun n hn => hcl n (Nat.le_trans (Nat.le_max_left Nf Ng) hn))
    have hMg : ∀ ω, isStatAt g M ω ∨ isClimbAt g M ω := fun ω => match hNg ω with
      | Or.inl hst => Or.inl (fun n hn => (hst n (Nat.le_trans (Nat.le_max_right Nf Ng) hn)).trans (hst M (Nat.le_max_right Nf Ng)).symm)
      | Or.inr hcl => Or.inr (fun n hn => hcl n (Nat.le_trans (Nat.le_max_right Nf Ng) hn))
    -- Helper: for any `q0 : QOpen`, `ePref` on `E = {q ≥ q0}` implies `countPred (qLe q0 (tailLim g M)) ≤ countPred (qLe q0 (tailLim f M))`!
    have hcount_open : ∀ q0 : QOpen,
        countPred (fun ω => qLe q0.val (tailLim g M ω)) (allPrefixes k) ≤
        countPred (fun ω => qLe q0.val (tailLim f M ω)) (allPrefixes k) := by
      intro q0
      let E : QOpen → Prop := fun q => qLe q0.val q.val
      have hE : W.IsCumSet R E := fun α β hα hβα => qLe_trans hα ((hc_iff β α).1 hβα)
      let ⟨α, β, hαβ, hbet⟩ := hcum E hE
      have hltαβ : qLt β.val α.val := (qLt_iff_not_qLe _ _).2 (fun h => hαβ.2 ((hc_iff β α).2 h))
      let ⟨Nc, hNc⟩ := exists_climbQ_ge q0
      let M' := Nat.max M Nc
      -- For `H ∈ {f, g}`, `W.splice (const α) (E ∘ H) (const β)` is stationary at `M'` with value `α` iff `q0 ≤ tailLim H M ω`!
      have hbet_val : ∀ (H : Nat × CoinSpace → QOpen),
          (∀ n, DependsOn k (fun ω => H (n, ω))) → (∀ ω, isStatAt H M ω ∨ isClimbAt H M ω) →
          qEq (valTailJump (W.splice (W.constAct α) (fun s => E (H s)) (W.constAct β)))
              (coinAvgQ k (fun ω => @ite Q (qLe q0.val (tailLim H M ω)) (Classical.propDecidable _) α.val β.val)) := by
        intro H dH hMH
        have hstH : ∀ ω, isStatAt (W.splice (W.constAct α) (fun s => E (H s)) (W.constAct β)) M' ω := by
          intro ω n hn
          cases hMH ω with
          | inl hst =>
            have e1 := hst n (Nat.le_trans (Nat.le_max_left M Nc) hn)
            have e2 := hst M' (Nat.le_max_left M Nc)
            unfold SWSpace.splice spliceFn; dsimp only [E]; rw [e1, e2]; rfl
          | inr hcl =>
            have h1' : E (H (n, ω)) := by
              rw [hcl n (Nat.le_trans (Nat.le_max_left M Nc) hn)]
              exact hNc n (Nat.le_trans (Nat.le_max_right M Nc) hn)
            have h2' : E (H (M', ω)) := by
              rw [hcl M' (Nat.le_max_left M Nc)]
              exact hNc M' (Nat.le_max_right M Nc)
            rw [W.splice_pos _ _ _ h1', W.splice_pos _ _ _ h2']; rfl
        have hdepH : ∀ n, DependsOn k (fun ω => W.splice (W.constAct α) (fun s => E (H s)) (W.constAct β) (n, ω)) := by
          intro n; exact dep_mono (dep_splice (dep_const α) (dep_const β) (dep_comp E (dH n)))
            (Nat.max_le.2 ⟨Nat.zero_le k, Nat.max_le.2 ⟨Nat.zero_le k, Nat.le_refl k⟩⟩)
        have hv := valTailJump_eq hdepH (fun ω => Or.inl (hstH ω))
        have hnc : ∀ ω, ¬ isClimbAt (W.splice (W.constAct α) (fun s => E (H s)) (W.constAct β)) M' ω :=
          fun ω hcl => isClimbAt_not_stat hcl (hstH ω)
        have eJ : tailJump (W.splice (W.constAct α) (fun s => E (H s)) (W.constAct β)) M' = (fun _ => qZero) :=
          funext (fun ω => by unfold tailJump; rw [if_neg (hnc ω)])
        have eL : tailLim (W.splice (W.constAct α) (fun s => E (H s)) (W.constAct β)) M' =
                  (fun ω => @ite Q (qLe q0.val (tailLim H M ω)) (Classical.propDecidable _) α.val β.val) := by
          funext ω; unfold tailLim; rw [if_neg (hnc ω)]
          cases hMH ω with
          | inl hst =>
            have hncH : ¬ isClimbAt H M ω := fun hcl => isClimbAt_not_stat hcl hst
            rw [if_neg hncH]
            have eM' := hst M' (Nat.le_max_left M Nc)
            by_cases hq : qLe q0.val (H (M, ω)).val
            · rw [if_pos hq, W.splice_pos _ _ _ (by dsimp only [E]; rw [eM']; exact hq)]; rfl
            · rw [if_neg hq, W.splice_neg _ _ _ (by dsimp only [E]; rw [eM']; exact hq)]; rfl
          | inr hcl =>
            rw [if_pos hcl, if_pos (qLe_of_qLt q0.property.2)]
            have hEM' : E (H (M', ω)) := by
              rw [hcl M' (Nat.le_max_left M Nc)]; exact hNc M' (Nat.le_max_right M Nc)
            rw [W.splice_pos _ _ _ hEM']; rfl
        rw [eL, eJ] at hv
        exact qEq_trans hv (qEq_trans (qAdd_congr (qEq_refl _) (coinAvgQ_const k qZero)) (qAdd_zero_right _))
      have hle' := (qLe_congr (hbet_val g dg hMg) (hbet_val f df hMf)).1 hbet
      unfold coinAvgQ coinSumQ at hle'; rw [qDivPow2_le_iff] at hle'
      exact count_le_of_bet_sum_le hltαβ hle'
    -- Pick `qStar : QOpen` strictly above all stationary values of `f` and `g` on `allPrefixes k`!
    let statVal : CoinSpace → Q := fun ω =>
      qMax (@ite Q (isClimbAt f M ω) (Classical.propDecidable _) qZero (f (M, ω)).val)
           (@ite Q (isClimbAt g M ω) (Classical.propDecidable _) qZero (g (M, ω)).val)
    have hstat_lt1 : ∀ ω, qLe qZero (statVal ω) ∧ qLt (statVal ω) qOne := by
      intro ω; dsimp only [statVal]
      have h1' : qLe qZero (@ite Q (isClimbAt f M ω) (Classical.propDecidable _) qZero (f (M, ω)).val) ∧
                 qLt (@ite Q (isClimbAt f M ω) (Classical.propDecidable _) qZero (f (M, ω)).val) qOne := by
        by_cases hc : isClimbAt f M ω
        · rw [if_pos hc]; exact ⟨qLe_refl qZero, by decide⟩
        · rw [if_neg hc]; exact (f (M, ω)).property
      have h2' : qLe qZero (@ite Q (isClimbAt g M ω) (Classical.propDecidable _) qZero (g (M, ω)).val) ∧
                 qLt (@ite Q (isClimbAt g M ω) (Classical.propDecidable _) qZero (g (M, ω)).val) qOne := by
        by_cases hc : isClimbAt g M ω
        · rw [if_pos hc]; exact ⟨qLe_refl qZero, by decide⟩
        · rw [if_neg hc]; exact (g (M, ω)).property
      have hqMax_prop : ∀ a b : Q, (qLe qZero a ∧ qLt a qOne) → (qLe qZero b ∧ qLt b qOne) →
          qLe qZero (qMax a b) ∧ qLt (qMax a b) qOne := by
        intro a b ha hb; unfold qMax; by_cases h : qLe a b
        · rw [if_pos h]; exact hb
        · rw [if_neg h]; exact ha
      exact hqMax_prop _ _ h1' h2'
    have hne_pref : allPrefixes k ≠ [] := by
      intro hemp; have hlen := allPrefixes_len k; rw [hemp] at hlen; have hpos := pow2_pos k
      simp only [List.length_nil] at hlen; omega
    have hex_mm := list_attains_min_max statVal (allPrefixes k) hne_pref
    cases hex_mm with | intro _ h1m =>
    cases h1m with | intro _ h2m =>
    cases h2m with | intro ωmax h3m =>
    cases h3m with | intro _ hmax_all =>
    -- Set `qStar = (statVal ωmax + 1) / 2` ∈ `(statVal ωmax, 1)`!
    let qStarQ : Q := qDivPow2 (qAdd (statVal ωmax) qOne) 1
    have hqStar_bounds : qLt (statVal ωmax) qStarQ ∧ qLe qZero qStarQ ∧ qLt qStarQ qOne := by
      have h0 := (hstat_lt1 ωmax).1; have h1' := (hstat_lt1 ωmax).2
      have hdouble_lt : ∀ x y : Q, qLt x y → qLt x (qDivPow2 (qAdd x y) 1) ∧ qLt (qDivPow2 (qAdd x y) 1) y := by
        intro x y hxy
        have ex := qDivPow2_double x 0
        have ey := qDivPow2_double y 0
        have e0 : ∀ z : Q, qEq (qDivPow2 z 0) z := fun z => by
          unfold qEq qDivPow2 pow2; simp only [Int.ofNat_mul, Int.ofNat_one, Int.mul_one]
        constructor
        · exact qLt_of_le_of_lt (qLe_of_qEq (qEq_symm (qEq_trans ex (e0 x))))
            ((qDivPow2_lt_iff 1).2 (qAdd_strict_right (qLe_refl x) hxy))
        · exact qLt_of_lt_of_le ((qDivPow2_lt_iff 1).2 (qAdd_strict_left hxy (qLe_refl y)))
            (qLe_of_qEq (qEq_trans ey (e0 y)))
      have hd := hdouble_lt (statVal ωmax) qOne h1'
      exact ⟨hd.1, qLe_trans h0 (qLe_of_qLt hd.1), hd.2⟩
    let qStar : QOpen := ⟨qStarQ, hqStar_bounds.2.1, hqStar_bounds.2.2⟩
    have hclimb_iff_star : ∀ ω ∈ allPrefixes k,
        (qLe qStar.val (tailLim f M ω) ↔ isClimbAt f M ω) ∧
        (qLe qStar.val (tailLim g M ω) ↔ isClimbAt g M ω) := by
      intro ω hmem
      have hmx := (hmax_all ω hmem).2
      have hlt_star : qLt (statVal ω) qStar.val := qLt_of_le_of_lt hmx hqStar_bounds.1
      have hqMax_ge : ∀ a b : Q, qLe a (qMax a b) ∧ qLe b (qMax a b) := fun a b => by
        unfold qMax; by_cases h : qLe a b
        · rw [if_pos h]; exact ⟨h, qLe_refl b⟩
        · rw [if_neg h]; exact ⟨qLe_refl a, qLe_of_qLt ((qLt_iff_not_qLe _ _).2 h)⟩
      constructor
      · unfold tailLim; by_cases hc : isClimbAt f M ω
        · rw [if_pos hc]; exact ⟨fun _ => hc, fun _ => qLe_of_qLt qStar.property.2⟩
        · rw [if_neg hc]; constructor
          · intro hle
            have h1' : qLe (f (M, ω)).val (statVal ω) := by
              dsimp only [statVal]; rw [if_neg hc]; exact (hqMax_ge _ _).1
            exact False.elim ((qLt_iff_not_qLe _ _).1 (qLt_of_le_of_lt h1' hlt_star) hle)
          · intro h; exact False.elim (hc h)
      · unfold tailLim; by_cases hc : isClimbAt g M ω
        · rw [if_pos hc]; exact ⟨fun _ => hc, fun _ => qLe_of_qLt qStar.property.2⟩
        · rw [if_neg hc]; constructor
          · intro hle
            have h1' : qLe (g (M, ω)).val (statVal ω) := by
              dsimp only [statVal]; rw [if_neg hc]; exact (hqMax_ge _ _).2
            exact False.elim ((qLt_iff_not_qLe _ _).1 (qLt_of_le_of_lt h1' hlt_star) hle)
          · intro h; exact False.elim (hc h)
    -- 1. Count of jumps: `countPred (isClimbAt g M) ≤ countPred (isClimbAt f M)`!
    have hcount_congr : ∀ {P1 P2 : CoinSpace → Prop} (l : List CoinSpace),
        (∀ ω ∈ l, P1 ω ↔ P2 ω) → countPred P1 l = countPred P2 l := by
      intro P1 P2 l; induction l with
      | nil => intro _; rfl
      | cons x xs ih =>
        intro hall; unfold countPred
        rw [propext (hall x (List.Mem.head _)), ih (fun y hy => hall y (List.Mem.tail _ hy))]
    have hJ_count : countPred (isClimbAt g M) (allPrefixes k) ≤ countPred (isClimbAt f M) (allPrefixes k) := by
      rw [← hcount_congr (allPrefixes k) (fun ω hm => (hclimb_iff_star ω hm).2),
          ← hcount_congr (allPrefixes k) (fun ω hm => (hclimb_iff_star ω hm).1)]
      exact hcount_open qStar
    have hJ_le : qLe (coinAvgQ k (tailJump g M)) (coinAvgQ k (tailJump f M)) := by
      unfold coinAvgQ coinSumQ; rw [qDivPow2_le_iff]
      have eG := listSumQ_bet_eq (isClimbAt g M) qOne qZero (allPrefixes k)
      have eF := listSumQ_bet_eq (isClimbAt f M) qOne qZero (allPrefixes k)
      have hrep0 : ∀ n, qEq (repAdd n qZero) qZero := by
        intro n; induction n with
        | zero => exact qEq_refl qZero
        | succ n ih => change qEq (qAdd qZero (repAdd n qZero)) qZero
                       exact qEq_trans (qAdd_congr (qEq_refl qZero) ih) (qAdd_zero_right qZero)
      have hrep1 : ∀ m n, m ≤ n → qLe (repAdd m qOne) (repAdd n qOne) := by
        intro m n hle
        have hdiff : n = m + (n - m) := by omega
        rw [hdiff]
        have h0 : ∀ r, qLe qZero (repAdd r qOne) := by
          intro r; induction r with
          | zero => exact qLe_refl qZero
          | succ r ih => change qLe qZero (qAdd qOne (repAdd r qOne))
                         exact qLe_trans (qLe_of_qEq (qEq_symm (qAdd_zero_right qZero))) (qAdd_mono (by decide) ih)
        exact qLe_trans (qLe_of_qEq (qEq_symm (qAdd_zero_right _)))
          (qLe_trans (qAdd_mono (qLe_refl _) (h0 (n - m))) (qLe_of_qEq (qEq_symm (repAdd_add m (n - m) qOne))))
      have h1' := qEq_trans eG (qEq_trans (qAdd_congr (qEq_refl _) (hrep0 _)) (qAdd_zero_right _))
      have h2' := qEq_trans eF (qEq_trans (qAdd_congr (qEq_refl _) (hrep0 _)) (qAdd_zero_right _))
      exact (qLe_congr h1' h2').2 (hrep1 _ _ hJ_count)
    -- 2. FSD on `tailLim`: `∀ t : Q, countGeQ t (tailLim g) ≤ countGeQ t (tailLim f)`!
    have hL_dom : ∀ t : Q, countGeQ t ((allPrefixes k).map (tailLim g M)) ≤
                           countGeQ t ((allPrefixes k).map (tailLim f M)) := by
      intro t
      rw [← countPred_ge_eq_countGeQ, ← countPred_ge_eq_countGeQ]
      by_cases ht0 : qLt t qZero
      · -- `t < 0`: every `tailLim ≥ 0 > t`, so both counts equal `length`!
        have hall : ∀ (H : Nat × CoinSpace → QOpen), countPred (fun ω => qLe t (tailLim H M ω)) (allPrefixes k) = (allPrefixes k).length := by
          intro H
          have hp : ∀ ω, qLe t (tailLim H M ω) := fun ω => by
            unfold tailLim; by_cases hc : isClimbAt H M ω
            · rw [if_pos hc]; exact qLe_trans (qLe_of_qLt ht0) (by decide)
            · rw [if_neg hc]; exact qLe_trans (qLe_of_qLt ht0) (H (M, ω)).property.1
          have haux : ∀ l : List CoinSpace, countPred (fun ω => qLe t (tailLim H M ω)) l = l.length := by
            intro l; induction l with
            | nil => rfl
            | cons x xs ih => unfold countPred; rw [if_pos (hp x), ih]; simp; omega
          exact haux (allPrefixes k)
        rw [hall g, hall f]; exact Nat.le_refl _
      · have ht0' : qLe qZero t := by unfold qLt at ht0; unfold qLe; omega
        by_cases ht1 : qLt t qOne
        · exact hcount_open ⟨t, ht0', ht1⟩
        · have ht_ge1 : qLe qOne t := by unfold qLt at ht1; unfold qLe; omega
          by_cases hteq1 : qEq t qOne
          · -- `t = 1`: `1 ≤ tailLim ↔ isClimbAt`!
            have hiff1 : ∀ (H : Nat × CoinSpace → QOpen) (ω : CoinSpace),
                qLe t (tailLim H M ω) ↔ isClimbAt H M ω := fun H ω => by
              rw [qLe_congr hteq1 (qEq_refl _)]
              unfold tailLim; by_cases hc : isClimbAt H M ω
              · rw [if_pos hc]; exact ⟨fun _ => hc, fun _ => qLe_refl qOne⟩
              · rw [if_neg hc]; exact ⟨fun h => False.elim ((qLt_iff_not_qLe _ _).1 (H (M, ω)).property.2 h),
                                       fun h => False.elim (hc h)⟩
            rw [hcount_congr (allPrefixes k) (fun ω _ => hiff1 g ω),
                hcount_congr (allPrefixes k) (fun ω _ => hiff1 f ω)]
            exact hJ_count
          · -- `t > 1`: both counts are `0` since `tailLim ≤ 1`!
            have ht_gt1 : qLt qOne t := by unfold qLe at ht_ge1; unfold qEq at hteq1; unfold qLt; omega
            have hzero : ∀ (H : Nat × CoinSpace → QOpen), countPred (fun ω => qLe t (tailLim H M ω)) (allPrefixes k) = 0 := by
              intro H
              have hnp : ∀ ω, ¬ qLe t (tailLim H M ω) := fun ω hle => by
                have hle1 : qLe (tailLim H M ω) qOne := by
                  unfold tailLim; by_cases hc : isClimbAt H M ω
                  · rw [if_pos hc]; exact qLe_refl qOne
                  · rw [if_neg hc]; exact qLe_of_qLt (H (M, ω)).property.2
                exact (qLt_iff_not_qLe _ _).1 ht_gt1 (qLe_trans hle hle1)
              have haux : ∀ l : List CoinSpace, countPred (fun ω => qLe t (tailLim H M ω)) l = 0 := by
                intro l; induction l with
                | nil => rfl
                | cons x xs ih => unfold countPred; rw [if_neg (hnp x), ih]
              exact haux (allPrefixes k)
            rw [hzero g, hzero f]; exact Nat.le_refl 0
    have hL_le : qLe (coinAvgQ k (tailLim g M)) (coinAvgQ k (tailLim f M)) := by
      unfold coinAvgQ coinSumQ; rw [qDivPow2_le_iff]
      have hsum := list_fsd_sum_mono (xs := (allPrefixes k).map (tailLim f M))
        (ys := (allPrefixes k).map (tailLim g M))
        (by rw [List.length_map, List.length_map]) hL_dom id (fun _ _ h => h)
      rw [List.map_id, List.map_id] at hsum; exact hsum
    change qLe (valTailJump g) (valTailJump f)
    rw [qLe_congr (valTailJump_eq dg hMg) (valTailJump_eq df hMf)]
    exact qAdd_mono hL_le hJ_le
  -- P6: on `F_ua`, `valTailJump = coinAvgQ`!
  have h6 : W.P6_Fineness R := by
    intro α f g ⟨f₀, ⟨kf, hkf⟩, ef⟩ _
    have hvf := valTailJump_ua hkf ef
    constructor
    · intro hfg
      have hlt : qLt (valTailJump g) (coinAvgQ kf (fun ω => (f₀ ω).val)) :=
        qLt_of_lt_of_le ((qLt_iff_not_qLe _ _).2 hfg.2) (qLe_of_qEq hvf)
      let ⟨m, hm⟩ := exists_invPow2_lt hlt
      let P : Fin (pow2 m) → Nat × CoinSpace → Prop := fun j s => coinCell m j s.2
      refine ⟨pow2 m, P, ⟨fun j => ⟨coinCell m j, ⟨m, dep_coinCell m j⟩, fun _ _ => Iff.rfl⟩,
        fun s => coinCell_cover m s.2, fun j k s hj hk => coinCell_disjoint m j k s.2 hj hk⟩, fun j => ?_⟩
      let h₀ := spliceFn (fun _ => α) (coinCell m j) f₀
      have dh₀ : DependsOn (Nat.max kf m) h₀ := dep_mono (dep_splice (dep_const α) hkf (dep_coinCell m j))
        (Nat.max_le.2 ⟨Nat.zero_le _, Nat.max_le.2 ⟨Nat.le_max_left kf m, Nat.le_max_right kf m⟩⟩)
      have eh : ∀ n ω, W.splice (W.constAct α) (P j) f (n, ω) = h₀ ω := fun n ω => by
        dsimp only [h₀, P]; unfold SWSpace.splice spliceFn; rw [ef n ω]; rfl
      have bd := (coinAvgQ_change_on_cell (k := Nat.max kf m) (m := m) (j := j)
        (dep_mono (dep_comp Subtype.val hkf) (Nat.le_max_left kf m)) (dep_comp Subtype.val dh₀)
        (fun ω => ⟨(f₀ ω).property.1, qLe_of_qLt (f₀ ω).property.2⟩)
        (fun ω => ⟨(h₀ ω).property.1, qLe_of_qLt (h₀ ω).property.2⟩)
        (fun ω hnc => by dsimp only [h₀]; unfold spliceFn; rw [if_neg hnc])).1
      have ef_eq := coinAvgQ_eq_of_dep (dep_comp Subtype.val hkf) (dep_mono (dep_comp Subtype.val hkf) (Nat.le_max_left kf m))
      have hgt : qLt (valTailJump g) (valTailJump (W.splice (W.constAct α) (P j) f)) := by
        rw [qLt_iff_not_qLe]; intro hle
        have s1 := qLe_trans (qLe_of_qEq ef_eq) (qLe_trans bd (qAdd_mono (qLe_trans (qLe_of_qEq (valTailJump_ua dh₀ eh).symm) hle) (qLe_refl _)))
        exact (qLt_iff_not_qLe _ _).1 hm s1
      exact ⟨qLe_of_qLt hgt, (qLt_iff_not_qLe _ _).1 hgt⟩
    · intro hgf
      have hlt : qLt (coinAvgQ kf (fun ω => (f₀ ω).val)) (valTailJump g) :=
        qLt_of_le_of_lt (qLe_of_qEq hvf.symm) ((qLt_iff_not_qLe _ _).2 hgf.2)
      let ⟨m, hm⟩ := exists_invPow2_lt hlt
      let P : Fin (pow2 m) → Nat × CoinSpace → Prop := fun j s => coinCell m j s.2
      refine ⟨pow2 m, P, ⟨fun j => ⟨coinCell m j, ⟨m, dep_coinCell m j⟩, fun _ _ => Iff.rfl⟩,
        fun s => coinCell_cover m s.2, fun j k s hj hk => coinCell_disjoint m j k s.2 hj hk⟩, fun j => ?_⟩
      let h₀ := spliceFn (fun _ => α) (coinCell m j) f₀
      have dh₀ : DependsOn (Nat.max kf m) h₀ := dep_mono (dep_splice (dep_const α) hkf (dep_coinCell m j))
        (Nat.max_le.2 ⟨Nat.zero_le _, Nat.max_le.2 ⟨Nat.le_max_left kf m, Nat.le_max_right kf m⟩⟩)
      have eh : ∀ n ω, W.splice (W.constAct α) (P j) f (n, ω) = h₀ ω := fun n ω => by
        dsimp only [h₀, P]; unfold SWSpace.splice spliceFn; rw [ef n ω]; rfl
      have bd := (coinAvgQ_change_on_cell (k := Nat.max kf m) (m := m) (j := j)
        (dep_mono (dep_comp Subtype.val hkf) (Nat.le_max_left kf m)) (dep_comp Subtype.val dh₀)
        (fun ω => ⟨(f₀ ω).property.1, qLe_of_qLt (f₀ ω).property.2⟩)
        (fun ω => ⟨(h₀ ω).property.1, qLe_of_qLt (h₀ ω).property.2⟩)
        (fun ω hnc => by dsimp only [h₀]; unfold spliceFn; rw [if_neg hnc])).2
      have ef_eq := coinAvgQ_eq_of_dep (dep_mono (dep_comp Subtype.val hkf) (Nat.le_max_left kf m)) (dep_comp Subtype.val hkf)
      have hgt : qLt (valTailJump (W.splice (W.constAct α) (P j) f)) (valTailJump g) :=
        qLt_of_le_of_lt (qLe_trans (qLe_of_qEq (valTailJump_ua dh₀ eh))
          (qLe_trans bd (qAdd_mono (qLe_of_qEq ef_eq) (qLe_refl _)))) hm
      exact ⟨qLe_of_qLt hgt, (qLt_iff_not_qLe _ _).1 hgt⟩
  -- ¬ P7: `f*(n, ω) = climbQ n` (`V = 2`) vs `g(n, ω) = if ω 0 then climbQ n else 0` (`V = 1`) on `A = S`!
  have hnot7 : ¬ W.P7_GSW R := by
    intro h7
    let fStar : Nat × CoinSpace → QOpen := fun s => climbQ s.1
    let gStar : Nat × CoinSpace → QOpen := fun s => if s.2 0 = true then climbQ s.1 else qoZero
    have hfStar : W.isAct fStar := ⟨0, 0, fun n => dep_const (climbQ n), fun _ => Or.inr (fun _ _ => rfl)⟩
    have hgStar : W.isAct gStar :=
      ⟨1, 0, fun n ω₁ ω₂ heq => by dsimp only [gStar]; rw [heq 0 Nat.zero_lt_one],
       fun ω => by by_cases hbit : ω 0 = true
                   · right; intro n _; dsimp only [gStar]; rw [if_pos hbit]
                   · left; intro n _; dsimp only [gStar]; rw [if_neg hbit, if_neg hbit]⟩
    have hvf : qEq (valTailJump fStar) (qOfInt 2) := by
      have hv := valTailJump_eq (f := fStar) (k := 0) (N := 0) (fun n => dep_const (climbQ n)) (fun _ => Or.inr (fun _ _ => rfl))
      have hclStar : ∀ ω, isClimbAt fStar 0 ω := fun _ _ _ => rfl
      have eL : tailLim fStar 0 = (fun _ => qOne) := funext (fun ω => by unfold tailLim; rw [if_pos (hclStar ω)])
      have eJ : tailJump fStar 0 = (fun _ => qOne) := funext (fun ω => by unfold tailJump; rw [if_pos (hclStar ω)])
      rw [eL, eJ] at hv
      have h11 : qEq (qAdd qOne qOne) (qOfInt 2) := by decide
      exact qEq_trans hv (qEq_trans (qAdd_congr (coinAvgQ_const 0 qOne) (coinAvgQ_const 0 qOne)) h11)
    have hvg : qEq (valTailJump gStar) qOne := by
      have hv := valTailJump_eq (f := gStar) (k := 1) (N := 0)
        (fun n ω₁ ω₂ heq => by dsimp only [gStar]; rw [heq 0 Nat.zero_lt_one])
        (fun ω => by by_cases hbit : ω 0 = true
                     · right; intro n _; dsimp only [gStar]; rw [if_pos hbit]
                     · left; intro n _; dsimp only [gStar]; rw [if_neg hbit, if_neg hbit])
      have hcl_iff : ∀ ω, isClimbAt gStar 0 ω ↔ ω 0 = true := by
        intro ω; constructor
        · intro hcl; apply Classical.byContradiction; intro hnot
          exact isClimbAt_not_stat hcl (fun n _ => by dsimp only [gStar]; rw [if_neg hnot, if_neg hnot])
        · intro hbit n _; dsimp only [gStar]; rw [if_pos hbit]
      have eL : tailLim gStar 0 = (fun ω => if ω 0 = true then qOne else qZero) := funext (fun ω => by
        unfold tailLim; by_cases hbit : ω 0 = true
        · rw [if_pos ((hcl_iff ω).2 hbit), if_pos hbit]
        · rw [if_neg (fun h => hbit ((hcl_iff ω).1 h)), if_neg hbit]; dsimp only [gStar]; rw [if_neg hbit]; rfl)
      have eJ : tailJump gStar 0 = (fun ω => if ω 0 = true then qOne else qZero) := funext (fun ω => by
        unfold tailJump; by_cases hbit : ω 0 = true
        · rw [if_pos ((hcl_iff ω).2 hbit), if_pos hbit]
        · rw [if_neg (fun h => hbit ((hcl_iff ω).1 h)), if_neg hbit])
      rw [eL, eJ] at hv
      have hc : qEq (qAdd (coinAvgQ 1 (fun ω => if ω 0 = true then qOne else qZero))
                          (coinAvgQ 1 (fun ω => if ω 0 = true then qOne else qZero))) qOne := by
        unfold coinAvgQ coinSumQ allPrefixes listSumQ; dsimp only [consBit, List.map, List.append]; decide
      exact qEq_trans hv hc
    have hres : R gStar fStar :=
      (h7 fStar gStar (fun _ => True) hfStar hgStar W.ev_univ ⟨W.s0, trivial⟩
        (fun _ _ _ _ _ _ _ => trivial)).2 (fun s _ => by
          rw [W.splice_eq_left]
          change qLe (valTailJump (W.constAct (fStar s))) (valTailJump gStar)
          rw [qLe_congr (hval_const (fStar s)) hvg]
          exact qLe_of_qLt (fStar s).property.2)
    change qLe (valTailJump fStar) (valTailJump gStar) at hres
    rw [qLe_congr hvf hvg] at hres; exact absurd hres (by decide)
  exact ⟨W, R, h1, hmeas, h2, ⟨h3a, h3b⟩, h4, h53, h6, hnot7⟩

/-!
### Stage 3D: Completing the Exact $2 \times 2$ Order-Theoretic Duality With Savage (1954) / Hartmann (2020)

In Savage's (1954) universal SEU framework (where every event and act is unambiguous),
Hartmann (2020, *Econometrica*) proves that P3 follows from `P1_Complete + P2 + Savage_P4 + Savage_P7`
**without Transitivity**. Below we formalize BOTH halves of the Savage row directly inside `SWSpace`:
1. `Savage_P3_of_complete_no_trans`: Machine-verified proof of Hartmann's theorem (zero Transitivity!).
2. `countermodel_Savage_drop_Complete_breaks_P3b` (**Countermodel 10**): Replacing `P1_Complete` with
   `P1_Refl + P1_Trans` in Savage (keeping Universal P2, Savage P4, `P5_ThreeConseq`, both Savage P7
   and Gilboa/SW P7, and P3a) strictly breaks BOTH verbatim and strict-form Savage P3b!
   Together with Theorem 1 (`P3a`/`P3b` without Completeness in Sarin–Wakker) and Countermodel 9
   (`¬ P1_Trans` breaks P3a in Sarin–Wakker), this establishes the complete, sharp $2 \times 2$
   Completeness/Transitivity Duality Theorem between SEU and CEU.
-/

namespace SWSpace

/-- Universal Sure-Thing Principle (Savage P2 on all events and acts). -/
def P2_Universal (W : SWSpace) (R : W.Pref) : Prop :=
  ∀ A f g h h', W.isEvent A → W.isAct f → W.isAct g → W.isAct h → W.isAct h' →
    (R (W.splice f A h) (W.splice g A h) ↔ R (W.splice f A h') (W.splice g A h'))

/-- Global null event (Savage 1954, p. 24): `g1 A h ~ g2 A h` for all `g1, g2, h ∈ F`. -/
def Savage_IsNull (W : SWSpace) (R : W.Pref) (A : W.S → Prop) : Prop :=
  ∀ g1 g2 h, W.isAct g1 → W.isAct g2 → W.isAct h →
    W.indiff R (W.splice g1 A h) (W.splice g2 A h)

/-- Savage's Weak Comparative Probability (Savage P4, p. 31): binary-bet invariance. -/
def Savage_P4 (W : SWSpace) (R : W.Pref) : Prop :=
  ∀ A B α β α' β', W.isEvent A → W.isEvent B → W.cStrict R α β → W.cStrict R α' β' →
    R (W.splice (W.constAct α) A (W.constAct β)) (W.splice (W.constAct α) B (W.constAct β)) →
    R (W.splice (W.constAct α') A (W.constAct β')) (W.splice (W.constAct α') B (W.constAct β'))

/-- Savage's Unrestricted Dominance (Savage P7, splice form): dominance on ANY nonempty event `A`
    (without `f`-convexity). -/
def Savage_P7 (W : SWSpace) (R : W.Pref) : Prop :=
  ∀ f g A, W.isAct f → W.isAct g → W.isEvent A → (∃ s, A s) →
    ((∀ s, A s → R (W.splice (W.constAct (f s)) A f) g) → R f g) ∧
    ((∀ s, A s → R g (W.splice (W.constAct (f s)) A f)) → R g f)

/-- Verbatim Savage (1954, p. 77) Conditional-Preference Dominance (for arbitrary background `h ∈ F`):
    `(∀ s ∈ A, f(s) A h ≽ g A h) → f A h ≽ g A h` and `(∀ s ∈ A, f A h ≽ g(s) A h) → f A h ≽ g A h`. -/
def Savage_P7_Cond (W : SWSpace) (R : W.Pref) : Prop :=
  ∀ f g h A, W.isAct f → W.isAct g → W.isAct h → W.isEvent A → (∃ s, A s) →
    ((∀ s, A s → R (W.splice (W.constAct (f s)) A h) (W.splice g A h)) → R (W.splice f A h) (W.splice g A h)) ∧
    ((∀ s, A s → R (W.splice f A h) (W.splice (W.constAct (g s)) A h)) → R (W.splice f A h) (W.splice g A h))

/-- Savage's Postulate P3b (verbatim, global nonnull events). -/
def Savage_P3b (W : SWSpace) (R : W.Pref) : Prop :=
  ∀ A f α β, W.isEvent A → ¬ W.Savage_IsNull R A → W.isAct f →
    R (W.splice (W.constAct α) A f) (W.splice (W.constAct β) A f) → W.cPref R α β

/-- Savage's Postulate P3b (strict form, global nonnull events). -/
def Savage_P3b_StrictForm (W : SWSpace) (R : W.Pref) : Prop :=
  ∀ A f α β, W.isEvent A → ¬ W.Savage_IsNull R A → W.isAct f →
    W.cStrict R α β → W.strict R (W.splice (W.constAct α) A f) (W.splice (W.constAct β) A f)

/--
**Theorem 4A (Hartmann, 2020, formalized in Lean 4 — ZERO Transitivity!)**:
In Savage's framework, `P1_Complete + P2_Universal + Savage_P4 + Savage_P7` implies FULL Savage P3
(both `P3a_WeakMono` and verbatim `Savage_P3b`), using Completeness and ZERO Transitivity.
-/
theorem Savage_P3_of_complete_no_trans (W : SWSpace) {R : W.Pref}
    (hcomp : W.P1_Complete R) (h2 : W.P2_Universal R)
    (h4 : W.Savage_P4 R) (h7 : W.Savage_P7 R) :
    W.P3a_WeakMono R ∧ W.Savage_P3b R := by
  have hrefl := W.P1_refl_of_complete hcomp
  have h3a : W.P3a_WeakMono R := by
    intro A f α β hA hf hαβ
    let g := W.splice (W.constAct α) A (W.constAct β)
    have hg : W.isAct g := W.isAct_splice (W.const_act α) (W.const_act β) hA
    have hbet : R g (W.constAct β) :=
      (h7 g (W.constAct β) (fun _ => True) hg (W.const_act β) W.ev_univ ⟨W.s0, trivial⟩).1 (fun s _ => by
        rw [W.splice_eq_left]; dsimp only [g]
        by_cases ha : A s
        · rw [W.splice_pos _ _ _ ha]; exact hαβ
        · rw [W.splice_neg _ _ _ ha]; exact hrefl _ (W.const_act β))
    have hβeq : W.constAct β = W.splice (W.constAct β) A (W.constAct β) := by
      funext s; by_cases ha : A s
      · rw [W.splice_pos _ _ _ ha]
      · rw [W.splice_neg _ _ _ ha]
    rw [hβeq] at hbet
    exact (h2 A (W.constAct α) (W.constAct β) (W.constAct β) f hA
      (W.const_act α) (W.const_act β) (W.const_act β) hf).1 hbet
  have h3b : W.Savage_P3b R := by
    intro A f α β hA hnn hf hbet
    apply Classical.byContradiction; intro hnot
    have hβα : W.cStrict R β α :=
      ⟨match hcomp _ _ (W.const_act α) (W.const_act β) with
       | Or.inl h => False.elim (hnot h) | Or.inr h => h, hnot⟩
    -- Notice `A` must be nonempty (otherwise `A` is trivially null!).
    have hAne : ∃ s, A s := by
      apply Classical.byContradiction; intro hemp
      apply hnn; intro g1 g2 h _ hg2 hh
      have heq : W.splice g1 A h = W.splice g2 A h := funext (fun s => by
        rw [W.splice_neg _ _ _ (fun ha => hemp ⟨s, ha⟩), W.splice_neg _ _ _ (fun ha => hemp ⟨s, ha⟩)])
      rw [heq]; exact ⟨hrefl _ (W.isAct_splice hg2 hh hA), hrefl _ (W.isAct_splice hg2 hh hA)⟩
    -- Step 1: P2 changes outside `f` to `α`: `α A α ≽ β A α`, i.e., `β ∅ α ≽ β A α`!
    have hαAα := (h2 A (W.constAct α) (W.constAct β) f (W.constAct α) hA
      (W.const_act α) (W.const_act β) hf (W.const_act α)).1 hbet
    have eL : W.splice (W.constAct α) A (W.constAct α) =
              W.splice (W.constAct β) (fun _ => False) (W.constAct α) := by
      funext s; rw [W.splice_neg (W.constAct β) (W.constAct α) (fun _ => False) (fun h => h)]
      by_cases ha : A s
      · rw [W.splice_pos _ _ _ ha]
      · rw [W.splice_neg _ _ _ ha]
    rw [eL] at hαAα
    -- Step 2: By Savage P4 + Completeness + `h3a`, `δ A h ≽ γ A h` for ALL `γ, δ : C` and ALL `h ∈ F`!
    have hall_const : ∀ (γ δ : W.C) (h : W.S → W.C), W.isAct h →
        R (W.splice (W.constAct δ) A h) (W.splice (W.constAct γ) A h) := by
      intro γ δ h hh
      by_cases hδγ : W.cPref R δ γ
      · exact h3a A h δ γ hA hh hδγ
      · have hγδ : W.cStrict R γ δ :=
          ⟨match hcomp _ _ (W.const_act δ) (W.const_act γ) with
           | Or.inl h' => False.elim (hδγ h') | Or.inr h' => h', hδγ⟩
        have htr := h4 (fun _ => False) A β α γ δ W.ev_empty hA hβα hγδ hαAα
        have e1 : W.splice (W.constAct γ) (fun _ => False) (W.constAct δ) =
                  W.splice (W.constAct δ) A (W.constAct δ) := by
          funext s; rw [W.splice_neg (W.constAct γ) (W.constAct δ) (fun _ => False) (fun h => h)]
          by_cases ha : A s
          · rw [W.splice_pos _ _ _ ha]
          · rw [W.splice_neg _ _ _ ha]
        rw [e1] at htr
        exact (h2 A (W.constAct δ) (W.constAct γ) (W.constAct δ) h hA
          (W.const_act δ) (W.const_act γ) (W.const_act δ) hh).1 htr
    -- Step 3: Two nested applications of unrestricted `Savage_P7` on `A` (ZERO Transitivity!) show `A` is null!
    have hdir : ∀ g1 g2 h, W.isAct g1 → W.isAct g2 → W.isAct h →
        R (W.splice g1 A h) (W.splice g2 A h) := by
      intro g1 g2 h hg1 hg2 hh
      have h1a := W.isAct_splice hg1 hh hA
      have h2a := W.isAct_splice hg2 hh hA
      apply (h7 (W.splice g1 A h) (W.splice g2 A h) A h1a h2a hA hAne).1
      intro s hs
      have hsp1 : W.splice (W.constAct (W.splice g1 A h s)) A (W.splice g1 A h) =
                  W.splice (W.constAct (g1 s)) A h := by
        funext t; by_cases ha : A t
        · rw [W.splice_pos _ _ _ ha, W.splice_pos _ _ _ ha, W.splice_pos _ _ _ hs]
        · rw [W.splice_neg _ _ _ ha, W.splice_neg _ _ _ ha, W.splice_neg _ _ _ ha]
      rw [hsp1]
      apply (h7 (W.splice g2 A h) (W.splice (W.constAct (g1 s)) A h) A h2a
        (W.isAct_splice (W.const_act (g1 s)) hh hA) hA hAne).2
      intro t ht
      have hsp2 : W.splice (W.constAct (W.splice g2 A h t)) A (W.splice g2 A h) =
                  W.splice (W.constAct (g2 t)) A h := by
        funext u; by_cases ha : A u
        · rw [W.splice_pos _ _ _ ha, W.splice_pos _ _ _ ha, W.splice_pos _ _ _ ht]
        · rw [W.splice_neg _ _ _ ha, W.splice_neg _ _ _ ha, W.splice_neg _ _ _ ha]
      rw [hsp2]
      exact hall_const (g2 t) (g1 s) h hh
    exact hnn (fun g1 g2 h hg1 hg2 hh => ⟨hdir g1 g2 h hg1 hg2 hh, hdir g2 g1 h hg2 hg1 hh⟩)
  exact ⟨h3a, h3b⟩

end SWSpace

/--
**Stage 3D — Countermodel 10 (Completeness Is Strictly Necessary in Hartmann, 2020 / Savage SEU)**:
Two-sheeted consequence space `C = Fin 3 × Bool` on `S = Bool` with `P(false) = 1, P(true) = 0`:
`R f g ↔ (∀ s, (f s).2 = (g s).2) ∧ (g false).1.val ≤ (f false).1.val`.
Satisfies `P1_Refl, P1_Trans, P2_Universal, Savage_P4, P5_ThreeConseq, Savage_P7, P7_GSW, P3a_WeakMono`,
while violating `P1_Complete` AND BOTH verbatim `Savage_P3b` and strict-form `Savage_P3b_StrictForm`!
-/
theorem countermodel_Savage_drop_Complete_breaks_P3b :
    ∃ (W : SWSpace) (R : W.Pref),
      W.P1_Refl R ∧ W.P1_Trans R ∧ W.P2_Universal R ∧ W.Savage_P4 R ∧
      W.P5_ThreeConseq R ∧ W.Savage_P7 R ∧ W.Savage_P7_Cond R ∧ W.P7_GSW R ∧ W.P3a_WeakMono R ∧
      ¬ W.P1_Complete R ∧ ¬ W.Savage_P3b R ∧ ¬ W.Savage_P3b_StrictForm R := by
  let W := SW_Discrete Bool false (Fin 3 × Bool)
  let R : W.Pref := fun f g =>
    (∀ s : Bool, (f s).2 = (g s).2) ∧ (g false).1.val ≤ (f false).1.val
  have hrefl : W.P1_Refl R := fun _ _ => ⟨fun _ => rfl, Nat.le_refl _⟩
  have htr : W.P1_Trans R := fun _ _ _ _ _ _ h12 h23 =>
    ⟨fun s => (h12.1 s).trans (h23.1 s), Nat.le_trans h23.2 h12.2⟩
  have h2 : W.P2_Universal R := by
    intro A f g h h' _ _ _ _ _
    constructor <;> intro ⟨hsheet, hval⟩ <;> constructor
    · intro s; by_cases ha : A s
      · have hs := hsheet s; rw [W.splice_pos _ _ _ ha, W.splice_pos _ _ _ ha] at hs ⊢; exact hs
      · rw [W.splice_neg _ _ _ ha, W.splice_neg _ _ _ ha]
    · by_cases ha : A false
      · rw [W.splice_pos _ _ _ ha, W.splice_pos _ _ _ ha] at hval ⊢; exact hval
      · rw [W.splice_neg _ _ _ ha, W.splice_neg _ _ _ ha]; exact Nat.le_refl _
    · intro s; by_cases ha : A s
      · have hs := hsheet s; rw [W.splice_pos _ _ _ ha, W.splice_pos _ _ _ ha] at hs ⊢; exact hs
      · rw [W.splice_neg _ _ _ ha, W.splice_neg _ _ _ ha]
    · by_cases ha : A false
      · rw [W.splice_pos _ _ _ ha, W.splice_pos _ _ _ ha] at hval ⊢; exact hval
      · rw [W.splice_neg _ _ _ ha, W.splice_neg _ _ _ ha]; exact Nat.le_refl _
  have hcStrict_iff : ∀ α β : Fin 3 × Bool, W.cStrict R α β ↔ α.2 = β.2 ∧ β.1.val < α.1.val := by
    intro α β; constructor
    · intro ⟨⟨hs, hv⟩, hnot⟩
      dsimp only [SWSpace.constAct] at hv
      refine ⟨hs false, ?_⟩
      apply Classical.byContradiction; intro hle
      exact hnot ⟨fun _ => (hs false).symm, by dsimp only [SWSpace.constAct]; omega⟩
    · intro ⟨hs, hlt⟩
      exact ⟨⟨fun _ => hs, by dsimp only [SWSpace.constAct]; omega⟩,
             fun ⟨_, hv⟩ => by dsimp only [SWSpace.constAct] at hv; omega⟩
  have h4 : W.Savage_P4 R := by
    intro A B α β α' β' _ _ hαβ hαβ' ⟨_, hval⟩
    have h1 := (hcStrict_iff α β).1 hαβ
    have h2' := (hcStrict_iff α' β').1 hαβ'
    constructor
    · intro s; by_cases ha : A s <;> by_cases hb : B s
      · rw [W.splice_pos _ _ _ ha, W.splice_pos _ _ _ hb]
      · rw [W.splice_pos _ _ _ ha, W.splice_neg _ _ _ hb]; exact h2'.1
      · rw [W.splice_neg _ _ _ ha, W.splice_pos _ _ _ hb]; exact h2'.1.symm
      · rw [W.splice_neg _ _ _ ha, W.splice_neg _ _ _ hb]
    · by_cases ha : A false <;> by_cases hb : B false
      · rw [W.splice_pos _ _ _ ha, W.splice_pos _ _ _ hb]; exact Nat.le_refl _
      · rw [W.splice_pos _ _ _ ha, W.splice_neg _ _ _ hb]; exact Nat.le_of_lt h2'.2
      · rw [W.splice_neg _ _ _ ha, W.splice_pos _ _ _ hb] at hval; change α.1.val ≤ β.1.val at hval; omega
      · rw [W.splice_neg _ _ _ ha, W.splice_neg _ _ _ hb]; exact Nat.le_refl _
  have h53 : W.P5_ThreeConseq R :=
    ⟨(2, false), (1, false), (0, false),
     (hcStrict_iff _ _).2 ⟨rfl, by decide⟩,
     (hcStrict_iff _ _).2 ⟨rfl, by decide⟩⟩
  have h7sav : W.Savage_P7 R := by
    intro f g A _ _ _ ⟨s0, hs0⟩
    constructor
    · intro hall; constructor
      · intro s; by_cases ha : A s
        · have hs := (hall s ha).1 s; rw [W.splice_pos _ _ _ ha] at hs; exact hs
        · have hs := (hall s0 hs0).1 s; rw [W.splice_neg _ _ _ ha] at hs; exact hs
      · by_cases ha : A false
        · have hv := (hall false ha).2; rw [W.splice_pos _ _ _ ha] at hv; exact hv
        · have hv := (hall s0 hs0).2; rw [W.splice_neg _ _ _ ha] at hv; exact hv
    · intro hall; constructor
      · intro s; by_cases ha : A s
        · have hs := (hall s ha).1 s; rw [W.splice_pos _ _ _ ha] at hs; exact hs
        · have hs := (hall s0 hs0).1 s; rw [W.splice_neg _ _ _ ha] at hs; exact hs
      · by_cases ha : A false
        · have hv := (hall false ha).2; rw [W.splice_pos _ _ _ ha] at hv; exact hv
        · have hv := (hall s0 hs0).2; rw [W.splice_neg _ _ _ ha] at hv; exact hv
  have h7cond : W.Savage_P7_Cond R := by
    intro f g h A _ _ _ _ _
    constructor
    · intro hall; constructor
      · intro s; by_cases ha : A s
        · have hs := (hall s ha).1 s; rw [W.splice_pos _ _ _ ha, W.splice_pos _ _ _ ha] at hs ⊢; exact hs
        · rw [W.splice_neg _ _ _ ha, W.splice_neg _ _ _ ha]
      · by_cases ha : A false
        · have hv := (hall false ha).2; rw [W.splice_pos _ _ _ ha, W.splice_pos _ _ _ ha] at hv ⊢; exact hv
        · rw [W.splice_neg _ _ _ ha, W.splice_neg _ _ _ ha]; exact Nat.le_refl _
    · intro hall; constructor
      · intro s; by_cases ha : A s
        · have hs := (hall s ha).1 s; rw [W.splice_pos _ _ _ ha, W.splice_pos _ _ _ ha] at hs ⊢; exact hs
        · rw [W.splice_neg _ _ _ ha, W.splice_neg _ _ _ ha]
      · by_cases ha : A false
        · have hv := (hall false ha).2; rw [W.splice_pos _ _ _ ha, W.splice_pos _ _ _ ha] at hv ⊢; exact hv
        · rw [W.splice_neg _ _ _ ha, W.splice_neg _ _ _ ha]; exact Nat.le_refl _
  have h7sw : W.P7_GSW R := fun f g A hf hg hA hne _ => h7sav f g A hf hg hA hne
  have h3a : W.P3a_WeakMono R := by
    intro A f α β _ _ ⟨hs, hv⟩; constructor
    · intro s; by_cases ha : A s
      · rw [W.splice_pos _ _ _ ha, W.splice_pos _ _ _ ha]; exact hs s
      · rw [W.splice_neg _ _ _ ha, W.splice_neg _ _ _ ha]
    · by_cases ha : A false
      · rw [W.splice_pos _ _ _ ha, W.splice_pos _ _ _ ha]; exact hv
      · rw [W.splice_neg _ _ _ ha, W.splice_neg _ _ _ ha]; exact Nat.le_refl _
  have hnotComp : ¬ W.P1_Complete R := by
    intro hc
    cases hc (W.constAct (0, false)) (W.constAct (0, true)) trivial trivial with
    | inl h => exact Bool.noConfusion (h.1 false)
    | inr h => exact Bool.noConfusion (h.1 false)
  let A : Bool → Prop := fun b => b = true
  have hAnn : ¬ W.Savage_IsNull R A := by
    intro hnull
    have h := (hnull (W.constAct (0, false)) (W.constAct (0, true)) (W.constAct (0, false))
      trivial trivial trivial).1.1 true
    have hAtrue : A true := rfl
    rw [W.splice_pos _ _ _ hAtrue, W.splice_pos _ _ _ hAtrue] at h
    exact Bool.noConfusion h
  have hbet : R (W.splice (W.constAct (0, false)) A (W.constAct (0, false)))
                (W.splice (W.constAct (1, false)) A (W.constAct (0, false))) := by
    constructor
    · intro s; by_cases ha : A s
      · rw [W.splice_pos _ _ _ ha, W.splice_pos _ _ _ ha]; rfl
      · rw [W.splice_neg _ _ _ ha, W.splice_neg _ _ _ ha]
    · rw [W.splice_neg _ _ _ (by decide), W.splice_neg _ _ _ (by decide)]; exact Nat.le_refl 0
  have hnot3b : ¬ W.Savage_P3b R := by
    intro h3b
    have h := (h3b A (W.constAct (0, false)) (0, false) (1, false) trivial hAnn trivial hbet).2
    change (1 : Nat) ≤ 0 at h; omega
  have hnot3bs : ¬ W.Savage_P3b_StrictForm R := by
    intro h3bs
    have hst := h3bs A (W.constAct (0, false)) (1, false) (0, false) trivial hAnn trivial
      ((hcStrict_iff _ _).2 ⟨rfl, by decide⟩)
    exact hst.2 hbet
  exact ⟨W, R, hrefl, htr, h2, h4, h53, h7sav, h7cond, h7sw, h3a, hnotComp, hnot3b, hnot3bs⟩

/-!
## Part VIII: JET-Caliber Structural Extensions (All Five Upgrades Machine-Verified)

1. **Upgrade 1 — Sub-Threshold ($|\mathcal{C}/{\sim}| = 2$) Representation Theorem Core**:
   - `two_conseq_prob_calibrated_suff`: Sufficiency of ANY probability-calibrated set function
     `v : (S → Prop) → Q` (arbitrary on ambiguous events, finitely additive & fine on `A_ua`,
     bounded in `[0, 1]`) for `{P1, CumMeasurable, P2, P4, P5, P6, P7}` on a 2-consequence space.
   - `two_conseq_qual_prob_and_fine_on_UA`: Algebraic necessity core proving that `{P1, P2, P4, P5, P6, P7}`
     under `|C/~| = 2` forces `P3a_UAMono`, global bounds `S ≽_ℓ A ≽_ℓ ∅`, disjoint-union additivity and
     qualitative fineness of `≽_ℓ` on `A_ua`, and act-to-event reduction `f ~ α E_f β`.

2. **Upgrade 2 — Cross-Model Taxonomy (Machina & Schmeidler 1992; Gilboa 1987)**:
   - `MS_P3_of_constComplete_indiffSub`: Under Machina & Schmeidler's `P4*` + `Savage_P7` + `P1_ConstComplete`
     (ZERO P2, ZERO Transitivity, ZERO `|C/~| ≥ 3`, ZERO P5, ZERO P6), strict-premise `P3a` holds unconditionally,
     and full `P3a ∧ Savage_P3b` holds under consequence indifference substitution (`IndiffSub`).
   - `countermodel_MS_indiffSub_independent`: New 2-state, 3-consequence countermodel proving that unlike Savage
     (where P2 gives indifference substitution automatically), `IndiffSub` is strictly independent of `P1 + P4* + P7`!
   - `Gilboa_P2_com_tautology_on_two_conseq` & `P3_not_redundant_two_conseq_with_Gilboa_P2com`:
     Proving that Gilboa's (1987) mutually comonotonic STP (`Gilboa_P2_com`) is a tautology when `|C/~| = 2`,
     so the polynomial non-monotonic capacity `ψ(x, y)` ALSO satisfies `Gilboa_P2_com` — establishing that
     Gilboa (1987) exhibits the exact same `|C/~| = 3` phase transition as Sarin & Wakker (1992).

3. **Upgrade 3 — Consequence vs. Act Completeness, Consequence Connectedness, & CM11 (Solving Savage + P6!)**:
   - `Savage_P3_of_constComplete_no_trans`: Sharpening Hartmann (2020) to use ONLY `P1_ConstComplete`
     (ZERO Act Completeness — valid for Bewley-incomplete act preferences!).
   - `Savage_P3b_strict_of_preorder_connected`: Under Preorder + `ConstConnected` (e.g. any lattice/Pareto
     consequence preorder), `P2_Universal + Savage_P4 + Savage_P7` proves `P3a ∧ Savage_P3b_StrictForm`
     with ZERO Completeness!
   - `countermodel_Savage_with_P6_drop_Complete_breaks_P3b` (**Countermodel 11 / CM11**):
     Resolves the Savage + P6 open problem negatively! Constructive atomless model on `SW_Coin (Option QUnit)`
     with `U1(f) = E_{P1}[fNum] + 3 P2({f = γ})`, `U2(f) = E_{P1}[fNum] - P2({f = γ})`, satisfying
     `P1_Refl, P1_Trans, P2_Universal, Savage_P4, MS_P4star, P5_ThreeConseq, Savage_P6, Savage_P7, Savage_P7_Cond,
     P7_GSW, P3a_WeakMono`, while violating `P1_ConstComplete`, `Savage_P3b`, and `Savage_P3b_StrictForm`!
-/

namespace SWSpace

/-! ### Part VIII.1: Upgrade 1 — Sub-Threshold (`|C/~| = 2`) Characterization Core -/

/-- Exactly two indifference classes of consequences (`α ≻ β`, every `c ∈ C` indifferent to `α` or `β`). -/
def TwoConseqSpace (W : SWSpace) (R : W.Pref) (α β : W.C) : Prop :=
  W.cStrict R α β ∧
  ∀ c : W.C, W.indiff R (W.constAct c) (W.constAct α) ∨ W.indiff R (W.constAct c) (W.constAct β)

/-- A probability-calibrated set function `v : (S → Prop) → Q` on a Sarin–Wakker space:
    normalized (`v ∅ = 0, v S = 1`), bounded (`0 ≤ v ≤ 1` on `A`, NO monotonicity on `A \ A_ua`),
    finitely additive and Archimedean-fine on `A_ua`. -/
structure ProbCalibratedSetFn (W : SWSpace) where
  v : (W.S → Prop) → Q
  ext : ∀ A B, (∀ s, A s ↔ B s) → qEq (v A) (v B)
  empty_eq : qEq (v (fun _ => False)) qZero
  univ_eq : qEq (v (fun _ => True)) qOne
  bounds : ∀ A, W.isEvent A → qLe qZero (v A) ∧ qLe (v A) qOne
  disj_add_ua : ∀ A B, W.isUAEvent A → W.isUAEvent B → (∀ s, ¬ (A s ∧ B s)) →
    qEq (v (fun s => A s ∨ B s)) (qAdd (v A) (v B))
  fine_ua : ∀ ε : Q, qLt qZero ε →
    ∃ (m : Nat) (P : Fin m → W.S → Prop), W.IsUAPartition m P ∧ ∀ j, qLe (v (P j)) ε

/-- Helper: modularity `v(A ∪ B) + v(A ∩ B) = v(A) + v(B)` on `A_ua` from disjoint additivity. -/
theorem ProbCalibratedSetFn.modular_ua {W : SWSpace} (pc : W.ProbCalibratedSetFn)
    {A B : W.S → Prop} (hA : W.isUAEvent A) (hB : W.isUAEvent B) :
    qEq (qAdd (pc.v (fun s => A s ∨ B s)) (pc.v (fun s => A s ∧ B s)))
        (qAdd (pc.v A) (pc.v B)) := by
  have hBminA : W.isUAEvent (fun s => B s ∧ ¬ A s) := W.ua_inter B _ hB (W.ua_compl A hA)
  have hAB : W.isUAEvent (fun s => A s ∧ B s) := W.ua_inter A B hA hB
  have eU : qEq (pc.v (fun s => A s ∨ B s)) (qAdd (pc.v A) (pc.v (fun s => B s ∧ ¬ A s))) := by
    have h1 := pc.ext (fun s => A s ∨ B s) (fun s => A s ∨ (B s ∧ ¬ A s))
      (fun s => ⟨fun h => match h with
        | Or.inl ha => Or.inl ha
        | Or.inr hb => by by_cases ha : A s
                          · exact Or.inl ha
                          · exact Or.inr ⟨hb, ha⟩,
        fun h => match h with | Or.inl ha => Or.inl ha | Or.inr hb => Or.inr hb.1⟩)
    exact qEq_trans h1 (pc.disj_add_ua A (fun s => B s ∧ ¬ A s) hA hBminA (fun s h => h.2.2 h.1))
  have eB : qEq (pc.v B) (qAdd (pc.v (fun s => B s ∧ ¬ A s)) (pc.v (fun s => A s ∧ B s))) := by
    have h1 := pc.ext B (fun s => (B s ∧ ¬ A s) ∨ (A s ∧ B s))
      (fun s => ⟨fun hb => by by_cases ha : A s
                              · exact Or.inr ⟨ha, hb⟩
                              · exact Or.inl ⟨hb, ha⟩,
                 fun h => match h with | Or.inl h' => h'.1 | Or.inr h' => h'.2⟩)
    exact qEq_trans h1 (pc.disj_add_ua _ _ hBminA hAB (fun s h => h.1.2 h.2.1))
  -- `(v A + v(B \ A)) + v(A ∩ B) = v A + (v(B \ A) + v(A ∩ B)) = v A + v B`
  exact qEq_trans (qAdd_congr eU (qEq_refl _))
    (qEq_trans (qAdd_assoc _ _ _) (qAdd_congr (qEq_refl _) (qEq_symm eB)))

/-- Helper: monotonicity on `A_ua` from disjoint additivity + nonnegativity. -/
theorem ProbCalibratedSetFn.mono_ua {W : SWSpace} (pc : W.ProbCalibratedSetFn)
    {A B : W.S → Prop} (hA : W.isUAEvent A) (hB : W.isUAEvent B) (hsub : ∀ s, A s → B s) :
    qLe (pc.v A) (pc.v B) := by
  have hdiff : W.isUAEvent (fun s => B s ∧ ¬ A s) := W.ua_inter B _ hB (W.ua_compl A hA)
  have eB : qEq (pc.v B) (qAdd (pc.v A) (pc.v (fun s => B s ∧ ¬ A s))) := by
    have h1 := pc.ext B (fun s => A s ∨ (B s ∧ ¬ A s))
      (fun s => ⟨fun hb => by by_cases ha : A s
                              · exact Or.inl ha
                              · exact Or.inr ⟨hb, ha⟩,
                 fun h => match h with | Or.inl ha => hsub s ha | Or.inr h' => h'.1⟩)
    exact qEq_trans h1 (pc.disj_add_ua A _ hA hdiff (fun s h => h.2.2 h.1))
  have hnn := (pc.bounds _ (W.ua_sub _ hdiff)).1
  exact qLe_trans (qLe_of_qEq (qEq_symm (qAdd_zero_right (pc.v A))))
    (qLe_trans (qAdd_mono (qLe_refl _) hnn) (qLe_of_qEq (qEq_symm eB)))

/-- Helper: subadditivity `v(A ∪ B) ≤ v(A) + v(B)` on `A_ua`. -/
theorem ProbCalibratedSetFn.subadd_ua {W : SWSpace} (pc : W.ProbCalibratedSetFn)
    {A B : W.S → Prop} (hA : W.isUAEvent A) (hB : W.isUAEvent B) :
    qLe (pc.v (fun s => A s ∨ B s)) (qAdd (pc.v A) (pc.v B)) := by
  have hmod := pc.modular_ua hA hB
  have hnn := (pc.bounds _ (W.ua_sub _ (W.ua_inter A B hA hB))).1
  exact qLe_trans (qLe_of_qEq (qEq_symm (qAdd_zero_right _)))
    (qLe_trans (qAdd_mono (qLe_refl _) hnn) (qLe_of_qEq hmod))

/--
**Theorem 2 (Sufficiency Direction — Machine-Verified)**:
On ANY Sarin–Wakker space with two consequence classes (`top : C → Prop` with `top α` and `¬ top β`),
EVERY probability-calibrated set function `v : (S → Prop) → Q` (with ZERO monotonicity restriction on
`A \ A_ua`) induces a preference `f ≽ g ↔ v(f⁻¹(top)) ≥ v(g⁻¹(top))` satisfying all six postulates
`{P1, P2, P4, P5, P6, P7}`, `CumMeasurable`, and `TwoConseqSpace R α β`.
-/
theorem two_conseq_prob_calibrated_suff (W : SWSpace) (pc : W.ProbCalibratedSetFn)
    (top : W.C → Prop) (α β : W.C) (hα : top α) (hβ : ¬ top β)
    (hmeas_top : (∀ f, W.isAct f → W.isEvent (fun s => top (f s))) ∧
                 (∀ f, W.isUAAct f → W.isUAEvent (fun s => top (f s)))) :
    let R : W.Pref := fun f g => qLe (pc.v (fun s => top (g s))) (pc.v (fun s => top (f s)))
    W.P1_WeakOrder R ∧ W.CumMeasurable R ∧ W.P2_UnambigSTP R ∧ W.P4_CumDom R ∧
    W.P5_Nontriv R ∧ W.P6_Fineness R ∧ W.P7_GSW R ∧ W.TwoConseqSpace R α β := by
  intro R
  have hval_top : ∀ c, top c → qEq (pc.v (fun s => top (W.constAct c s))) qOne := fun c hc =>
    qEq_trans (pc.ext _ (fun _ => True) (fun _ => ⟨fun _ => trivial, fun _ => hc⟩)) pc.univ_eq
  have hval_bot : ∀ c, ¬ top c → qEq (pc.v (fun s => top (W.constAct c s))) qZero := fun c hc =>
    qEq_trans (pc.ext _ (fun _ => False) (fun _ => ⟨hc, False.elim⟩)) pc.empty_eq
  have hαβ : W.cStrict R α β := by
    constructor
    · change qLe (pc.v (fun s => top (W.constAct β s))) (pc.v (fun s => top (W.constAct α s)))
      rw [qLe_congr (hval_bot β hβ) (hval_top α hα)]; decide
    · intro hrev
      change qLe (pc.v (fun s => top (W.constAct α s))) (pc.v (fun s => top (W.constAct β s))) at hrev
      rw [qLe_congr (hval_top α hα) (hval_bot β hβ)] at hrev; exact absurd hrev (by decide)
  have h1 : W.P1_WeakOrder R :=
    ⟨fun f g _ _ => qLe_total _ _, fun _ _ _ _ _ _ h12 h23 => qLe_trans h23 h12⟩
  have h2c : W.TwoConseqSpace R α β := by
    refine ⟨hαβ, fun c => ?_⟩
    by_cases hc : top c
    · left; constructor
      · change qLe _ _; rw [qLe_congr (hval_top α hα) (hval_top c hc)]; exact qLe_refl qOne
      · change qLe _ _; rw [qLe_congr (hval_top c hc) (hval_top α hα)]; exact qLe_refl qOne
    · right; constructor
      · change qLe _ _; rw [qLe_congr (hval_bot β hβ) (hval_bot c hc)]; exact qLe_refl qZero
      · change qLe _ _; rw [qLe_congr (hval_bot c hc) (hval_bot β hβ)]; exact qLe_refl qZero
  have hmeas : W.CumMeasurable R := by
    have hE_cases : ∀ E, W.IsCumSet R E →
        (∀ c, E c) ∨ (∀ c, ¬ E c) ∨ (∀ c, E c ↔ top c) := by
      intro E hE
      by_cases ha : E α
      · by_cases hb : E β
        · left; intro c; cases h2c.2 c with
          | inl hca => exact hE α c ha hca.1
          | inr hcb => exact hE β c hb hcb.1
        · right; right; intro c; constructor
          · intro hc; apply Classical.byContradiction; intro hnt
            cases h2c.2 c with
            | inl hca =>
              have h0 := hca.2; change qLe _ _ at h0
              rw [qLe_congr (hval_bot c hnt) (hval_top α hα)] at h0
              have h1' := hca.1; change qLe _ _ at h1'
              rw [qLe_congr (hval_top α hα) (hval_bot c hnt)] at h1'
              exact absurd h1' (by decide)
            | inr hcb => exact hb (hE c β hc hcb.2)
          · intro ht
            have hca : W.cPref R c α := by
              change qLe _ _; rw [qLe_congr (hval_top α hα) (hval_top c ht)]; exact qLe_refl qOne
            exact hE α c ha hca
      · right; left; intro c hc
        have hαc : W.cPref R α c := by
          by_cases ht : top c
          · change qLe _ _; rw [qLe_congr (hval_top c ht) (hval_top α hα)]; exact qLe_refl qOne
          · change qLe _ _; rw [qLe_congr (hval_bot c ht) (hval_top α hα)]; decide
        exact ha (hE c α hc hαc)
    constructor
    · intro f E hf hE
      rcases hE_cases E hE with hall | hnone | htop
      · have : (fun s => E (f s)) = (fun _ => True) := funext (fun s => propext ⟨fun _ => trivial, fun _ => hall _⟩)
        rw [this]; exact W.ev_univ
      · have : (fun s => E (f s)) = (fun _ => False) := funext (fun s => propext ⟨fun h => hnone _ h, False.elim⟩)
        rw [this]; exact W.ev_empty
      · have : (fun s => E (f s)) = (fun s => top (f s)) := funext (fun s => propext (htop (f s)))
        rw [this]; exact hmeas_top.1 f hf
    · intro f E hf hE
      rcases hE_cases E hE with hall | hnone | htop
      · have : (fun s => E (f s)) = (fun _ => True) := funext (fun s => propext ⟨fun _ => trivial, fun _ => hall _⟩)
        rw [this]; exact W.ua_univ
      · have : (fun s => E (f s)) = (fun _ => False) := funext (fun s => propext ⟨fun h => hnone _ h, False.elim⟩)
        rw [this]; exact W.ua_empty
      · have : (fun s => E (f s)) = (fun s => top (f s)) := funext (fun s => propext (htop (f s)))
        rw [this]; exact hmeas_top.2 f hf
  -- P2 (even when `A ∉ A_ua`!): exact set identities `E1 ∪ E4 = E2 ∪ E3` and `E1 ∩ E4 = E2 ∩ E3` + modularity!
  have h2 : W.P2_UnambigSTP R := by
    intro A f g h h' h1u h2u h3u h4u
    let E1 := fun s => top (W.splice f A h s)
    let E2 := fun s => top (W.splice g A h s)
    let E3 := fun s => top (W.splice f A h' s)
    let E4 := fun s => top (W.splice g A h' s)
    have hE1 : W.isUAEvent E1 := hmeas_top.2 _ h1u
    have hE2 : W.isUAEvent E2 := hmeas_top.2 _ h2u
    have hE3 : W.isUAEvent E3 := hmeas_top.2 _ h3u
    have hE4 : W.isUAEvent E4 := hmeas_top.2 _ h4u
    have hU : ∀ s, (E1 s ∨ E4 s) ↔ (E2 s ∨ E3 s) := by
      intro s; dsimp only [E1, E2, E3, E4]
      by_cases ha : A s
      · rw [W.splice_pos _ _ _ ha, W.splice_pos _ _ _ ha, W.splice_pos _ _ _ ha, W.splice_pos _ _ _ ha]
        exact Or.comm
      · rw [W.splice_neg _ _ _ ha, W.splice_neg _ _ _ ha, W.splice_neg _ _ _ ha, W.splice_neg _ _ _ ha]
    have hI : ∀ s, (E1 s ∧ E4 s) ↔ (E2 s ∧ E3 s) := by
      intro s; dsimp only [E1, E2, E3, E4]
      by_cases ha : A s
      · rw [W.splice_pos _ _ _ ha, W.splice_pos _ _ _ ha, W.splice_pos _ _ _ ha, W.splice_pos _ _ _ ha]
        exact And.comm
      · rw [W.splice_neg _ _ _ ha, W.splice_neg _ _ _ ha, W.splice_neg _ _ _ ha, W.splice_neg _ _ _ ha]
    have hsum : qEq (qAdd (pc.v E1) (pc.v E4)) (qAdd (pc.v E2) (pc.v E3)) :=
      qEq_trans (qEq_symm (pc.modular_ua hE1 hE4))
        (qEq_trans (qAdd_congr (pc.ext _ _ hU) (pc.ext _ _ hI)) (pc.modular_ua hE2 hE3))
    change qLe (pc.v E2) (pc.v E1) ↔ qLe (pc.v E4) (pc.v E3)
    constructor
    · intro hle
      have s1 := qAdd_mono hle (qLe_refl (pc.v E3))
      have s2 := qLe_trans (qLe_of_qEq hsum) s1
      have s3 := qLe_trans (qLe_of_qEq (qAdd_comm _ _)) (qLe_trans s2 (qLe_of_qEq (qAdd_comm _ _)))
      exact qAdd_cancel_right.1 s3
    · intro hle
      have s1 := qAdd_mono (qLe_refl (pc.v E1)) hle
      have s2 := qLe_trans (qLe_of_qEq (qEq_symm hsum)) s1
      exact qAdd_cancel_right.1 s2
  -- P4: `top` is a cumulative set; any strict pair `a ≻ b` has `top a ∧ ¬ top b`, so `a E_f b` has top-set `E_f`!
  have h4 : W.P4_CumDom R := by
    intro f g _ _ hcum
    have htop_cum : W.IsCumSet R top := by
      intro a b ha hba; apply Classical.byContradiction; intro hnb
      change qLe _ _ at hba; rw [qLe_congr (hval_top a ha) (hval_bot b hnb)] at hba
      exact absurd hba (by decide)
    let ⟨a, b, hab, hbet⟩ := hcum top htop_cum
    have ha : top a := by
      apply Classical.byContradiction; intro hna
      by_cases hb : top b
      · have h1' := hab.1; change qLe _ _ at h1'
        rw [qLe_congr (hval_top b hb) (hval_bot a hna)] at h1'; exact absurd h1' (by decide)
      · exact hab.2 (by change qLe _ _; rw [qLe_congr (hval_bot a hna) (hval_bot b hb)]; exact qLe_refl qZero)
    have hb : ¬ top b := by
      intro hbt
      exact hab.2 (by change qLe _ _; rw [qLe_congr (hval_top a ha) (hval_top b hbt)]; exact qLe_refl qOne)
    have eF : ∀ s, top (W.splice (W.constAct a) (fun t => top (f t)) (W.constAct b) s) ↔ top (f s) := by
      intro s; by_cases hs : top (f s)
      · rw [W.splice_pos _ _ _ hs]; exact ⟨fun _ => hs, fun _ => ha⟩
      · rw [W.splice_neg _ _ _ hs]; exact ⟨fun h => False.elim (hb h), fun h => False.elim (hs h)⟩
    have eG : ∀ s, top (W.splice (W.constAct a) (fun t => top (g t)) (W.constAct b) s) ↔ top (g s) := by
      intro s; by_cases hs : top (g s)
      · rw [W.splice_pos _ _ _ hs]; exact ⟨fun _ => hs, fun _ => ha⟩
      · rw [W.splice_neg _ _ _ hs]; exact ⟨fun h => False.elim (hb h), fun h => False.elim (hs h)⟩
    change qLe (pc.v _) (pc.v _) at hbet ⊢
    exact (qLe_congr (pc.ext _ _ eG) (pc.ext _ _ eF)).1 hbet
  have h5 : W.P5_Nontriv R := ⟨α, β, hαβ⟩
  -- P6: choose `ε = (gap)/2 > 0`, get UA partition `P` with `v(P j) ≤ ε`, then `|v(E_{α P_j f}) - v(E_f)| ≤ ε < gap`!
  have h6 : W.P6_Fineness R := by
    have half_gap : ∀ x y : Q, qLt x y → ∃ ε : Q, qLt qZero ε ∧ qLt (qAdd x ε) y := by
      intro x y hxy
      let ε : Q := qDivPow2 (qSub y x) 1
      have hsub_add : qEq (qAdd x (qSub y x)) y := by
        unfold qEq qAdd qSub; simp only [Int.ofNat_mul, Int.add_mul, Int.sub_mul]
        have t1 : x.num * (↑y.den * ↑x.den) * ↑y.den = x.num * ↑y.den * (↑x.den * ↑y.den) := by
          rw [Int.mul_assoc x.num (↑y.den * ↑x.den), Int.mul_comm (↑y.den * ↑x.den) ↑y.den,
              ← Int.mul_assoc x.num ↑y.den, Int.mul_comm (↑y.den : Int) ↑x.den]
        have t2 : y.num * ↑x.den * ↑x.den * ↑y.den = y.num * (↑x.den * (↑y.den * ↑x.den)) := by
          rw [Int.mul_assoc (y.num * ↑x.den) ↑x.den ↑y.den, Int.mul_comm (↑x.den : Int) ↑y.den,
              Int.mul_assoc y.num ↑x.den (↑y.den * ↑x.den)]
        have t3 : x.num * ↑y.den * ↑x.den * ↑y.den = x.num * ↑y.den * (↑x.den * ↑y.den) := Int.mul_assoc _ _ _
        omega
      refine ⟨ε, ?_, ?_⟩
      · unfold qLt at hxy ⊢; dsimp only [ε, qDivPow2, qSub, qZero, qOfInt]
        simp only [Int.ofNat_one, Int.mul_one, Int.zero_mul] at hxy ⊢; omega
      · -- `2 * (x + ε) = (x + x) + (y - x) = x + y < y + y`!
        have h2ε : qEq (qAdd ε ε) (qSub y x) := by
          have h1 := qDivPow2_double (qSub y x) 0
          have h0 : qEq (qDivPow2 (qSub y x) 0) (qSub y x) := by
            unfold qEq qDivPow2
            change (qSub y x).num * ↑(qSub y x).den = (qSub y x).num * ↑((qSub y x).den * 1)
            simp only [Int.ofNat_mul, Int.ofNat_one, Int.mul_one]
          have hda : qEq (qAdd (qDivPow2 (qSub y x) 1) (qDivPow2 (qSub y x) 1)) (qDivPow2 (qAdd (qSub y x) (qSub y x)) 1) := by
            let a := qSub y x
            change qEq (qAdd (qDivPow2 a 1) (qDivPow2 a 1)) (qDivPow2 (qAdd a a) 1)
            unfold qEq qAdd qDivPow2
            change (a.num * ↑(a.den * 2) + a.num * ↑(a.den * 2)) * ↑(a.den * a.den * 2) =
                   (a.num * ↑a.den + a.num * ↑a.den) * ↑((a.den * 2) * (a.den * 2))
            have h2nat : (↑(2 : Nat) : Int) = 2 := rfl
            simp only [Int.ofNat_mul, Int.add_mul, h2nat]
            have e : a.num * (↑a.den * 2) * (↑a.den * ↑a.den * 2) = a.num * ↑a.den * (↑a.den * 2 * (↑a.den * 2)) := by
              have hinner : (2 : Int) * (↑a.den * ↑a.den * 2) = ↑a.den * 2 * (↑a.den * 2) := by
                rw [← Int.mul_assoc (2 : Int) (↑a.den * ↑a.den) 2, ← Int.mul_assoc (2 : Int) ↑a.den ↑a.den,
                    Int.mul_comm (2 : Int) ↑a.den, Int.mul_assoc (↑a.den * 2) ↑a.den 2]
              rw [← Int.mul_assoc a.num ↑a.den 2, Int.mul_assoc (a.num * ↑a.den) 2 (↑a.den * ↑a.den * 2), hinner]
            omega
          exact qEq_trans hda (qEq_trans h1 h0)
        have h2lhs : qEq (qAdd (qAdd x ε) (qAdd x ε)) (qAdd x y) := by
          have sw : qEq (qAdd (qAdd x ε) (qAdd x ε)) (qAdd (qAdd x x) (qAdd ε ε)) :=
            qEq_trans (qAdd_assoc x ε (qAdd x ε))
              (qEq_trans (qAdd_congr (qEq_refl x) (qEq_trans (qEq_symm (qAdd_assoc ε x ε))
                (qEq_trans (qAdd_congr (qAdd_comm ε x) (qEq_refl ε)) (qAdd_assoc x ε ε))))
                (qEq_symm (qAdd_assoc x x (qAdd ε ε))))
          exact qEq_trans sw (qEq_trans (qAdd_congr (qEq_refl _) h2ε)
            (qEq_trans (qAdd_assoc x x (qSub y x)) (qAdd_congr (qEq_refl x) hsub_add)))
        have hlt2 : qLt (qAdd (qAdd x ε) (qAdd x ε)) (qAdd y y) :=
          qLt_of_le_of_lt (qLe_of_qEq h2lhs) (qAdd_strict_left hxy (qLe_refl y))
        rw [qLt_iff_not_qLe]; intro hle
        exact (qLt_iff_not_qLe _ _).1 hlt2 (qAdd_mono hle hle)
    intro c f g hfu _
    let Ef := fun s => top (f s)
    let Eg := fun s => top (g s)
    have hEf : W.isUAEvent Ef := hmeas_top.2 f hfu
    have hstep : ∀ (Pj : W.S → Prop), W.isUAEvent Pj →
        qLe (pc.v Ef) (qAdd (pc.v (fun s => top (W.splice (W.constAct c) Pj f s))) (pc.v Pj)) ∧
        qLe (pc.v (fun s => top (W.splice (W.constAct c) Pj f s))) (qAdd (pc.v Ef) (pc.v Pj)) := by
      intro Pj hPj
      by_cases hc : top c
      · have eSp : ∀ s, top (W.splice (W.constAct c) Pj f s) ↔ (Ef s ∨ Pj s) := by
          intro s; by_cases hp : Pj s
          · rw [W.splice_pos _ _ _ hp]; exact ⟨fun _ => Or.inr hp, fun _ => hc⟩
          · rw [W.splice_neg _ _ _ hp]; exact ⟨fun h => Or.inl h, fun h => match h with | Or.inl h' => h' | Or.inr h' => False.elim (hp h')⟩
        have eV := pc.ext _ _ eSp
        have hlo : qLe (pc.v Ef) (pc.v (fun s => Ef s ∨ Pj s)) := pc.mono_ua hEf (W.ua_union Ef Pj hEf hPj) (fun _ h => Or.inl h)
        have hnn := (pc.bounds Pj (W.ua_sub Pj hPj)).1
        exact ⟨qLe_trans hlo (qLe_trans (qLe_of_qEq (qEq_symm (qAdd_zero_right _)))
                (qAdd_mono (qLe_of_qEq (qEq_symm eV)) hnn)),
               qLe_trans (qLe_of_qEq eV) (pc.subadd_ua hEf hPj)⟩
      · have eSp : ∀ s, top (W.splice (W.constAct c) Pj f s) ↔ (Ef s ∧ ¬ Pj s) := by
          intro s; by_cases hp : Pj s
          · rw [W.splice_pos _ _ _ hp]; exact ⟨fun h => False.elim (hc h), fun h => False.elim (h.2 hp)⟩
          · rw [W.splice_neg _ _ _ hp]; exact ⟨fun h => ⟨h, hp⟩, fun h => h.1⟩
        have eV := pc.ext _ _ eSp
        have hDiff : W.isUAEvent (fun s => Ef s ∧ ¬ Pj s) := W.ua_inter Ef _ hEf (W.ua_compl Pj hPj)
        have hhi : qLe (pc.v (fun s => Ef s ∧ ¬ Pj s)) (pc.v Ef) := pc.mono_ua hDiff hEf (fun _ h => h.1)
        have hcov : qLe (pc.v Ef) (pc.v (fun s => (Ef s ∧ ¬ Pj s) ∨ Pj s)) :=
          pc.mono_ua hEf (W.ua_union _ Pj hDiff hPj) (fun s hs => by by_cases hp : Pj s; exact Or.inr hp; exact Or.inl ⟨hs, hp⟩)
        have hnn := (pc.bounds Pj (W.ua_sub Pj hPj)).1
        exact ⟨qLe_trans hcov (qLe_trans (pc.subadd_ua hDiff hPj) (qAdd_mono (qLe_of_qEq (qEq_symm eV)) (qLe_refl _))),
               qLe_trans (qLe_of_qEq eV) (qLe_trans hhi (qLe_trans (qLe_of_qEq (qEq_symm (qAdd_zero_right _)))
                (qAdd_mono (qLe_refl _) hnn)))⟩
    constructor
    · intro hfg
      have hlt : qLt (pc.v Eg) (pc.v Ef) := (qLt_iff_not_qLe _ _).2 hfg.2
      let ⟨ε, hε0, hεgap⟩ := half_gap (pc.v Eg) (pc.v Ef) hlt
      let ⟨m, P, hpart, hfine⟩ := pc.fine_ua ε hε0
      refine ⟨m, P, hpart, fun j => ?_⟩
      have hs := (hstep (P j) (hpart.1 j)).1
      have hgt : qLt (pc.v Eg) (pc.v (fun s => top (W.splice (W.constAct c) (P j) f s))) := by
        rw [qLt_iff_not_qLe]; intro hle
        have h1' := qLe_trans hs (qAdd_mono hle (hfine j))
        exact (qLt_iff_not_qLe _ _).1 hεgap h1'
      exact ⟨qLe_of_qLt hgt, (qLt_iff_not_qLe _ _).1 hgt⟩
    · intro hgf
      have hlt : qLt (pc.v Ef) (pc.v Eg) := (qLt_iff_not_qLe _ _).2 hgf.2
      let ⟨ε, hε0, hεgap⟩ := half_gap (pc.v Ef) (pc.v Eg) hlt
      let ⟨m, P, hpart, hfine⟩ := pc.fine_ua ε hε0
      refine ⟨m, P, hpart, fun j => ?_⟩
      have hs := (hstep (P j) (hpart.1 j)).2
      have hgt : qLt (pc.v (fun s => top (W.splice (W.constAct c) (P j) f s))) (pc.v Eg) :=
        qLt_of_le_of_lt (qLe_trans hs (qAdd_mono (qLe_refl _) (hfine j))) hεgap
      exact ⟨qLe_of_qLt hgt, (qLt_iff_not_qLe _ _).1 hgt⟩
  -- P7: `f`-convexity rigidity on two consequence classes forces `top ∘ f` constant on `A`, or `A = S`!
  have h7 : W.P7_GSW R := by
    intro f g A hf _ _ ⟨s1, hs1⟩ hconv
    by_cases hconst : ∀ s, A s → (top (f s) ↔ top (f s1))
    · have eSp : ∀ s, top (W.splice (W.constAct (f s1)) A f s) ↔ top (f s) := by
        intro s; by_cases ha : A s
        · rw [W.splice_pos _ _ _ ha]; exact (hconst s ha).symm
        · rw [W.splice_neg _ _ _ ha]
      have eV := pc.ext _ _ eSp
      exact ⟨fun hall => (qLe_congr (qEq_refl _) eV).1 (hall s1 hs1),
             fun hall => (qLe_congr eV (qEq_refl _)).1 (hall s1 hs1)⟩
    · have hboth : (∃ sT, A sT ∧ top (f sT)) ∧ (∃ sF, A sF ∧ ¬ top (f sF)) := by
        have hne : ∃ s2, A s2 ∧ ¬ (top (f s2) ↔ top (f s1)) := by
          apply Classical.byContradiction; intro hnot
          exact hconst (fun s hs => Classical.byContradiction (fun h => hnot ⟨s, hs, h⟩))
        let ⟨s2, hs2, hne2⟩ := hne
        by_cases h1t : top (f s1) <;> by_cases h2t : top (f s2)
        · exact False.elim (hne2 ⟨fun _ => h1t, fun _ => h2t⟩)
        · exact ⟨⟨s1, hs1, h1t⟩, ⟨s2, hs2, h2t⟩⟩
        · exact ⟨⟨s2, hs2, h2t⟩, ⟨s1, hs1, h1t⟩⟩
        · exact False.elim (hne2 ⟨fun h => False.elim (h2t h), fun h => False.elim (h1t h)⟩)
      let ⟨⟨sT, hsT, hfT⟩, ⟨sF, hsF, hfF⟩⟩ := hboth
      have hA_all : ∀ s, A s := by
        intro s; apply hconv sT s sF hsT hsF
        · change qLe _ _; by_cases ht : top (f s)
          · rw [qLe_congr (hval_top _ ht) (hval_top _ hfT)]; exact qLe_refl qOne
          · rw [qLe_congr (hval_bot _ ht) (hval_top _ hfT)]; decide
        · change qLe _ _; by_cases ht : top (f s)
          · rw [qLe_congr (hval_bot _ hfF) (hval_top _ ht)]; decide
          · rw [qLe_congr (hval_bot _ hfF) (hval_bot _ ht)]; exact qLe_refl qZero
      have hA_eq : A = (fun _ => True) := funext (fun s => propext ⟨fun _ => trivial, fun _ => hA_all s⟩)
      have hbf := pc.bounds (fun s => top (f s)) (hmeas_top.1 f hf)
      constructor
      · intro hall
        have hF := hall sF hsF
        rw [hA_eq, W.splice_eq_left] at hF
        change qLe (pc.v _) (pc.v _) at hF ⊢
        exact qLe_trans hF (qLe_trans (qLe_of_qEq (hval_bot (f sF) hfF)) hbf.1)
      · intro hall
        have hT := hall sT hsT
        rw [hA_eq, W.splice_eq_left] at hT
        change qLe (pc.v _) (pc.v _) at hT ⊢
        exact qLe_trans hbf.2 (qLe_trans (qLe_of_qEq (qEq_symm (hval_top (f sT) hfT))) hT)
  exact ⟨h1, hmeas, h2, h4, h5, h6, h7, h2c⟩

/--
**Theorem 2 (Necessity Algebraic Core — Machine-Verified)**:
Under `TwoConseqSpace R α β` (`|C/~| = 2`) and `{P1, P2, P4, P6, P7}`:
(1) `P3a_UAMono R` holds on `F_ua`;
(2) Global bounds `S ≽_ℓ A ≽_ℓ ∅` hold for ALL events `A ∈ A`;
(3) Nontriviality `S ≻_ℓ ∅` holds;
(4) Disjoint-union additivity holds on `A_ua`: `B ≽_ℓ D ↔ (B ∪ C) ≽_ℓ (D ∪ C)`;
(5) Qualitative fineness holds on `A_ua`: `B ≻_ℓ ∅ → ∃ UA partition {P_j}, ∀ j, B ≻_ℓ P_j`;
(6) Act-to-event reduction holds for ALL `f ∈ F`: `f ~ α E_f β` where `E_f = {s | f(s) ~ α}`.
-/
theorem two_conseq_qual_prob_and_fine_on_UA (W : SWSpace) {R : W.Pref} {α β : W.C}
    (h2c : W.TwoConseqSpace R α β) (h1 : W.P1_WeakOrder R) (h2 : W.P2_UnambigSTP R)
    (h4 : W.P4_CumDom R) (h6 : W.P6_Fineness R) (h7 : W.P7_GSW R) :
    W.P3a_UAMono R ∧
    (∀ A, W.isEvent A → W.ePref R A (fun _ => False) ∧ W.ePref R (fun _ => True) A) ∧
    (W.ePref R (fun _ => True) (fun _ => False) ∧ ¬ W.ePref R (fun _ => False) (fun _ => True)) ∧
    (∀ B D C, W.isUAEvent B → W.isUAEvent D → W.isUAEvent C →
      (∀ s, ¬ (B s ∧ C s)) → (∀ s, ¬ (D s ∧ C s)) →
      (W.ePref R B D ↔ W.ePref R (fun s => B s ∨ C s) (fun s => D s ∨ C s))) ∧
    (∀ B, W.isUAEvent B → ¬ W.ePref R (fun _ => False) B →
      ∃ (m : Nat) (P : Fin m → W.S → Prop), W.IsUAPartition m P ∧ ∀ j, ¬ W.ePref R (P j) B) ∧
    (∀ f, W.isAct f → W.isEvent (fun s => W.indiff R (W.constAct (f s)) (W.constAct α)) →
      W.indiff R f (W.splice (W.constAct α) (fun s => W.indiff R (W.constAct (f s)) (W.constAct α)) (W.constAct β))) := by
  have hrefl := W.P1_refl_of_complete h1.1
  have h5 : W.P5_Nontriv R := ⟨α, β, h2c.1⟩
  have h7s3 : W.P7_Step3 R := W.P7_implies_P7_Step3 h7
  -- Helper: `ePref R A B ↔ R (α A β) (α B β)`
  have hePref_iff : ∀ A B, W.isEvent A → W.isEvent B →
      (W.ePref R A B ↔ R (W.splice (W.constAct α) A (W.constAct β))
                         (W.splice (W.constAct α) B (W.constAct β))) :=
    fun A B hA hB => ⟨fun h => W.ePref_to_bet hrefl h4 h5 hA hB h h2c.1, fun h => ⟨α, β, h2c.1, h⟩⟩
  -- (1) `P3a_UAMono` via P7 on `S` + P2 on `A_ua`:
  have h3a_ua : W.P3a_UAMono R := by
    intro A f a b hAua hfua hab
    let g := W.splice (W.constAct a) A (W.constAct b)
    have hgua : W.isUAAct g := W.isUAAct_splice (W.const_uaAct a) (W.const_uaAct b) hAua
    have hbet : R g (W.constAct b) :=
      (h7 g (W.constAct b) (fun _ => True) (W.uaAct_sub g hgua) (W.const_act b) W.ev_univ ⟨W.s0, trivial⟩
        (fun _ _ _ _ _ _ _ => trivial)).1 (fun s _ => by
          rw [W.splice_eq_left]; dsimp only [g]
          by_cases ha : A s
          · rw [W.splice_pos _ _ _ ha]; exact hab
          · rw [W.splice_neg _ _ _ ha]; exact hrefl _ (W.const_act b))
    have hbeq : W.constAct b = W.splice (W.constAct b) A (W.constAct b) := by
      funext s; by_cases ha : A s
      · rw [W.splice_pos _ _ _ ha]
      · rw [W.splice_neg _ _ _ ha]
    rw [hbeq] at hbet
    exact (h2 A (W.constAct a) (W.constAct b) (W.constAct b) f hgua
      (W.isUAAct_splice (W.const_uaAct b) (W.const_uaAct b) hAua)
      (W.isUAAct_splice (W.const_uaAct a) hfua hAua)
      (W.isUAAct_splice (W.const_uaAct b) hfua hAua)).1 hbet
  -- (2) Global bounds `S ≽_ℓ A ≽_ℓ ∅`
  have hbounds : ∀ A, W.isEvent A → W.ePref R A (fun _ => False) ∧ W.ePref R (fun _ => True) A :=
    fun A hA => ⟨W.ePref_ge_empty hrefl h5 h7s3 hA, W.ePref_le_univ hrefl h5 h7s3 hA⟩
  -- (3) Nontriviality `S ≻_ℓ ∅`
  have hnontriv : W.ePref R (fun _ => True) (fun _ => False) ∧ ¬ W.ePref R (fun _ => False) (fun _ => True) := by
    constructor
    · exact (hbounds (fun _ => True) W.ev_univ).1
    · intro h
      have hb := (hePref_iff _ _ W.ev_empty W.ev_univ).1 h
      rw [W.splice_eq_right, W.splice_eq_left] at hb
      exact h2c.1.2 hb
  -- (4) Disjoint-union additivity on `A_ua` via P2 on `Cᶜ`!
  have hadd_ua : ∀ B D C, W.isUAEvent B → W.isUAEvent D → W.isUAEvent C →
      (∀ s, ¬ (B s ∧ C s)) → (∀ s, ¬ (D s ∧ C s)) →
      (W.ePref R B D ↔ W.ePref R (fun s => B s ∨ C s) (fun s => D s ∨ C s)) := by
    intro B D C hB hD hC hBC hDC
    rw [hePref_iff B D (W.ua_sub B hB) (W.ua_sub D hD),
        hePref_iff _ _ (W.ua_sub _ (W.ua_union B C hB hC)) (W.ua_sub _ (W.ua_union D C hD hC))]
    let fB := W.splice (W.constAct α) B (W.constAct β)
    let fD := W.splice (W.constAct α) D (W.constAct β)
    have hfB : W.isUAAct fB := W.isUAAct_splice (W.const_uaAct α) (W.const_uaAct β) hB
    have hfD : W.isUAAct fD := W.isUAAct_splice (W.const_uaAct α) (W.const_uaAct β) hD
    have hCc : W.isUAEvent (fun s => ¬ C s) := W.ua_compl C hC
    have e1 : W.splice fB (fun s => ¬ C s) (W.constAct β) = fB := by
      funext s; by_cases hc : C s
      · rw [W.splice_neg _ _ _ (fun h => h hc)]; dsimp only [fB]
        rw [W.splice_neg _ _ _ (fun hb => hBC s ⟨hb, hc⟩)]
      · rw [W.splice_pos _ _ _ hc]
    have e2 : W.splice fD (fun s => ¬ C s) (W.constAct β) = fD := by
      funext s; by_cases hc : C s
      · rw [W.splice_neg _ _ _ (fun h => h hc)]; dsimp only [fD]
        rw [W.splice_neg _ _ _ (fun hd => hDC s ⟨hd, hc⟩)]
      · rw [W.splice_pos _ _ _ hc]
    have e3 : W.splice fB (fun s => ¬ C s) (W.constAct α) =
              W.splice (W.constAct α) (fun s => B s ∨ C s) (W.constAct β) := by
      funext s; by_cases hc : C s
      · rw [W.splice_neg _ _ _ (fun h => h hc), W.splice_pos _ _ _ (Or.inr hc)]
      · rw [W.splice_pos _ _ _ hc]; dsimp only [fB]
        by_cases hb : B s
        · rw [W.splice_pos _ _ _ hb, W.splice_pos _ _ _ (Or.inl hb)]
        · rw [W.splice_neg _ _ _ hb, W.splice_neg _ _ _ (fun h => match h with | Or.inl h' => hb h' | Or.inr h' => hc h')]
    have e4 : W.splice fD (fun s => ¬ C s) (W.constAct α) =
              W.splice (W.constAct α) (fun s => D s ∨ C s) (W.constAct β) := by
      funext s; by_cases hc : C s
      · rw [W.splice_neg _ _ _ (fun h => h hc), W.splice_pos _ _ _ (Or.inr hc)]
      · rw [W.splice_pos _ _ _ hc]; dsimp only [fD]
        by_cases hd : D s
        · rw [W.splice_pos _ _ _ hd, W.splice_pos _ _ _ (Or.inl hd)]
        · rw [W.splice_neg _ _ _ hd, W.splice_neg _ _ _ (fun h => match h with | Or.inl h' => hd h' | Or.inr h' => hc h')]
    have hst := h2 (fun s => ¬ C s) fB fD (W.constAct β) (W.constAct α)
      (W.isUAAct_splice hfB (W.const_uaAct β) hCc)
      (W.isUAAct_splice hfD (W.const_uaAct β) hCc)
      (W.isUAAct_splice hfB (W.const_uaAct α) hCc)
      (W.isUAAct_splice hfD (W.const_uaAct α) hCc)
    rw [e1, e2, e3, e4] at hst; exact hst
  -- (5) Qualitative fineness on `A_ua` via P6(ii) with `f = const β`, `g = α B β`!
  have hfine_ua : ∀ B, W.isUAEvent B → ¬ W.ePref R (fun _ => False) B →
      ∃ (m : Nat) (P : Fin m → W.S → Prop), W.IsUAPartition m P ∧ ∀ j, ¬ W.ePref R (P j) B := by
    intro B hB hBpos
    have hstrict : W.strict R (W.splice (W.constAct α) B (W.constAct β)) (W.constAct β) := by
      have hge := (hePref_iff B (fun _ => False) (W.ua_sub B hB) W.ev_empty).1 (hbounds B (W.ua_sub B hB)).1
      rw [W.splice_eq_right] at hge
      refine ⟨hge, fun hrev => hBpos ?_⟩
      apply (hePref_iff (fun _ => False) B W.ev_empty (W.ua_sub B hB)).2
      rw [W.splice_eq_right]; exact hrev
    let ⟨m, P, hpart, hlt⟩ := (h6 α (W.constAct β) (W.splice (W.constAct α) B (W.constAct β))
      (W.const_uaAct β) (W.uaAct_sub _ (W.isUAAct_splice (W.const_uaAct α) (W.const_uaAct β) hB))).2 hstrict
    refine ⟨m, P, hpart, fun j hPj => ?_⟩
    exact (hlt j).2 ((hePref_iff (P j) B (W.ua_sub _ (hpart.1 j)) (W.ua_sub B hB)).1 hPj)
  -- (6) Act-to-event reduction `f ~ α E_f β` via P4!
  have hred : ∀ f, W.isAct f → W.isEvent (fun s => W.indiff R (W.constAct (f s)) (W.constAct α)) →
      W.indiff R f (W.splice (W.constAct α) (fun s => W.indiff R (W.constAct (f s)) (W.constAct α)) (W.constAct β)) := by
    intro f hf hEf
    let g := W.splice (W.constAct α) (fun s => W.indiff R (W.constAct (f s)) (W.constAct α)) (W.constAct β)
    have hg : W.isAct g := W.isAct_splice (W.const_act α) (W.const_act β) hEf
    have heqE : ∀ E, W.IsCumSet R E → (fun s => E (f s)) = (fun s => E (g s)) := by
      intro E hE; funext s; apply propext
      dsimp only [g]
      by_cases hs : W.indiff R (W.constAct (f s)) (W.constAct α)
      · rw [W.splice_pos _ _ _ hs]
        exact ⟨fun h => hE (f s) α h hs.2, fun h => hE α (f s) h hs.1⟩
      · rw [W.splice_neg _ _ _ hs]
        have hsb : W.indiff R (W.constAct (f s)) (W.constAct β) := match h2c.2 (f s) with
          | Or.inl h => False.elim (hs h) | Or.inr h => h
        exact ⟨fun h => hE (f s) β h hsb.2, fun h => hE β (f s) h hsb.1⟩
    have hmeasE : ∀ E, W.IsCumSet R E → W.isEvent (fun s => E (g s)) := by
      intro E hE; by_cases ha : E α
      · by_cases hb : E β
        · have : (fun s => E (g s)) = (fun _ => True) := funext (fun s => propext ⟨fun _ => trivial, fun _ => by
            dsimp only [g]; by_cases hs : W.indiff R (W.constAct (f s)) (W.constAct α)
            · rw [W.splice_pos _ _ _ hs]; exact ha
            · rw [W.splice_neg _ _ _ hs]; exact hb⟩)
          rw [this]; exact W.ev_univ
        · have : (fun s => E (g s)) = (fun s => W.indiff R (W.constAct (f s)) (W.constAct α)) := by
            funext s; apply propext; dsimp only [g]
            by_cases hs : W.indiff R (W.constAct (f s)) (W.constAct α)
            · rw [W.splice_pos _ _ _ hs]; exact ⟨fun _ => hs, fun _ => ha⟩
            · rw [W.splice_neg _ _ _ hs]; exact ⟨fun h => False.elim (hb h), fun h => False.elim (hs h)⟩
          rw [this]; exact hEf
      · have hb : ¬ E β := fun h => ha (hE β α h h2c.1.1)
        have : (fun s => E (g s)) = (fun _ => False) := funext (fun s => propext ⟨fun h => by
          dsimp only [g] at h; by_cases hs : W.indiff R (W.constAct (f s)) (W.constAct α)
          · rw [W.splice_pos _ _ _ hs] at h; exact ha h
          · rw [W.splice_neg _ _ _ hs] at h; exact hb h, False.elim⟩)
        rw [this]; exact W.ev_empty
    exact ⟨h4 f g hf hg (fun E hE => by rw [heqE E hE]; exact W.ePref_refl hrefl h5 (hmeasE E hE)),
           h4 g f hg hf (fun E hE => by rw [heqE E hE]; exact W.ePref_refl hrefl h5 (hmeasE E hE))⟩
  exact ⟨h3a_ua, hbounds, hnontriv, hadd_ua, hfine_ua, hred⟩

/-! ### Part VIII.2: Upgrade 2 — Cross-Model Taxonomy (Machina–Schmeidler 1992 & Gilboa 1987) -/

/-- Consequence-level completeness (`α ≽ β ∨ β ≽ α` on constant acts ONLY — does NOT assume completeness on general acts!). -/
def P1_ConstComplete (W : SWSpace) (R : W.Pref) : Prop :=
  ∀ α β : W.C, W.cPref R α β ∨ W.cPref R β α

/-- Consequence-level indifference substitution (`α ~ β → α A f ≽ β A f`). -/
def IndiffSub (W : SWSpace) (R : W.Pref) : Prop :=
  ∀ A f α β, W.isEvent A → W.isAct f →
    W.indiff R (W.constAct α) (W.constAct β) →
    R (W.splice (W.constAct α) A f) (W.splice (W.constAct β) A f)

/-- Machina & Schmeidler's (1992, *Econometrica*, p. 754) Strong Comparative Probability (`P4*`):
    for disjoint events `A, B`, arbitrary backgrounds `g, h`, and strict pairs `α* ≻ α`, `β* ≻ β`. -/
def MS_P4star (W : SWSpace) (R : W.Pref) : Prop :=
  ∀ A B g h α_hi α_lo β_hi β_lo,
    W.isEvent A → W.isEvent B → (∀ s, ¬ (A s ∧ B s)) →
    W.isAct g → W.isAct h →
    W.cStrict R α_hi α_lo → W.cStrict R β_hi β_lo →
    R (W.splice (W.constAct α_hi) A (W.splice (W.constAct α_lo) B g))
      (W.splice (W.constAct α_lo) A (W.splice (W.constAct α_hi) B g)) →
    R (W.splice (W.constAct β_hi) A (W.splice (W.constAct β_lo) B h))
      (W.splice (W.constAct β_lo) A (W.splice (W.constAct β_hi) B h))

/-- Strict-premise weak eventwise monotonicity (`α ≻ β → α A f ≽ β A f`). -/
def P3a_StrictPremise (W : SWSpace) (R : W.Pref) : Prop :=
  ∀ A f α β, W.isEvent A → W.isAct f → W.cStrict R α β →
    R (W.splice (W.constAct α) A f) (W.splice (W.constAct β) A f)

/--
**Theorem 5A (Machina & Schmeidler 1992 — P3 Redundancy WITHOUT P2, WITHOUT Transitivity, WITHOUT `|C/~| ≥ 3`)**:
(a) `P1_Refl + MS_P4star + Savage_P7` unconditionally implies `P3a_StrictPremise` (ZERO P2, ZERO Completeness, ZERO Transitivity!).
(b) Adding `P1_ConstComplete + IndiffSub` (e.g., on quotient consequences `C/~`) implies FULL `P3a_WeakMono ∧ Savage_P3b`
    (still ZERO P2, ZERO Act Completeness, ZERO Transitivity, ZERO `|C/~| ≥ 3`, ZERO P5, ZERO P6!).
-/
theorem MS_P3_of_constComplete_indiffSub (W : SWSpace) {R : W.Pref}
    (hrefl : W.P1_Refl R) (h4s : W.MS_P4star R) (h7 : W.Savage_P7 R) :
    W.P3a_StrictPremise R ∧
    (W.P1_ConstComplete R → W.IndiffSub R → W.P3a_WeakMono R ∧ W.Savage_P3b R) := by
  have h3as : W.P3a_StrictPremise R := by
    intro A f α β hA hf hαβ
    let g := W.splice (W.constAct α) A (W.constAct β)
    have hg : W.isAct g := W.isAct_splice (W.const_act α) (W.const_act β) hA
    have hbet : R g (W.constAct β) :=
      (h7 g (W.constAct β) (fun _ => True) hg (W.const_act β) W.ev_univ ⟨W.s0, trivial⟩).1 (fun s _ => by
        rw [W.splice_eq_left]; dsimp only [g]
        by_cases ha : A s
        · rw [W.splice_pos _ _ _ ha]; exact hαβ.1
        · rw [W.splice_neg _ _ _ ha]; exact hrefl _ (W.const_act β))
    have h1' : W.splice (W.constAct α) A (W.splice (W.constAct β) (fun _ => False) (W.constAct β)) = g := by
      rw [W.splice_eq_right]
    have h2' : W.splice (W.constAct β) A (W.splice (W.constAct α) (fun _ => False) (W.constAct β)) = W.constAct β := by
      rw [W.splice_eq_right]; funext s; by_cases ha : A s
      · rw [W.splice_pos _ _ _ ha]
      · rw [W.splice_neg _ _ _ ha]
    have hres := h4s A (fun _ => False) (W.constAct β) f α β α β hA W.ev_empty (fun _ h => h.2)
      (W.const_act β) hf hαβ hαβ (by rw [h1', h2']; exact hbet)
    rw [W.splice_eq_right, W.splice_eq_right] at hres; exact hres
  refine ⟨h3as, fun hcc hisub => ?_⟩
  have h3a : W.P3a_WeakMono R := by
    intro A f α β hA hf hαβ
    by_cases hβα : W.cPref R β α
    · exact hisub A f α β hA hf ⟨hαβ, hβα⟩
    · exact h3as A f α β hA hf ⟨hαβ, hβα⟩
  have h3b : W.Savage_P3b R := by
    intro A f α β hA hnn hf hbet
    apply Classical.byContradiction; intro hnot
    have hβα : W.cStrict R β α :=
      ⟨match hcc α β with | Or.inl h => False.elim (hnot h) | Or.inr h => h, hnot⟩
    have hAne : ∃ s, A s := by
      apply Classical.byContradiction; intro hemp
      apply hnn; intro g1 g2 h _ hg2 hh
      have heq : W.splice g1 A h = W.splice g2 A h := funext (fun s => by
        rw [W.splice_neg _ _ _ (fun ha => hemp ⟨s, ha⟩), W.splice_neg _ _ _ (fun ha => hemp ⟨s, ha⟩)])
      rw [heq]; exact ⟨hrefl _ (W.isAct_splice hg2 hh hA), hrefl _ (W.isAct_splice hg2 hh hA)⟩
    have hall_const : ∀ (γ δ : W.C) (h : W.S → W.C), W.isAct h →
        R (W.splice (W.constAct δ) A h) (W.splice (W.constAct γ) A h) := by
      intro γ δ h hh
      by_cases hδγ : W.cPref R δ γ
      · exact h3a A h δ γ hA hh hδγ
      · have hγδ : W.cStrict R γ δ :=
          ⟨match hcc δ γ with | Or.inl h' => False.elim (hδγ h') | Or.inr h' => h', hδγ⟩
        have hres := h4s (fun _ => False) A f h β α γ δ W.ev_empty hA (fun _ h' => h'.1)
          hf hh hβα hγδ (by rw [W.splice_eq_right, W.splice_eq_right]; exact hbet)
        rw [W.splice_eq_right, W.splice_eq_right] at hres; exact hres
    have hdir : ∀ g1 g2 h, W.isAct g1 → W.isAct g2 → W.isAct h →
        R (W.splice g1 A h) (W.splice g2 A h) := by
      intro g1 g2 h hg1 hg2 hh
      have h1a := W.isAct_splice hg1 hh hA
      have h2a := W.isAct_splice hg2 hh hA
      apply (h7 (W.splice g1 A h) (W.splice g2 A h) A h1a h2a hA hAne).1
      intro s hs
      have hsp1 : W.splice (W.constAct (W.splice g1 A h s)) A (W.splice g1 A h) =
                  W.splice (W.constAct (g1 s)) A h := by
        funext t; by_cases ha : A t
        · rw [W.splice_pos _ _ _ ha, W.splice_pos _ _ _ ha, W.splice_pos _ _ _ hs]
        · rw [W.splice_neg _ _ _ ha, W.splice_neg _ _ _ ha, W.splice_neg _ _ _ ha]
      rw [hsp1]
      apply (h7 (W.splice g2 A h) (W.splice (W.constAct (g1 s)) A h) A h2a
        (W.isAct_splice (W.const_act (g1 s)) hh hA) hA hAne).2
      intro t ht
      have hsp2 : W.splice (W.constAct (W.splice g2 A h t)) A (W.splice g2 A h) =
                  W.splice (W.constAct (g2 t)) A h := by
        funext u; by_cases ha : A u
        · rw [W.splice_pos _ _ _ ha, W.splice_pos _ _ _ ha, W.splice_pos _ _ _ ht]
        · rw [W.splice_neg _ _ _ ha, W.splice_neg _ _ _ ha, W.splice_neg _ _ _ ha]
      rw [hsp2]; exact hall_const (g2 t) (g1 s) h hh
    exact hnn (fun g1 g2 h hg1 hg2 hh => ⟨hdir g1 g2 h hg1 hg2 hh, hdir g2 g1 h hg2 hg1 hh⟩)
  exact ⟨h3a, h3b⟩

/-- Two acts `f, g` are comonotonic iff there are no two states `s, t` with `f(s) ≻ f(t)` and `g(t) ≻ g(s)`. -/
def IsComonotonic (W : SWSpace) (R : W.Pref) (f g : W.S → W.C) : Prop :=
  ∀ s t : W.S, ¬ (W.cStrict R (f s) (f t) ∧ W.cStrict R (g t) (g s))

/-- Gilboa's (1987, *JME*) / Chew & Wakker's (1996) Mutually Comonotonic Sure-Thing Principle (`P2_com`):
    whenever all four spliced acts `{f A h, g A h, f A h', g A h'}` are pairwise comonotonic,
    `f A h ≽ g A h ↔ f A h' ≽ g A h'`. -/
def Gilboa_P2_com (W : SWSpace) (R : W.Pref) : Prop :=
  ∀ A f g h h', W.isEvent A → W.isAct f → W.isAct g → W.isAct h → W.isAct h' →
    W.IsComonotonic R (W.splice f A h) (W.splice g A h) →
    W.IsComonotonic R (W.splice f A h') (W.splice g A h') →
    W.IsComonotonic R (W.splice f A h) (W.splice f A h') →
    W.IsComonotonic R (W.splice g A h) (W.splice g A h') →
    W.IsComonotonic R (W.splice f A h) (W.splice g A h') →
    W.IsComonotonic R (W.splice g A h) (W.splice f A h') →
    (R (W.splice f A h) (W.splice g A h) ↔ R (W.splice f A h') (W.splice g A h'))

/--
**Theorem 5B (Gilboa 1987 — `P2_com` Is a Tautology on Two-Consequence Spaces!)**:
Whenever `W.C = Bool`, `W.P1_Refl R`, and `true ≻ false`, mutual comonotonicity of
`{f A h, g A h, f A h', g A h'}` forces either `f = g` on `A` OR `h = h'` on `Aᶜ`,
so `Gilboa_P2_com` holds automatically for ANY preference relation `R` (monotonic or non-monotonic!).
-/
theorem Gilboa_P2_com_tautology_on_bool (W : SWSpace) (hC : W.C = Bool) {R : W.Pref}
    (hrefl : W.P1_Refl R) (htf : W.cStrict R (hC ▸ true) (hC ▸ false)) :
    W.Gilboa_P2_com R := by
  cases W with
  | mk S' s0' C' isE isUA ua_sub ua_e ua_u ua_c ua_i ua_un ev_c ev_i ev_un isA isUAA uaa_sub const_ua sp_a sp_ua =>
    dsimp only at hC; subst hC
    intro A f g h h' hA _ hg hh hh' _ _ _ _ hdiag1 hdiag2
    have hdich : (∀ s, A s → f s = g s) ∨ (∀ t, ¬ A t → h t = h' t) := by
      by_cases hfg : ∀ s, A s → f s = g s
      · exact Or.inl hfg
      · right; intro t hnt
        have hex : ∃ s, A s ∧ f s ≠ g s := by
          apply Classical.byContradiction; intro hnot
          exact hfg (fun s hs => Classical.byContradiction (fun hne => hnot ⟨s, hs, hne⟩))
        let ⟨s, hs, hne⟩ := hex
        cases hfs : f s <;> cases hgs : g s
        · rw [hfs, hgs] at hne; exact False.elim (hne rfl)
        · cases hht : h t <;> cases hht' : h' t
          · rfl
          · exfalso; apply hdiag2 s t; constructor
            · rw [SWSpace.splice_pos _ _ _ _ hs, SWSpace.splice_neg _ _ _ _ hnt, hgs, hht]; exact htf
            · rw [SWSpace.splice_neg _ _ _ _ hnt, SWSpace.splice_pos _ _ _ _ hs, hht', hfs]; exact htf
          · exfalso; apply hdiag1 t s; constructor
            · rw [SWSpace.splice_neg _ _ _ _ hnt, SWSpace.splice_pos _ _ _ _ hs, hht, hfs]; exact htf
            · rw [SWSpace.splice_pos _ _ _ _ hs, SWSpace.splice_neg _ _ _ _ hnt, hgs, hht']; exact htf
          · rfl
        · cases hht : h t <;> cases hht' : h' t
          · rfl
          · exfalso; apply hdiag1 s t; constructor
            · rw [SWSpace.splice_pos _ _ _ _ hs, SWSpace.splice_neg _ _ _ _ hnt, hfs, hht]; exact htf
            · rw [SWSpace.splice_neg _ _ _ _ hnt, SWSpace.splice_pos _ _ _ _ hs, hht', hgs]; exact htf
          · exfalso; apply hdiag2 t s; constructor
            · rw [SWSpace.splice_neg _ _ _ _ hnt, SWSpace.splice_pos _ _ _ _ hs, hht, hgs]; exact htf
            · rw [SWSpace.splice_pos _ _ _ _ hs, SWSpace.splice_neg _ _ _ _ hnt, hfs, hht']; exact htf
          · rfl
        · rw [hfs, hgs] at hne; exact False.elim (hne rfl)
    cases hdich with
    | inl hfg =>
      have e1 : SWSpace.splice _ f A h = SWSpace.splice _ g A h := funext (fun s => by
        by_cases ha : A s
        · rw [SWSpace.splice_pos _ _ _ _ ha, SWSpace.splice_pos _ _ _ _ ha, hfg s ha]
        · rw [SWSpace.splice_neg _ _ _ _ ha, SWSpace.splice_neg _ _ _ _ ha])
      have e2 : SWSpace.splice _ f A h' = SWSpace.splice _ g A h' := funext (fun s => by
        by_cases ha : A s
        · rw [SWSpace.splice_pos _ _ _ _ ha, SWSpace.splice_pos _ _ _ _ ha, hfg s ha]
        · rw [SWSpace.splice_neg _ _ _ _ ha, SWSpace.splice_neg _ _ _ _ ha])
      rw [e1, e2]
      exact ⟨fun _ => hrefl _ (sp_a g h' A hg hh' hA), fun _ => hrefl _ (sp_a g h A hg hh hA)⟩
    | inr hhh =>
      have e1 : SWSpace.splice _ f A h = SWSpace.splice _ f A h' := funext (fun s => by
        by_cases ha : A s
        · rw [SWSpace.splice_pos _ _ _ _ ha, SWSpace.splice_pos _ _ _ _ ha]
        · rw [SWSpace.splice_neg _ _ _ _ ha, SWSpace.splice_neg _ _ _ _ ha, hhh s ha])
      have e2 : SWSpace.splice _ g A h = SWSpace.splice _ g A h' := funext (fun s => by
        by_cases ha : A s
        · rw [SWSpace.splice_pos _ _ _ _ ha, SWSpace.splice_pos _ _ _ _ ha]
        · rw [SWSpace.splice_neg _ _ _ _ ha, SWSpace.splice_neg _ _ _ _ ha, hhh s ha])
      rw [e1, e2]

/-! ### Part VIII.3: Upgrade 3 — Consequence Completeness, Consequence Connectedness, & CM11 -/

/--
**Theorem 4A' (Sharpened Hartmann, 2020 — Consequence Completeness Only, ZERO Act Completeness!)**:
In Savage's framework, `P1_Refl + P1_ConstComplete + P2_Universal + Savage_P4 + Savage_P7` implies
FULL Savage P3 (`P3a_WeakMono ∧ Savage_P3b`), with ZERO Transitivity AND ZERO Act Completeness!
(Hence Bewley-incomplete preferences over acts still satisfy Savage P3 whenever consequence preferences are complete.)
-/
theorem Savage_P3_of_constComplete_no_trans (W : SWSpace) {R : W.Pref}
    (hrefl : W.P1_Refl R) (hcc : W.P1_ConstComplete R) (h2 : W.P2_Universal R)
    (h4 : W.Savage_P4 R) (h7 : W.Savage_P7 R) :
    W.P3a_WeakMono R ∧ W.Savage_P3b R := by
  have h3a : W.P3a_WeakMono R := by
    intro A f α β hA hf hαβ
    let g := W.splice (W.constAct α) A (W.constAct β)
    have hg : W.isAct g := W.isAct_splice (W.const_act α) (W.const_act β) hA
    have hbet : R g (W.constAct β) :=
      (h7 g (W.constAct β) (fun _ => True) hg (W.const_act β) W.ev_univ ⟨W.s0, trivial⟩).1 (fun s _ => by
        rw [W.splice_eq_left]; dsimp only [g]
        by_cases ha : A s
        · rw [W.splice_pos _ _ _ ha]; exact hαβ
        · rw [W.splice_neg _ _ _ ha]; exact hrefl _ (W.const_act β))
    have hβeq : W.constAct β = W.splice (W.constAct β) A (W.constAct β) := by
      funext s; by_cases ha : A s
      · rw [W.splice_pos _ _ _ ha]
      · rw [W.splice_neg _ _ _ ha]
    rw [hβeq] at hbet
    exact (h2 A (W.constAct α) (W.constAct β) (W.constAct β) f hA
      (W.const_act α) (W.const_act β) (W.const_act β) hf).1 hbet
  have h3b : W.Savage_P3b R := by
    intro A f α β hA hnn hf hbet
    apply Classical.byContradiction; intro hnot
    have hβα : W.cStrict R β α :=
      ⟨match hcc α β with | Or.inl h => False.elim (hnot h) | Or.inr h => h, hnot⟩
    have hAne : ∃ s, A s := by
      apply Classical.byContradiction; intro hemp
      apply hnn; intro g1 g2 h _ hg2 hh
      have heq : W.splice g1 A h = W.splice g2 A h := funext (fun s => by
        rw [W.splice_neg _ _ _ (fun ha => hemp ⟨s, ha⟩), W.splice_neg _ _ _ (fun ha => hemp ⟨s, ha⟩)])
      rw [heq]; exact ⟨hrefl _ (W.isAct_splice hg2 hh hA), hrefl _ (W.isAct_splice hg2 hh hA)⟩
    have hαAα := (h2 A (W.constAct α) (W.constAct β) f (W.constAct α) hA
      (W.const_act α) (W.const_act β) hf (W.const_act α)).1 hbet
    have eL : W.splice (W.constAct α) A (W.constAct α) =
              W.splice (W.constAct β) (fun _ => False) (W.constAct α) := by
      funext s; rw [W.splice_neg (W.constAct β) (W.constAct α) (fun _ => False) (fun h => h)]
      by_cases ha : A s
      · rw [W.splice_pos _ _ _ ha]
      · rw [W.splice_neg _ _ _ ha]
    rw [eL] at hαAα
    have hall_const : ∀ (γ δ : W.C) (h : W.S → W.C), W.isAct h →
        R (W.splice (W.constAct δ) A h) (W.splice (W.constAct γ) A h) := by
      intro γ δ h hh
      by_cases hδγ : W.cPref R δ γ
      · exact h3a A h δ γ hA hh hδγ
      · have hγδ : W.cStrict R γ δ :=
          ⟨match hcc δ γ with | Or.inl h' => False.elim (hδγ h') | Or.inr h' => h', hδγ⟩
        have htr := h4 (fun _ => False) A β α γ δ W.ev_empty hA hβα hγδ hαAα
        have e1 : W.splice (W.constAct γ) (fun _ => False) (W.constAct δ) =
                  W.splice (W.constAct δ) A (W.constAct δ) := by
          funext s; rw [W.splice_neg (W.constAct γ) (W.constAct δ) (fun _ => False) (fun h => h)]
          by_cases ha : A s
          · rw [W.splice_pos _ _ _ ha]
          · rw [W.splice_neg _ _ _ ha]
        rw [e1] at htr
        exact (h2 A (W.constAct δ) (W.constAct γ) (W.constAct δ) h hA
          (W.const_act δ) (W.const_act γ) (W.const_act δ) hh).1 htr
    have hdir : ∀ g1 g2 h, W.isAct g1 → W.isAct g2 → W.isAct h →
        R (W.splice g1 A h) (W.splice g2 A h) := by
      intro g1 g2 h hg1 hg2 hh
      have h1a := W.isAct_splice hg1 hh hA
      have h2a := W.isAct_splice hg2 hh hA
      apply (h7 (W.splice g1 A h) (W.splice g2 A h) A h1a h2a hA hAne).1
      intro s hs
      have hsp1 : W.splice (W.constAct (W.splice g1 A h s)) A (W.splice g1 A h) =
                  W.splice (W.constAct (g1 s)) A h := by
        funext t; by_cases ha : A t
        · rw [W.splice_pos _ _ _ ha, W.splice_pos _ _ _ ha, W.splice_pos _ _ _ hs]
        · rw [W.splice_neg _ _ _ ha, W.splice_neg _ _ _ ha, W.splice_neg _ _ _ ha]
      rw [hsp1]
      apply (h7 (W.splice g2 A h) (W.splice (W.constAct (g1 s)) A h) A h2a
        (W.isAct_splice (W.const_act (g1 s)) hh hA) hA hAne).2
      intro t ht
      have hsp2 : W.splice (W.constAct (W.splice g2 A h t)) A (W.splice g2 A h) =
                  W.splice (W.constAct (g2 t)) A h := by
        funext u; by_cases ha : A u
        · rw [W.splice_pos _ _ _ ha, W.splice_pos _ _ _ ha, W.splice_pos _ _ _ ht]
        · rw [W.splice_neg _ _ _ ha, W.splice_neg _ _ _ ha, W.splice_neg _ _ _ ha]
      rw [hsp2]; exact hall_const (g2 t) (g1 s) h hh
    exact hnn (fun g1 g2 h hg1 hg2 hh => ⟨hdir g1 g2 h hg1 hg2 hh, hdir g2 g1 h hg2 hg1 hh⟩)
  exact ⟨h3a, h3b⟩

/-- Comparability-connectedness of consequences: reflexive-symmetric-transitive closure of `cPref R`.
    Holds for EVERY lattice / directed / multi-attribute Pareto preorder on `ℝⁿ`, even when wildly incomplete! -/
inductive ConstPath (W : SWSpace) (R : W.Pref) : W.C → W.C → Prop
  | refl (c : W.C) : ConstPath W R c c
  | step_fwd {a b c : W.C} : W.cPref R a b → ConstPath W R b c → ConstPath W R a c
  | step_bwd {a b c : W.C} : W.cPref R b a → ConstPath W R b c → ConstPath W R a c

def ConstConnected (W : SWSpace) (R : W.Pref) : Prop :=
  ∀ γ δ : W.C, W.ConstPath R γ δ

/--
**Theorem 4B (Consequence Connectedness Eliminates ALL Completeness in Savage!)**:
Under `P1_Refl + P1_Trans + ConstConnected + P2_Universal + Savage_P4 + Savage_P7` (ZERO Completeness!),
BOTH `P3a_WeakMono` AND strict-form `Savage_P3b_StrictForm` hold!
-/
theorem Savage_P3b_strict_of_preorder_connected (W : SWSpace) {R : W.Pref}
    (hrefl : W.P1_Refl R) (htr : W.P1_Trans R) (hconn : W.ConstConnected R)
    (h2 : W.P2_Universal R) (h4 : W.Savage_P4 R) (h7 : W.Savage_P7 R) :
    W.P3a_WeakMono R ∧ W.Savage_P3b_StrictForm R := by
  have h3a : W.P3a_WeakMono R := by
    intro A f α β hA hf hαβ
    let g := W.splice (W.constAct α) A (W.constAct β)
    have hg : W.isAct g := W.isAct_splice (W.const_act α) (W.const_act β) hA
    have hbet : R g (W.constAct β) :=
      (h7 g (W.constAct β) (fun _ => True) hg (W.const_act β) W.ev_univ ⟨W.s0, trivial⟩).1 (fun s _ => by
        rw [W.splice_eq_left]; dsimp only [g]
        by_cases ha : A s
        · rw [W.splice_pos _ _ _ ha]; exact hαβ
        · rw [W.splice_neg _ _ _ ha]; exact hrefl _ (W.const_act β))
    have hβeq : W.constAct β = W.splice (W.constAct β) A (W.constAct β) := by
      funext s; by_cases ha : A s
      · rw [W.splice_pos _ _ _ ha]
      · rw [W.splice_neg _ _ _ ha]
    rw [hβeq] at hbet
    exact (h2 A (W.constAct α) (W.constAct β) (W.constAct β) f hA
      (W.const_act α) (W.const_act β) (W.const_act β) hf).1 hbet
  have h3bs : W.Savage_P3b_StrictForm R := by
    intro A f α β hA hnn hf hαβ
    refine ⟨h3a A f α β hA hf hαβ.1, fun hrev => ?_⟩
    have hAne : ∃ s, A s := by
      apply Classical.byContradiction; intro hemp
      apply hnn; intro g1 g2 h _ hg2 hh
      have heq : W.splice g1 A h = W.splice g2 A h := funext (fun s => by
        rw [W.splice_neg _ _ _ (fun ha => hemp ⟨s, ha⟩), W.splice_neg _ _ _ (fun ha => hemp ⟨s, ha⟩)])
      rw [heq]; exact ⟨hrefl _ (W.isAct_splice hg2 hh hA), hrefl _ (W.isAct_splice hg2 hh hA)⟩
    have hβAβ := (h2 A (W.constAct β) (W.constAct α) f (W.constAct β) hA
      (W.const_act β) (W.const_act α) hf (W.const_act β)).1 hrev
    have eL : W.splice (W.constAct β) A (W.constAct β) =
              W.splice (W.constAct α) (fun _ => False) (W.constAct β) := by
      funext s; rw [W.splice_neg (W.constAct α) (W.constAct β) (fun _ => False) (fun h => h)]
      by_cases ha : A s
      · rw [W.splice_pos _ _ _ ha]
      · rw [W.splice_neg _ _ _ ha]
    rw [eL] at hβAβ
    have hcomp_indiff : ∀ (x y : W.C) (h : W.S → W.C), W.isAct h → W.cPref R x y →
        W.indiff R (W.splice (W.constAct x) A h) (W.splice (W.constAct y) A h) := by
      intro x y h hh hxy
      refine ⟨h3a A h x y hA hh hxy, ?_⟩
      by_cases hyx : W.cPref R y x
      · exact h3a A h y x hA hh hyx
      · have htr' := h4 (fun _ => False) A α β x y W.ev_empty hA hαβ ⟨hxy, hyx⟩ hβAβ
        have e1 : W.splice (W.constAct x) (fun _ => False) (W.constAct y) =
                  W.splice (W.constAct y) A (W.constAct y) := by
          funext s; rw [W.splice_neg (W.constAct x) (W.constAct y) (fun _ => False) (fun h => h)]
          by_cases ha : A s
          · rw [W.splice_pos _ _ _ ha]
          · rw [W.splice_neg _ _ _ ha]
        rw [e1] at htr'
        exact (h2 A (W.constAct y) (W.constAct x) (W.constAct y) h hA
          (W.const_act y) (W.const_act x) (W.const_act y) hh).1 htr'
    have hall_const : ∀ (γ δ : W.C) (h : W.S → W.C), W.isAct h →
        R (W.splice (W.constAct γ) A h) (W.splice (W.constAct δ) A h) := by
      intro γ δ h hh
      have hpath := hconn γ δ
      induction hpath with
      | refl c => exact hrefl _ (W.isAct_splice (W.const_act c) hh hA)
      | @step_fwd a b c hab _ ih =>
        exact htr _ _ _ (W.isAct_splice (W.const_act a) hh hA)
          (W.isAct_splice (W.const_act b) hh hA) (W.isAct_splice (W.const_act c) hh hA)
          (hcomp_indiff a b h hh hab).1 ih
      | @step_bwd a b c hba _ ih =>
        exact htr _ _ _ (W.isAct_splice (W.const_act a) hh hA)
          (W.isAct_splice (W.const_act b) hh hA) (W.isAct_splice (W.const_act c) hh hA)
          (hcomp_indiff b a h hh hba).2 ih
    have hdir : ∀ g1 g2 h, W.isAct g1 → W.isAct g2 → W.isAct h →
        R (W.splice g1 A h) (W.splice g2 A h) := by
      intro g1 g2 h hg1 hg2 hh
      have h1a := W.isAct_splice hg1 hh hA
      have h2a := W.isAct_splice hg2 hh hA
      apply (h7 (W.splice g1 A h) (W.splice g2 A h) A h1a h2a hA hAne).1
      intro s hs
      have hsp1 : W.splice (W.constAct (W.splice g1 A h s)) A (W.splice g1 A h) =
                  W.splice (W.constAct (g1 s)) A h := by
        funext t; by_cases ha : A t
        · rw [W.splice_pos _ _ _ ha, W.splice_pos _ _ _ ha, W.splice_pos _ _ _ hs]
        · rw [W.splice_neg _ _ _ ha, W.splice_neg _ _ _ ha, W.splice_neg _ _ _ ha]
      rw [hsp1]
      apply (h7 (W.splice g2 A h) (W.splice (W.constAct (g1 s)) A h) A h2a
        (W.isAct_splice (W.const_act (g1 s)) hh hA) hA hAne).2
      intro t ht
      have hsp2 : W.splice (W.constAct (W.splice g2 A h t)) A (W.splice g2 A h) =
                  W.splice (W.constAct (g2 t)) A h := by
        funext u; by_cases ha : A u
        · rw [W.splice_pos _ _ _ ha, W.splice_pos _ _ _ ha, W.splice_pos _ _ _ ht]
        · rw [W.splice_neg _ _ _ ha, W.splice_neg _ _ _ ha, W.splice_neg _ _ _ ha]
      rw [hsp2]; exact hall_const (g1 s) (g2 t) h hh
    exact hnn (fun g1 g2 h hg1 hg2 hh => ⟨hdir g1 g2 h hg1 hg2 hh, hdir g2 g1 h hg2 hg1 hh⟩)
  exact ⟨h3a, h3bs⟩

end SWSpace

/--
**Corollary 5B (Gilboa 1987 Phase Transition — Machine-Verified)**:
The polynomial non-monotonic capacity `ψ(x, y)` on `SW_TwoSlice Bool` satisfies
`{P1, CumMeasurable, P2_UnambigSTP, Gilboa_P2_com, P4, P5, P6, P7}` simultaneously
while violating `P3a_WeakMono`!
-/
theorem P3_not_redundant_two_conseq_with_Gilboa_P2com :
    ∃ (W : SWSpace) (R : W.Pref),
      W.P1_WeakOrder R ∧ W.CumMeasurable R ∧ W.P2_UnambigSTP R ∧ W.Gilboa_P2_com R ∧
      W.P4_CumDom R ∧ W.P5_Nontriv R ∧ W.P6_Fineness R ∧ W.P7_GSW R ∧
      ¬ W.P3a_WeakMono R := by
  let W := SW_TwoSlice Bool
  let indB : Prop → Bool := fun P => @ite Bool P (Classical.propDecidable P) true false
  have hindB_pos : ∀ {P : Prop}, P → indB P = true := fun h => if_pos h
  have hindB_neg : ∀ {P : Prop}, ¬ P → indB P = false := fun h => if_neg h
  let pc : W.ProbCalibratedSetFn := {
    v := fun A => qDivPow2 (valTwoConseq (fun s => indB (A s))) 1
    ext := fun A B hiff => by
      have heq : (fun s : Bool × CoinSpace => indB (A s)) = (fun s : Bool × CoinSpace => indB (B s)) := by
        funext s; by_cases ha : A s
        · rw [hindB_pos ha, hindB_pos ((hiff s).1 ha)]
        · rw [hindB_neg ha, hindB_neg (fun hb => ha ((hiff s).2 hb))]
      change qEq (qDivPow2 (valTwoConseq (fun s : Bool × CoinSpace => indB (A s))) 1)
                 (qDivPow2 (valTwoConseq (fun s : Bool × CoinSpace => indB (B s))) 1)
      rw [heq]; exact qEq_refl _
    empty_eq := by
      change qEq (qDivPow2 (valTwoConseq (fun _ => indB False)) 1) qZero
      have h0 : (fun _ : Bool × CoinSpace => indB False) = W.constAct false :=
        funext (fun _ => hindB_neg (fun h => h))
      rw [h0]
      have hv := valTwoConseq_ua (f := W.constAct false) (f₀ := fun _ => false) (k := 0) (dep_const false) (fun _ _ => rfl)
      have h1 := qEq_trans hv (qEq_trans (qAdd_congr (coinAvgQ_const 0 qZero) (coinAvgQ_const 0 qZero)) (qAdd_zero_right qZero))
      exact qEq_trans ((qDivPow2_eq_iff 1).2 h1) (by decide)
    univ_eq := by
      change qEq (qDivPow2 (valTwoConseq (fun _ => indB True)) 1) qOne
      have h1 : (fun _ : Bool × CoinSpace => indB True) = W.constAct true :=
        funext (fun _ => hindB_pos trivial)
      rw [h1]
      have hv := valTwoConseq_ua (f := W.constAct true) (f₀ := fun _ => true) (k := 0) (dep_const true) (fun _ _ => rfl)
      have h2 := qEq_trans hv (qEq_trans (qAdd_congr (coinAvgQ_const 0 qOne) (coinAvgQ_const 0 qOne)) (show qEq (qAdd qOne qOne) (qOfInt 2) by decide))
      exact qEq_trans ((qDivPow2_eq_iff 1).2 h2) (by decide)
    bounds := fun A hA => by
      dsimp only
      have hact : W.isAct (fun s => indB (A s)) :=
        let ⟨⟨k0, hk0⟩, ⟨k1, hk1⟩⟩ := hA
        ⟨⟨k0, fun ω₁ ω₂ heq => congrArg indB (hk0 ω₁ ω₂ heq)⟩,
         ⟨k1, fun ω₁ ω₂ heq => congrArg indB (hk1 ω₁ ω₂ heq)⟩⟩
      have hb := valTwoConseq_bounds hact
      have h0 : qEq (qDivPow2 qZero 1) qZero := by decide
      have h2 : qEq (qDivPow2 (qOfInt 2) 1) qOne := by decide
      exact ⟨qLe_trans (qLe_of_qEq h0.symm) ((qDivPow2_le_iff 1).2 hb.1),
             qLe_trans ((qDivPow2_le_iff 1).2 hb.2) (qLe_of_qEq h2)⟩
    disj_add_ua := fun A B hA hB hdisj => by
      dsimp only
      let ⟨A₀, ⟨kA, hkA⟩, eA⟩ := hA
      let ⟨B₀, ⟨kB, hkB⟩, eB⟩ := hB
      let k := Nat.max kA kB
      have hkA' : DependsOn k A₀ := dep_mono hkA (Nat.le_max_left kA kB)
      have hkB' : DependsOn k B₀ := dep_mono hkB (Nat.le_max_right kA kB)
      have hdecA : ∀ b ω, indB (A (b, ω)) = indB (A₀ ω) := by
        intro b ω; by_cases h : A₀ ω
        · rw [hindB_pos ((eA b ω).2 h), hindB_pos h]
        · rw [hindB_neg (fun ha => h ((eA b ω).1 ha)), hindB_neg h]
      have hdecB : ∀ b ω, indB (B (b, ω)) = indB (B₀ ω) := by
        intro b ω; by_cases h : B₀ ω
        · rw [hindB_pos ((eB b ω).2 h), hindB_pos h]
        · rw [hindB_neg (fun hb => h ((eB b ω).1 hb)), hindB_neg h]
      have hdecU : ∀ b ω, indB (A (b, ω) ∨ B (b, ω)) = indB (A₀ ω ∨ B₀ ω) := by
        intro b ω; by_cases h : A₀ ω ∨ B₀ ω
        · have h' : A (b, ω) ∨ B (b, ω) := match h with | Or.inl ha => Or.inl ((eA b ω).2 ha) | Or.inr hb => Or.inr ((eB b ω).2 hb)
          rw [hindB_pos h', hindB_pos h]
        · have h' : ¬ (A (b, ω) ∨ B (b, ω)) := fun hu => h (match hu with | Or.inl ha => Or.inl ((eA b ω).1 ha) | Or.inr hb => Or.inr ((eB b ω).1 hb))
          rw [hindB_neg h', hindB_neg h]
      have dA : DependsOn k (fun ω => indB (A₀ ω)) := fun ω₁ ω₂ h => by dsimp only []; rw [hkA' ω₁ ω₂ h]
      have dB : DependsOn k (fun ω => indB (B₀ ω)) := fun ω₁ ω₂ h => by dsimp only []; rw [hkB' ω₁ ω₂ h]
      have dU : DependsOn k (fun ω => indB (A₀ ω ∨ B₀ ω)) := fun ω₁ ω₂ h => by dsimp only []; rw [hkA' ω₁ ω₂ h, hkB' ω₁ ω₂ h]
      have vA := qEq_trans ((qDivPow2_eq_iff 1).2 (valTwoConseq_ua (f := fun s => indB (A s)) dA hdecA)) (qDivPow2_double _ 0)
      have vB := qEq_trans ((qDivPow2_eq_iff 1).2 (valTwoConseq_ua (f := fun s => indB (B s)) dB hdecB)) (qDivPow2_double _ 0)
      have vU := qEq_trans ((qDivPow2_eq_iff 1).2 (valTwoConseq_ua (f := fun s => indB (A s ∨ B s)) dU hdecU)) (qDivPow2_double _ 0)
      have hdiv0 : ∀ q : Q, qEq (qDivPow2 q 0) q := fun q => by
        unfold qEq qDivPow2 pow2; simp only [Int.ofNat_mul, Int.ofNat_one, Int.mul_one]
      have hpt : ∀ ω, qEq (boolToQ (indB (A₀ ω ∨ B₀ ω)))
                          (qAdd (boolToQ (indB (A₀ ω))) (boolToQ (indB (B₀ ω)))) := by
        intro ω; by_cases ha : A₀ ω
        · have hnb : ¬ B₀ ω := fun hb => hdisj (false, ω) ⟨(eA false ω).2 ha, (eB false ω).2 hb⟩
          rw [hindB_pos (Or.inl ha), hindB_pos ha, hindB_neg hnb]
          unfold boolToQ; exact qEq_symm (qAdd_zero_right qOne)
        · by_cases hb : B₀ ω
          · rw [hindB_pos (Or.inr hb), hindB_neg ha, hindB_pos hb]
            unfold boolToQ; exact qEq_symm (qEq_trans (qAdd_comm qZero qOne) (qAdd_zero_right qOne))
          · have hnu : ¬ (A₀ ω ∨ B₀ ω) := fun hu => match hu with | Or.inl h => ha h | Or.inr h => hb h
            rw [hindB_neg hnu, hindB_neg ha, hindB_neg hb]
            unfold boolToQ; exact qEq_symm (qAdd_zero_right qZero)
      have hadd := coinAvgQ_add (k := k) (fun ω => boolToQ (indB (A₀ ω))) (fun ω => boolToQ (indB (B₀ ω)))
      have hm1 := coinAvgQ_mono (k := k) (fun ω => qLe_of_qEq (hpt ω))
      have hm2 := coinAvgQ_mono (k := k) (fun ω => qLe_of_qEq (hpt ω).symm)
      have heqM : qEq (coinAvgQ k (fun ω => boolToQ (indB (A₀ ω ∨ B₀ ω))))
                      (coinAvgQ k (fun ω => qAdd (boolToQ (indB (A₀ ω))) (boolToQ (indB (B₀ ω))))) := by
        unfold qLe at hm1 hm2; unfold qEq; omega
      exact qEq_trans vU (qEq_trans (hdiv0 _) (qEq_trans heqM (qEq_trans hadd
        (qAdd_congr (qEq_symm (qEq_trans vA (hdiv0 _))) (qEq_symm (qEq_trans vB (hdiv0 _)))))))
    fine_ua := fun ε hε => by
      dsimp only
      let ⟨m, hm⟩ := exists_invPow2_lt hε
      let P : Fin (pow2 m) → Bool × CoinSpace → Prop := fun j s => coinCell m j s.2
      refine ⟨pow2 m, P, ⟨fun j => ⟨coinCell m j, ⟨m, dep_coinCell m j⟩, fun _ _ => Iff.rfl⟩,
        fun s => coinCell_cover m s.2, fun j k s hj hk => coinCell_disjoint m j k s.2 hj hk⟩, fun j => ?_⟩
      have dP : DependsOn m (fun ω => indB (coinCell m j ω)) :=
        fun ω₁ ω₂ h => by dsimp only []; rw [dep_coinCell m j ω₁ ω₂ h]
      have vP := qEq_trans ((qDivPow2_eq_iff 1).2 (valTwoConseq_ua (f := fun s => indB (P j s)) dP (fun _ _ => rfl))) (qDivPow2_double _ 0)
      have hdiv0 : ∀ q : Q, qEq (qDivPow2 q 0) q := fun q => by
        unfold qEq qDivPow2 pow2; simp only [Int.ofNat_mul, Int.ofNat_one, Int.mul_one]
      have eInd : (fun ω => boolToQ (indB (coinCell m j ω))) = indQ (coinCell m j) := by
        funext ω; unfold boolToQ indQ; by_cases h : coinCell m j ω
        · rw [hindB_pos h, if_pos h]; rfl
        · rw [hindB_neg h, if_neg h]; rfl
      rw [eInd] at vP
      have hval := qEq_trans vP (qEq_trans (hdiv0 _) (coinAvgQ_coinCell m j))
      have hle : qLe (qInvPow2 m) ε :=
        qLe_trans (qLe_of_qEq (qEq_symm (qAdd_zero_right (qInvPow2 m))))
          (qLe_trans (qLe_of_qEq (qAdd_comm (qInvPow2 m) qZero)) (qLe_of_qLt hm))
      exact qLe_trans (qLe_of_qEq hval) hle
  }
  have hmeas_top : (∀ f, W.isAct f → W.isEvent (fun s => f s = true)) ∧
                   (∀ f, W.isUAAct f → W.isUAEvent (fun s => f s = true)) :=
    ⟨fun f ⟨⟨k0, hk0⟩, ⟨k1, hk1⟩⟩ =>
      ⟨⟨k0, fun ω₁ ω₂ h => congrArg (fun b => b = true) (hk0 ω₁ ω₂ h)⟩,
       ⟨k1, fun ω₁ ω₂ h => congrArg (fun b => b = true) (hk1 ω₁ ω₂ h)⟩⟩,
     fun f ⟨f₀, ⟨k, hk⟩, ef⟩ =>
      ⟨fun ω => f₀ ω = true, ⟨k, fun ω₁ ω₂ h => congrArg (fun b => b = true) (hk ω₁ ω₂ h)⟩,
       fun b ω => by dsimp only []; rw [ef b ω]⟩⟩
  have hres := W.two_conseq_prob_calibrated_suff pc (fun b => b = true) true false rfl Bool.false_ne_true hmeas_top
  rcases hres with ⟨h1, hmeas, h2, h4, h5, h6, h7, h2c⟩
  let Rpc : W.Pref := fun f g => qLe (pc.v (fun s => g s = true)) (pc.v (fun s => f s = true))
  have h2com : W.Gilboa_P2_com Rpc :=
    W.Gilboa_P2_com_tautology_on_bool rfl (W.P1_refl_of_complete h1.1) h2c.1
  have hnot3a : ¬ W.P3a_WeakMono Rpc := by
    intro h3a
    let A : Bool × CoinSpace → Prop := fun s => s.1 = true ∧ s.2 0 = false
    let f : Bool × CoinSpace → Bool := fun s => !s.1
    have hA : W.isEvent A :=
      ⟨⟨0, fun _ _ _ => by dsimp only [A]; apply propext; exact ⟨fun h => False.elim (Bool.false_ne_true h.1), fun h => False.elim (Bool.false_ne_true h.1)⟩⟩,
       ⟨1, fun ω₁ ω₂ heq => by dsimp only [A]; rw [heq 0 Nat.zero_lt_one]⟩⟩
    have hf : W.isAct f := ⟨⟨0, dep_const true⟩, ⟨0, dep_const false⟩⟩
    have hr := h3a A f true false hA hf h2c.1.1
    have hdec_eq : ∀ g : Bool × CoinSpace → Bool, (fun s => indB (g s = true)) = g := fun g =>
      funext (fun s => by
        cases g s
        · exact hindB_neg Bool.false_ne_true
        · exact hindB_pos rfl)
    change qLe (qDivPow2 (valTwoConseq _) 1) (qDivPow2 (valTwoConseq _) 1) at hr
    rw [hdec_eq, hdec_eq, qDivPow2_le_iff] at hr
    have h1_val : qEq (valTwoConseq (W.splice (W.constAct true) A f)) ⟨7, 4, by omega⟩ := by
      have h0 : DependsOn 1 (fun ω => W.splice (W.constAct true) A f (false, ω)) := fun _ _ _ => by
        dsimp only []
        rw [W.splice_neg _ _ _ (fun h => Bool.false_ne_true h.1), W.splice_neg _ _ _ (fun h => Bool.false_ne_true h.1)]
      have h1' : DependsOn 1 (fun ω => W.splice (W.constAct true) A f (true, ω)) := fun ω₁ ω₂ heq => by
        dsimp only []; unfold SWSpace.splice spliceFn; dsimp only [A]; rw [heq 0 Nat.zero_lt_one]; rfl
      have hv := valTwoConseq_eq h0 h1'
      have ex : qEq (coinAvgQ 1 (fun ω => boolToQ (W.splice (W.constAct true) A f (false, ω)))) qOne := by
        have heq : (fun ω => boolToQ (W.splice (W.constAct true) A f (false, ω))) = (fun _ => qOne) :=
          funext (fun ω => by rw [W.splice_neg _ _ _ (fun h => Bool.false_ne_true h.1)]; rfl)
        rw [heq]; exact coinAvgQ_const 1 qOne
      have ey : qEq (coinAvgQ 1 (fun ω => boolToQ (W.splice (W.constAct true) A f (true, ω)))) qHalf := by
        have e1 : W.splice (W.constAct true) A f (true, consBit false (fun _ => false)) = true := W.splice_pos _ _ _ ⟨rfl, rfl⟩
        have e2 : W.splice (W.constAct true) A f (true, consBit true (fun _ => false)) = false := W.splice_neg _ _ _ (fun h => Bool.noConfusion h.2)
        unfold coinAvgQ coinSumQ allPrefixes listSumQ; simp only [List.map, List.append]
        rw [e1, e2]; unfold boolToQ qEq qDivPow2 qAdd qOne qZero qHalf qOfInt pow2; decide
      exact qEq_trans hv (qEq_trans (psi2Q_congr ex ey) (by unfold psi2Q qEq qAdd qSub qMul qOne qHalf qOfInt; decide))
    have h2_val : qEq (valTwoConseq (W.splice (W.constAct false) A f)) (qOfInt 2) := by
      have h0 : DependsOn 0 (fun ω => W.splice (W.constAct false) A f (false, ω)) := fun _ _ _ => by
        dsimp only []
        rw [W.splice_neg _ _ _ (fun h => Bool.false_ne_true h.1), W.splice_neg _ _ _ (fun h => Bool.false_ne_true h.1)]
      have h1' : DependsOn 0 (fun ω => W.splice (W.constAct false) A f (true, ω)) := fun ω₁ ω₂ _ => by
        dsimp only []
        by_cases a1 : ω₁ 0 = false <;> by_cases a2 : ω₂ 0 = false
        · rw [W.splice_pos _ _ _ (show A (true, ω₁) from ⟨rfl, a1⟩), W.splice_pos _ _ _ (show A (true, ω₂) from ⟨rfl, a2⟩)]; rfl
        · rw [W.splice_pos _ _ _ (show A (true, ω₁) from ⟨rfl, a1⟩), W.splice_neg _ _ _ (show ¬ A (true, ω₂) from fun h => a2 h.2)]; rfl
        · rw [W.splice_neg _ _ _ (show ¬ A (true, ω₁) from fun h => a1 h.2), W.splice_pos _ _ _ (show A (true, ω₂) from ⟨rfl, a2⟩)]; rfl
        · rw [W.splice_neg _ _ _ (show ¬ A (true, ω₁) from fun h => a1 h.2), W.splice_neg _ _ _ (show ¬ A (true, ω₂) from fun h => a2 h.2)]
      have hv := valTwoConseq_eq h0 h1'
      have ex : qEq (coinAvgQ 0 (fun ω => boolToQ (W.splice (W.constAct false) A f (false, ω)))) qOne := by
        have heq : (fun ω => boolToQ (W.splice (W.constAct false) A f (false, ω))) = (fun _ => qOne) :=
          funext (fun ω => by rw [W.splice_neg _ _ _ (fun h => Bool.false_ne_true h.1)]; rfl)
        rw [heq]; exact coinAvgQ_const 0 qOne
      have ey : qEq (coinAvgQ 0 (fun ω => boolToQ (W.splice (W.constAct false) A f (true, ω)))) qZero := by
        have heq : (fun ω => boolToQ (W.splice (W.constAct false) A f (true, ω))) = (fun _ => qZero) :=
          funext (fun ω => by by_cases h' : ω 0 = false
                              · rw [W.splice_pos _ _ _ (show A (true, ω) from ⟨rfl, h'⟩)]; rfl
                              · rw [W.splice_neg _ _ _ (show ¬ A (true, ω) from fun h => h' h.2)]; rfl)
        rw [heq]; exact coinAvgQ_const 0 qZero
      exact qEq_trans hv (qEq_trans (psi2Q_congr ex ey) (by unfold psi2Q qEq qAdd qSub qMul qOne qZero qOfInt; decide))
    rw [qLe_congr h2_val h1_val] at hr; exact absurd hr (by decide)
  exact ⟨W, Rpc, h1, hmeas, h2, h2com, h4, h5, h6, h7, hnot3a⟩

/--
**Remark 1 (Why Gilboa 1987 Requires All 6 Pairs of Mutual Comonotonicity — Machine-Verified)**:
On `S = Bool`, `C = Fin 3`, the standard monotone unanimity Choquet expected utility
`V(x) = min(x false, x true)` satisfies `P1_WeakOrder`, `P3a_WeakMono`, `P5_ThreeConseq`,
and full 6-pair `Gilboa_P2_com`, yet on `A = {false}`, `f = (2, 0)`, `g = (1, 0)`,
`h = (0, 1)`, `h' = (0, 2)`:
- all 4 side pairs AND the diagonal `(g A h, f A h')` are comonotonic (5 of 6 pairs!),
- only the single cross-diagonal `(f A h, g A h') = ((2, 1), (1, 2))` fails comonotonicity,
- yet `g A h ≽ f A h` (`min(1,1) = 1 = min(2,1)`) while `¬ (g A h' ≽ f A h')` (`min(1,2) = 1 < 2 = min(2,2)`).
-/
theorem gilboa_5pair_comonotonic_STP_fails_for_unanimity_CEU :
    ∃ (W : SWSpace) (R : W.Pref) (A : W.S → Prop) (f g h h' : W.S → W.C),
      W.P1_WeakOrder R ∧ W.P3a_WeakMono R ∧ W.P5_ThreeConseq R ∧ W.Gilboa_P2_com R ∧
      W.isEvent A ∧ W.isAct f ∧ W.isAct g ∧ W.isAct h ∧ W.isAct h' ∧
      W.IsComonotonic R (W.splice f A h) (W.splice g A h) ∧
      W.IsComonotonic R (W.splice f A h') (W.splice g A h') ∧
      W.IsComonotonic R (W.splice f A h) (W.splice f A h') ∧
      W.IsComonotonic R (W.splice g A h) (W.splice g A h') ∧
      W.IsComonotonic R (W.splice g A h) (W.splice f A h') ∧
      ¬ W.IsComonotonic R (W.splice f A h) (W.splice g A h') ∧
      R (W.splice g A h) (W.splice f A h) ∧
      ¬ R (W.splice g A h') (W.splice f A h') := by
  let W := SW_Discrete Bool false (Fin 3)
  let V : (Bool → Fin 3) → Nat := fun x => if (x false).val ≤ (x true).val then (x false).val else (x true).val
  let R : W.Pref := fun x y => V y ≤ V x
  have hV_const : ∀ c : Fin 3, V (W.constAct c) = c.val := fun c => by
    dsimp only [V, SWSpace.constAct]; split <;> omega
  have hcStrict_iff : ∀ a b : Fin 3, W.cStrict R a b ↔ b.val < a.val := by
    intro a b; constructor
    · intro ⟨h1, h2⟩
      change V (W.constAct b) ≤ V (W.constAct a) at h1
      change ¬ (V (W.constAct a) ≤ V (W.constAct b)) at h2
      rw [hV_const, hV_const] at h1 h2; omega
    · intro hlt
      exact ⟨by change V (W.constAct b) ≤ V (W.constAct a); rw [hV_const, hV_const]; omega,
             by change ¬ (V (W.constAct a) ≤ V (W.constAct b)); rw [hV_const, hV_const]; omega⟩
  have h1 : W.P1_WeakOrder R :=
    ⟨fun _ _ _ _ => Nat.le_total _ _, fun _ _ _ _ _ _ h12 h23 => Nat.le_trans h23 h12⟩
  have h3a : W.P3a_WeakMono R := by
    intro A f α β _ _ hαβ
    change V (W.constAct β) ≤ V (W.constAct α) at hαβ
    rw [hV_const, hV_const] at hαβ
    have hpt : ∀ s : Bool, (W.splice (W.constAct β) A f s).val ≤ (W.splice (W.constAct α) A f s).val := by
      intro s; by_cases hs : A s
      · rw [W.splice_pos _ _ _ hs, W.splice_pos _ _ _ hs]; dsimp only [SWSpace.constAct]; omega
      · rw [W.splice_neg _ _ _ hs, W.splice_neg _ _ _ hs]; exact Nat.le_refl _
    have h0 := hpt false; have h1' := hpt true
    change V (W.splice (W.constAct β) A f) ≤ V (W.splice (W.constAct α) A f)
    dsimp only [V]; split <;> split <;> omega
  have h53 : W.P5_ThreeConseq R :=
    ⟨(2 : Fin 3), (1 : Fin 3), (0 : Fin 3),
     (hcStrict_iff 2 1).2 (by decide), (hcStrict_iff 1 0).2 (by decide)⟩
  have h2com : W.Gilboa_P2_com R := by
    intro A f g h h' _ _ _ _ _ _ _ _ _ hd1 hd2
    by_cases af : A false <;> by_cases at' : A true
    · have e1 : W.splice f A h = W.splice f A h' := funext (fun b => by
        cases b
        · rw [W.splice_pos _ _ _ af, W.splice_pos _ _ _ af]
        · rw [W.splice_pos _ _ _ at', W.splice_pos _ _ _ at'])
      have e2 : W.splice g A h = W.splice g A h' := funext (fun b => by
        cases b
        · rw [W.splice_pos _ _ _ af, W.splice_pos _ _ _ af]
        · rw [W.splice_pos _ _ _ at', W.splice_pos _ _ _ at'])
      rw [e1, e2]
    · have e_fh_f : W.splice f A h false = f false := W.splice_pos _ _ _ af
      have e_fh_t : W.splice f A h true = h true := W.splice_neg _ _ _ at'
      have e_gh_f : W.splice g A h false = g false := W.splice_pos _ _ _ af
      have e_gh_t : W.splice g A h true = h true := W.splice_neg _ _ _ at'
      have e_fh'_f : W.splice f A h' false = f false := W.splice_pos _ _ _ af
      have e_fh'_t : W.splice f A h' true = h' true := W.splice_neg _ _ _ at'
      have e_gh'_f : W.splice g A h' false = g false := W.splice_pos _ _ _ af
      have e_gh'_t : W.splice g A h' true = h' true := W.splice_neg _ _ _ at'
      change V (W.splice g A h) ≤ V (W.splice f A h) ↔ V (W.splice g A h') ≤ V (W.splice f A h')
      dsimp only [V]
      rw [e_fh_f, e_fh_t, e_gh_f, e_gh_t, e_fh'_f, e_fh'_t, e_gh'_f, e_gh'_t]
      constructor
      · intro hle
        apply Classical.byContradiction; intro hnot
        have hlt_a : (f false).val < (g false).val ∧ (f false).val < (h' true).val ∧ (h true).val ≤ (f false).val := by
          split at hle <;> split at hle <;> split at hnot <;> split at hnot <;> omega
        apply hd2 false true
        rw [e_gh_f, e_gh_t, e_fh'_f, e_fh'_t, hcStrict_iff, hcStrict_iff]; omega
      · intro hle
        apply Classical.byContradiction; intro hnot
        have hlt_a : (f false).val < (g false).val ∧ (f false).val < (h true).val ∧ (h' true).val ≤ (f false).val := by
          split at hle <;> split at hle <;> split at hnot <;> split at hnot <;> omega
        apply hd1 true false
        rw [e_fh_f, e_fh_t, e_gh'_f, e_gh'_t, hcStrict_iff, hcStrict_iff]; omega
    · have e_fh_f : W.splice f A h false = h false := W.splice_neg _ _ _ af
      have e_fh_t : W.splice f A h true = f true := W.splice_pos _ _ _ at'
      have e_gh_f : W.splice g A h false = h false := W.splice_neg _ _ _ af
      have e_gh_t : W.splice g A h true = g true := W.splice_pos _ _ _ at'
      have e_fh'_f : W.splice f A h' false = h' false := W.splice_neg _ _ _ af
      have e_fh'_t : W.splice f A h' true = f true := W.splice_pos _ _ _ at'
      have e_gh'_f : W.splice g A h' false = h' false := W.splice_neg _ _ _ af
      have e_gh'_t : W.splice g A h' true = g true := W.splice_pos _ _ _ at'
      change V (W.splice g A h) ≤ V (W.splice f A h) ↔ V (W.splice g A h') ≤ V (W.splice f A h')
      dsimp only [V]
      rw [e_fh_f, e_fh_t, e_gh_f, e_gh_t, e_fh'_f, e_fh'_t, e_gh'_f, e_gh'_t]
      constructor
      · intro hle
        apply Classical.byContradiction; intro hnot
        have hlt_a : (f true).val < (g true).val ∧ (f true).val < (h' false).val ∧ (h false).val ≤ (f true).val := by
          split at hle <;> split at hle <;> split at hnot <;> split at hnot <;> omega
        apply hd2 true false
        rw [e_gh_f, e_gh_t, e_fh'_f, e_fh'_t, hcStrict_iff, hcStrict_iff]; omega
      · intro hle
        apply Classical.byContradiction; intro hnot
        have hlt_a : (f true).val < (g true).val ∧ (f true).val < (h false).val ∧ (h' false).val ≤ (f true).val := by
          split at hle <;> split at hle <;> split at hnot <;> split at hnot <;> omega
        apply hd1 false true
        rw [e_fh_f, e_fh_t, e_gh'_f, e_gh'_t, hcStrict_iff, hcStrict_iff]; omega
    · have e1 : W.splice f A h = W.splice g A h := funext (fun b => by
        cases b
        · rw [W.splice_neg _ _ _ af, W.splice_neg _ _ _ af]
        · rw [W.splice_neg _ _ _ at', W.splice_neg _ _ _ at'])
      have e2 : W.splice f A h' = W.splice g A h' := funext (fun b => by
        cases b
        · rw [W.splice_neg _ _ _ af, W.splice_neg _ _ _ af]
        · rw [W.splice_neg _ _ _ at', W.splice_neg _ _ _ at'])
      rw [e1, e2]; exact ⟨fun _ => Nat.le_refl _, fun _ => Nat.le_refl _⟩
  let A : Bool → Prop := fun s => s = false
  let f : Bool → Fin 3 := fun s => if s = false then 2 else 0
  let g : Bool → Fin 3 := fun s => if s = false then 1 else 0
  let h : Bool → Fin 3 := fun s => if s = false then 0 else 1
  let h' : Bool → Fin 3 := fun s => if s = false then 0 else 2
  have e_fh_f : W.splice f A h false = (2 : Fin 3) := W.splice_pos f h A rfl
  have e_fh_t : W.splice f A h true = (1 : Fin 3) := W.splice_neg f h A (by decide)
  have e_gh_const : ∀ s : Bool, W.splice g A h s = (1 : Fin 3) := fun s => by
    cases s
    · exact W.splice_pos g h A rfl
    · exact W.splice_neg g h A (by decide)
  have e_fh'_const : ∀ s : Bool, W.splice f A h' s = (2 : Fin 3) := fun s => by
    cases s
    · exact W.splice_pos f h' A rfl
    · exact W.splice_neg f h' A (by decide)
  have e_gh'_f : W.splice g A h' false = (1 : Fin 3) := W.splice_pos g h' A rfl
  have e_gh'_t : W.splice g A h' true = (2 : Fin 3) := W.splice_neg g h' A (by decide)
  have hconst_r : ∀ (u v : Bool → Fin 3) (c : Fin 3), (∀ s, v s = c) → W.IsComonotonic R u v := by
    intro u v c hv s t ⟨_, h2⟩; rw [hv t, hv s, hcStrict_iff] at h2; omega
  have hconst_l : ∀ (u v : Bool → Fin 3) (c : Fin 3), (∀ s, u s = c) → W.IsComonotonic R u v := by
    intro u v c hu s t ⟨h1', _⟩; rw [hu s, hu t, hcStrict_iff] at h1'; omega
  have hnot_diag : ¬ W.IsComonotonic R (W.splice f A h) (W.splice g A h') := by
    intro hcom
    apply hcom false true
    rw [e_fh_f, e_fh_t, e_gh'_f, e_gh'_t, hcStrict_iff]; exact ⟨by decide, by decide⟩
  have hpref1 : R (W.splice g A h) (W.splice f A h) := by
    change V (W.splice f A h) ≤ V (W.splice g A h)
    dsimp only [V]; rw [e_fh_f, e_fh_t, e_gh_const false, e_gh_const true]; decide
  have hnpref2 : ¬ R (W.splice g A h') (W.splice f A h') := by
    change ¬ (V (W.splice f A h') ≤ V (W.splice g A h'))
    dsimp only [V]; rw [e_fh'_const false, e_fh'_const true, e_gh'_f, e_gh'_t]; decide
  exact ⟨W, R, A, f, g, h, h', h1, h3a, h53, h2com, trivial, trivial, trivial, trivial, trivial,
         hconst_r _ _ 1 e_gh_const, hconst_l _ _ 2 e_fh'_const, hconst_r _ _ 2 e_fh'_const,
         hconst_l _ _ 1 e_gh_const, hconst_l _ _ 1 e_gh_const, hnot_diag, hpref1, hnpref2⟩

/-! ### Countermodel 12 (Machina & Schmeidler Indifference-Substitution Boundary — Machine-Verified)

On `S = Bool`, `C = Fin 3` (`0 = γ, 1 = α, 2 = β` with `α ~ β ≻ γ`),
`V(f) = 0` if `f = (γ, γ)`, `3` if both outcomes ∈ `{α, β}`, `1` if one `α` and one `γ`, `2` if one `β` and one `γ`.
Satisfies `P1_WeakOrder, MS_P4star, P5_Nontriv, Savage_P7, Savage_P7_Cond, P3a_StrictPremise`
while violating `IndiffSub` and `P3a_WeakMono`!
-/

/-- Scoring function for Countermodel 12 (Machina & Schmeidler indifference-substitution boundary). -/
def msScore (a b : Fin 3) : Nat :=
  match a.val, b.val with
  | 0, 0 => 0
  | 1, 0 => 1
  | 0, 1 => 1
  | 2, 0 => 2
  | 0, 2 => 2
  | _, _ => 3

theorem countermodel_MS_indiffSub_independent :
    ∃ (W : SWSpace) (R : W.Pref),
      W.P1_WeakOrder R ∧ W.MS_P4star R ∧ W.P5_Nontriv R ∧
      W.Savage_P7 R ∧ W.Savage_P7_Cond R ∧ W.P3a_StrictPremise R ∧
      ¬ W.IndiffSub R ∧ ¬ W.P3a_WeakMono R := by
  let W := SW_Discrete Bool false (Fin 3)
  let R : W.Pref := fun f g => msScore (g false) (g true) ≤ msScore (f false) (f true)
  have h1 : W.P1_WeakOrder R := ⟨fun _ _ _ _ => Nat.le_total _ _, fun _ _ _ _ _ _ h12 h23 => Nat.le_trans h23 h12⟩
  have h4s : W.MS_P4star R := by
    intro A B g h ah al bh bl _ _ hdisj _ _ ha hb hpre
    have hst : ∀ x y : Fin 3, W.cStrict R x y → (x = 1 ∨ x = 2) ∧ y = 0 := by
      intro x y ⟨hxy, hnyx⟩
      change msScore y y ≤ msScore x x at hxy
      change ¬ (msScore x x ≤ msScore y y) at hnyx
      rcases x with ⟨xv, hxv⟩; rcases y with ⟨yv, hyv⟩
      match xv, yv with
      | 0, 0 | 0, 1 | 0, 2 | 1, 1 | 1, 2 | 2, 1 | 2, 2 =>
        dsimp only [msScore] at hxy hnyx; omega
      | 1, 0 => exact ⟨Or.inl rfl, rfl⟩
      | 2, 0 => exact ⟨Or.inr rfl, rfl⟩
    have h1lt : ∀ (x z : Fin 3), (x = 1 ∨ x = 2) → msScore 0 z < msScore x z ∧ msScore z 0 < msScore z x := by
      intro x z hx
      rcases hx with rfl | rfl <;> rcases z with ⟨zv, hzv⟩ <;>
        (match zv with | 0 | 1 | 2 => dsimp only [msScore]; omega)
    have hsym : ∀ x : Fin 3, msScore x 0 = msScore 0 x := by
      intro ⟨xv, hxv⟩; match xv with | 0 | 1 | 2 => rfl
    have ⟨hah, hal⟩ := hst ah al ha; subst hal
    have ⟨hbh, hbl⟩ := hst bh bl hb; subst hbl
    change msScore _ _ ≤ msScore _ _ at hpre ⊢
    by_cases af : A false <;> by_cases at' : A true <;> by_cases bf : B false <;> by_cases bt : B true
    · exact False.elim (hdisj false ⟨af, bf⟩)
    · exact False.elim (hdisj false ⟨af, bf⟩)
    · exact False.elim (hdisj true ⟨at', bt⟩)
    · rw [W.splice_pos _ _ _ af, W.splice_pos _ _ _ at', W.splice_pos _ _ _ af, W.splice_pos _ _ _ at']
      dsimp only [SWSpace.constAct]
      rcases hbh with rfl | rfl <;> decide
    · exact False.elim (hdisj false ⟨af, bf⟩)
    · exact False.elim (hdisj false ⟨af, bf⟩)
    · rw [W.splice_pos _ _ _ af, W.splice_neg _ _ _ at', W.splice_pos _ _ _ bt,
          W.splice_pos _ _ _ af, W.splice_neg _ _ _ at', W.splice_pos _ _ _ bt]
      exact Nat.le_of_eq (hsym bh).symm
    · rw [W.splice_pos _ _ _ af, W.splice_neg _ _ _ at', W.splice_neg _ _ _ bt,
          W.splice_pos _ _ _ af, W.splice_neg _ _ _ at', W.splice_neg _ _ _ bt]
      exact Nat.le_of_lt (h1lt bh (h true) hbh).1
    · exact False.elim (hdisj true ⟨at', bt⟩)
    · rw [W.splice_neg _ _ _ af, W.splice_pos _ _ _ bf, W.splice_pos _ _ _ at',
          W.splice_neg _ _ _ af, W.splice_pos _ _ _ bf, W.splice_pos _ _ _ at']
      exact Nat.le_of_eq (hsym bh)
    · exact False.elim (hdisj true ⟨at', bt⟩)
    · rw [W.splice_neg _ _ _ af, W.splice_neg _ _ _ bf, W.splice_pos _ _ _ at',
          W.splice_neg _ _ _ af, W.splice_neg _ _ _ bf, W.splice_pos _ _ _ at']
      exact Nat.le_of_lt (h1lt bh (h false) hbh).2
    · rw [W.splice_neg _ _ _ af, W.splice_pos _ _ _ bf, W.splice_neg _ _ _ at', W.splice_pos _ _ _ bt,
          W.splice_neg _ _ _ af, W.splice_pos _ _ _ bf, W.splice_neg _ _ _ at', W.splice_pos _ _ _ bt] at hpre
      dsimp only [SWSpace.constAct] at hpre
      rcases hah with rfl | rfl <;> exact absurd hpre (by decide)
    · rw [W.splice_neg _ _ _ af, W.splice_pos _ _ _ bf, W.splice_neg _ _ _ at', W.splice_neg _ _ _ bt,
          W.splice_neg _ _ _ af, W.splice_pos _ _ _ bf, W.splice_neg _ _ _ at', W.splice_neg _ _ _ bt] at hpre
      exact False.elim (Nat.not_le_of_gt (h1lt ah (g true) hah).1 hpre)
    · rw [W.splice_neg _ _ _ af, W.splice_neg _ _ _ bf, W.splice_neg _ _ _ at', W.splice_pos _ _ _ bt,
          W.splice_neg _ _ _ af, W.splice_neg _ _ _ bf, W.splice_neg _ _ _ at', W.splice_pos _ _ _ bt] at hpre
      exact False.elim (Nat.not_le_of_gt (h1lt ah (g false) hah).2 hpre)
    · rw [W.splice_neg _ _ _ af, W.splice_neg _ _ _ bf, W.splice_neg _ _ _ at', W.splice_neg _ _ _ bt,
          W.splice_neg _ _ _ af, W.splice_neg _ _ _ bf, W.splice_neg _ _ _ at', W.splice_neg _ _ _ bt]
      exact Nat.le_refl _
  have h5 : W.P5_Nontriv R :=
    ⟨(1 : Fin 3), (0 : Fin 3), show msScore 0 0 ≤ msScore 1 1 by decide, show ¬ (msScore 1 1 ≤ msScore 0 0) by decide⟩
  have h7_core : ∀ (f G h : Bool → Fin 3) (A : Bool → Prop), (∃ s, A s) →
      ((∀ s, A s → R (W.splice (W.constAct (f s)) A h) G) → R (W.splice f A h) G) ∧
      ((∀ s, A s → R G (W.splice (W.constAct (f s)) A h)) → R G (W.splice f A h)) := by
    intro f G h A ⟨s0, hs0⟩
    by_cases hother : A (!s0)
    · have hAf : A false := by cases s0 <;> assumption
      have hAt : A true := by cases s0 <;> assumption
      have hsp_all : ∀ c, W.splice (W.constAct c) A h = W.constAct c := fun c =>
        funext (fun b => match b with
          | false => W.splice_pos _ _ _ hAf
          | true => W.splice_pos _ _ _ hAt)
      have hsp_f : W.splice f A h = f :=
        funext (fun b => match b with
          | false => W.splice_pos _ _ _ hAf
          | true => W.splice_pos _ _ _ hAt)
      rw [hsp_f]
      have hbounds : ∀ a b : Fin 3, (msScore a a ≤ msScore a b ∨ msScore b b ≤ msScore a b) ∧
                                    (msScore a b ≤ msScore a a ∨ msScore a b ≤ msScore b b) := by
        intro ⟨av, hav⟩ ⟨bv, hbv⟩
        match av, bv with
        | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 =>
          dsimp only [msScore]; omega
      constructor
      · intro hall
        have hf0 := hall false hAf; rw [hsp_all] at hf0
        have hf1 := hall true hAt; rw [hsp_all] at hf1
        cases (hbounds (f false) (f true)).1 with
        | inl hle => exact Nat.le_trans hf0 hle
        | inr hle => exact Nat.le_trans hf1 hle
      · intro hall
        have hf0 := hall false hAf; rw [hsp_all] at hf0
        have hf1 := hall true hAt; rw [hsp_all] at hf1
        cases (hbounds (f false) (f true)).2 with
        | inl hle => exact Nat.le_trans hle hf0
        | inr hle => exact Nat.le_trans hle hf1
    · have hsp : W.splice (W.constAct (f s0)) A h = W.splice f A h := funext (fun b => by
        by_cases hb : A b
        · have heq : b = s0 := by cases s0 <;> cases b <;> first | rfl | exact False.elim (hother hb)
          rw [W.splice_pos _ _ _ hb, W.splice_pos _ _ _ hb, heq]; rfl
        · rw [W.splice_neg _ _ _ hb, W.splice_neg _ _ _ hb])
      exact ⟨fun hall => by have hr := hall s0 hs0; rw [hsp] at hr; exact hr,
             fun hall => by have hr := hall s0 hs0; rw [hsp] at hr; exact hr⟩
  have h7sav : W.Savage_P7 R := fun f g A _ _ _ hne => by
    have hc := h7_core f g f A hne
    have hff : W.splice f A f = f := funext (fun b => by
      by_cases hb : A b
      · rw [W.splice_pos _ _ _ hb]
      · rw [W.splice_neg _ _ _ hb])
    rw [hff] at hc; exact hc
  have h7cond : W.Savage_P7_Cond R := fun f g h A _ _ _ _ hne =>
    ⟨(h7_core f (W.splice g A h) h A hne).1, (h7_core g (W.splice f A h) h A hne).2⟩
  have h3as : W.P3a_StrictPremise R := (W.MS_P3_of_constComplete_indiffSub (W.P1_refl_of_complete h1.1) h4s h7sav).1
  have hnotSub : ¬ W.IndiffSub R := by
    intro hisub
    have h := hisub (fun b : Bool => b = false) (W.constAct (0 : Fin 3)) (1 : Fin 3) (2 : Fin 3) trivial trivial
      ⟨show msScore 2 2 ≤ msScore 1 1 by decide, show msScore 1 1 ≤ msScore 2 2 by decide⟩
    change msScore (W.splice (W.constAct (2 : Fin 3)) (fun b : Bool => b = false) (W.constAct (0 : Fin 3)) false)
                   (W.splice (W.constAct (2 : Fin 3)) (fun b : Bool => b = false) (W.constAct (0 : Fin 3)) true) ≤
           msScore (W.splice (W.constAct (1 : Fin 3)) (fun b : Bool => b = false) (W.constAct (0 : Fin 3)) false)
                   (W.splice (W.constAct (1 : Fin 3)) (fun b : Bool => b = false) (W.constAct (0 : Fin 3)) true) at h
    have e2f : W.splice (W.constAct (2 : Fin 3)) (fun b : Bool => b = false) (W.constAct (0 : Fin 3)) false = (2 : Fin 3) :=
      W.splice_pos _ _ _ rfl
    have e2t : W.splice (W.constAct (2 : Fin 3)) (fun b : Bool => b = false) (W.constAct (0 : Fin 3)) true = (0 : Fin 3) :=
      W.splice_neg _ _ _ (by decide)
    have e1f : W.splice (W.constAct (1 : Fin 3)) (fun b : Bool => b = false) (W.constAct (0 : Fin 3)) false = (1 : Fin 3) :=
      W.splice_pos _ _ _ rfl
    have e1t : W.splice (W.constAct (1 : Fin 3)) (fun b : Bool => b = false) (W.constAct (0 : Fin 3)) true = (0 : Fin 3) :=
      W.splice_neg _ _ _ (by decide)
    rw [e2f, e2t, e1f, e1t] at h
    exact absurd h (by decide)
  have hnot3a : ¬ W.P3a_WeakMono R := by
    intro h3a; exact hnotSub (fun A f α β hA hf hind => h3a A f α β hA hf hind.1)
  exact ⟨W, R, h1, h4s, h5, h7sav, h7cond, h3as, hnotSub, hnot3a⟩

/-! ### Part VIII.4: Countermodel 11 (CM11) — Solving the Savage + P6 Open Problem Negatively! -/

/-- Numerical payoff extraction `fNum`: `some x ↦ x.val`, `none (γ) ↦ 0`. -/
def cm11Num (c : Option QUnit) : Q := match c with | some x => x.val | none => qZero

/-- Indicator of the disconnected consequence `γ = none`. -/
def cm11Gam (c : Option QUnit) : Q := match c with | some _ => qZero | none => qOne

/-- Conditional fair coin expectation given `ω(0) = false`: `E_{P1}[F] = coinAvgQ k (F ∘ consBit false)`. -/
def coinAvgFalseQ (k : Nat) (F : CoinSpace → Q) : Q := coinAvgQ k (fun ω => F (consBit false ω))

theorem dep_consBit_le {k : Nat} {α : Type} {F : CoinSpace → α} (b : Bool) (hF : DependsOn k F) :
    DependsOn k (fun ω => F (consBit b ω)) := by
  intro ω₁ ω₂ h; apply hF; intro i hi
  cases i with
  | zero => rfl
  | succ j => exact h j (Nat.lt_of_succ_lt hi)

theorem coinAvgFalseQ_eq_of_dep {k₁ k₂ : Nat} {F : CoinSpace → Q}
    (h1 : DependsOn k₁ F) (h2 : DependsOn k₂ F) :
    qEq (coinAvgFalseQ k₁ F) (coinAvgFalseQ k₂ F) :=
  coinAvgQ_eq_of_dep (dep_consBit_le false h1) (dep_consBit_le false h2)

/-- Fundamental domination inequality `P1[F] ≤ 2 · P2[F]` for every nonnegative cylinder function `F ≥ 0`. -/
theorem coinAvgFalseQ_le_two_coinAvgQ {k : Nat} {F : CoinSpace → Q}
    (hF : DependsOn k F) (hnn : ∀ ω, qLe qZero (F ω)) :
    qLe (coinAvgFalseQ k F) (qAdd (coinAvgQ k F) (coinAvgQ k F)) := by
  have hsum_nn : qLe qZero (coinSumQ k (fun ω => F (consBit true ω))) := by
    have h0 := coinAvgQ_const k qZero
    have hm : qLe (coinAvgQ k (fun _ => qZero)) (coinAvgQ k (fun ω => F (consBit true ω))) :=
      coinAvgQ_mono (fun ω => hnn _)
    have hle0 := qLe_trans (qLe_of_qEq h0.symm) hm
    unfold coinAvgQ at hle0
    have hz : qEq (qDivPow2 qZero k) qZero := by
      unfold qEq qDivPow2 qZero qOfInt; simp only [Int.zero_mul]
    exact (qDivPow2_le_iff k).1 (qLe_trans (qLe_of_qEq hz) hle0)
  have hsum_le : qLe (coinSumQ k (fun ω => F (consBit false ω))) (coinSumQ (k + 1) F) :=
    qLe_trans (qLe_of_qEq (qEq_symm (qAdd_zero_right _)))
      (qLe_trans (qAdd_mono (qLe_refl _) hsum_nn) (qLe_of_qEq (qEq_symm (coinSumQ_succ k F))))
  have hdiv : qLe (qDivPow2 (coinSumQ k (fun ω => F (consBit false ω))) (k + 1)) (coinAvgQ (k + 1) F) :=
    (qDivPow2_le_iff (k + 1)).2 hsum_le
  have hstep := qAdd_mono hdiv hdiv
  have hdb := qDivPow2_double (coinSumQ k (fun ω => F (consBit false ω))) k
  have hdiv_add : ∀ a : Q, qEq (qAdd (qDivPow2 a (k + 1)) (qDivPow2 a (k + 1))) (qDivPow2 (qAdd a a) (k + 1)) := by
    intro a; unfold qEq qDivPow2 qAdd; simp only [Int.ofNat_mul, Int.add_mul]
    have e1 : a.num * (↑a.den * ↑(pow2 (k + 1))) * (↑a.den * ↑a.den * ↑(pow2 (k + 1))) =
              a.num * ↑a.den * (↑a.den * ↑(pow2 (k + 1)) * (↑a.den * ↑(pow2 (k + 1)))) := by
      calc a.num * (↑a.den * ↑(pow2 (k + 1))) * (↑a.den * ↑a.den * ↑(pow2 (k + 1)))
          = a.num * ↑a.den * (↑(pow2 (k + 1)) * (↑a.den * ↑a.den * ↑(pow2 (k + 1)))) := by simp only [Int.mul_assoc]
        _ = a.num * ↑a.den * ((↑(pow2 (k + 1)) * ↑a.den) * (↑a.den * ↑(pow2 (k + 1)))) := by simp only [Int.mul_assoc]
        _ = a.num * ↑a.den * (↑a.den * ↑(pow2 (k + 1)) * (↑a.den * ↑(pow2 (k + 1)))) := by rw [Int.mul_comm (↑(pow2 (k + 1)) : Int) ↑a.den]
    omega
  have hlhs := qEq_trans (hdiv_add _) hdb
  have hrhs := qAdd_congr (coinAvgQ_succ_of_dep hF) (coinAvgQ_succ_of_dep hF)
  exact qLe_trans (qLe_of_qEq hlhs.symm) (qLe_trans hstep (qLe_of_qEq hrhs))

/-- Depth-independent `P1` expectation of `F` on `CoinSpace`. -/
noncomputable def cylAvgFalse (F : CoinSpace → Q) (hF : IsCylAct F) : Q :=
  coinAvgFalseQ (Classical.choose hF) F

theorem cylAvgFalse_eq {F : CoinSpace → Q} (hF : IsCylAct F) {k : Nat} (hk : DependsOn k F) :
    qEq (cylAvgFalse F hF) (coinAvgFalseQ k F) :=
  coinAvgFalseQ_eq_of_dep (Classical.choose_spec hF) hk

/-- CM11 utility functionals: `U1(f) = E_{P1}[fNum] + 3 E_{P2}[fGam]`, `U2(f) = E_{P1}[fNum] - E_{P2}[fGam]`. -/
noncomputable def valCM11_1 (f : CoinSpace → Option QUnit) : Q :=
  @dite Q (IsCylAct f) (Classical.propDecidable _)
    (fun h =>
      let e1 := cylAvgFalse (fun ω => cm11Num (f ω)) (let ⟨k, hk⟩ := h; ⟨k, dep_comp cm11Num hk⟩)
      let e2 := cylAvg (fun ω => cm11Gam (f ω)) (let ⟨k, hk⟩ := h; ⟨k, dep_comp cm11Gam hk⟩)
      qAdd e1 (qMul (qOfInt 3) e2))
    (fun _ => qZero)

noncomputable def valCM11_2 (f : CoinSpace → Option QUnit) : Q :=
  @dite Q (IsCylAct f) (Classical.propDecidable _)
    (fun h =>
      let e1 := cylAvgFalse (fun ω => cm11Num (f ω)) (let ⟨k, hk⟩ := h; ⟨k, dep_comp cm11Num hk⟩)
      let e2 := cylAvg (fun ω => cm11Gam (f ω)) (let ⟨k, hk⟩ := h; ⟨k, dep_comp cm11Gam hk⟩)
      qSub e1 e2)
    (fun _ => qZero)

theorem qMul3_congr {a b : Q} (h : qEq a b) : qEq (qMul (qOfInt 3) a) (qMul (qOfInt 3) b) := by
  unfold qEq at h ⊢; unfold qMul qOfInt; simp only [Int.ofNat_mul, Int.ofNat_one, Int.one_mul]
  calc 3 * a.num * ↑b.den = 3 * (a.num * ↑b.den) := Int.mul_assoc _ _ _
    _ = 3 * (b.num * ↑a.den) := by rw [h]
    _ = 3 * b.num * ↑a.den := (Int.mul_assoc _ _ _).symm

theorem qSub_congr {a a' b b' : Q} (ha : qEq a a') (hb : qEq b b') : qEq (qSub a b) (qSub a' b') := by
  unfold qEq at ha hb ⊢; unfold qSub; simp only [Int.ofNat_mul, Int.sub_mul]
  have t1 : a.num * ↑b.den * (↑a'.den * ↑b'.den) = (a.num * ↑a'.den) * (↑b.den * ↑b'.den) := by
    calc a.num * ↑b.den * (↑a'.den * ↑b'.den)
        = a.num * (↑b.den * ↑a'.den) * ↑b'.den := by simp only [Int.mul_assoc]
      _ = a.num * (↑a'.den * ↑b.den) * ↑b'.den := by rw [Int.mul_comm (↑b.den : Int) ↑a'.den]
      _ = (a.num * ↑a'.den) * (↑b.den * ↑b'.den) := by simp only [Int.mul_assoc]
  have t2 : a'.num * ↑b'.den * (↑a.den * ↑b.den) = (a'.num * ↑a.den) * (↑b.den * ↑b'.den) := by
    calc a'.num * ↑b'.den * (↑a.den * ↑b.den)
        = a'.num * (↑b'.den * ↑a.den) * ↑b.den := by simp only [Int.mul_assoc]
      _ = a'.num * (↑a.den * ↑b'.den) * ↑b.den := by rw [Int.mul_comm (↑b'.den : Int) ↑a.den]
      _ = (a'.num * ↑a.den) * (↑b'.den * ↑b.den) := by simp only [Int.mul_assoc]
      _ = (a'.num * ↑a.den) * (↑b.den * ↑b'.den) := by rw [Int.mul_comm (↑b'.den : Int) ↑b.den]
  have t3 : b.num * ↑a.den * (↑a'.den * ↑b'.den) = (b.num * ↑b'.den) * (↑a.den * ↑a'.den) := by
    calc b.num * ↑a.den * (↑a'.den * ↑b'.den)
        = b.num * (↑a.den * ↑a'.den) * ↑b'.den := by simp only [Int.mul_assoc]
      _ = b.num * (↑b'.den * (↑a.den * ↑a'.den)) := by rw [Int.mul_assoc, Int.mul_comm (↑a.den * ↑a'.den) ↑b'.den]
      _ = (b.num * ↑b'.den) * (↑a.den * ↑a'.den) := (Int.mul_assoc _ _ _).symm
  have t4 : b'.num * ↑a'.den * (↑a.den * ↑b.den) = (b'.num * ↑b.den) * (↑a.den * ↑a'.den) := by
    calc b'.num * ↑a'.den * (↑a.den * ↑b.den)
        = b'.num * (↑a'.den * ↑a.den) * ↑b.den := by simp only [Int.mul_assoc]
      _ = b'.num * (↑a.den * ↑a'.den) * ↑b.den := by rw [Int.mul_comm (↑a'.den : Int) ↑a.den]
      _ = b'.num * (↑b.den * (↑a.den * ↑a'.den)) := by rw [Int.mul_assoc, Int.mul_comm (↑a.den * ↑a'.den) ↑b.den]
      _ = (b'.num * ↑b.den) * (↑a.den * ↑a'.den) := (Int.mul_assoc _ _ _).symm
  rw [t1, t2, t3, t4, ha, hb]

theorem valCM11_1_eq {f : CoinSpace → Option QUnit} {k : Nat} (hk : DependsOn k f) :
    qEq (valCM11_1 f)
        (qAdd (coinAvgFalseQ k (fun ω => cm11Num (f ω)))
              (qMul (qOfInt 3) (coinAvgQ k (fun ω => cm11Gam (f ω))))) := by
  have hact : IsCylAct f := ⟨k, hk⟩
  unfold valCM11_1; rw [dif_pos hact]
  exact qAdd_congr (cylAvgFalse_eq _ (dep_comp cm11Num hk))
    (qMul3_congr (cylAvg_eq_coinAvgQ _ (dep_comp cm11Gam hk)))

theorem valCM11_2_eq {f : CoinSpace → Option QUnit} {k : Nat} (hk : DependsOn k f) :
    qEq (valCM11_2 f)
        (qSub (coinAvgFalseQ k (fun ω => cm11Num (f ω)))
              (coinAvgQ k (fun ω => cm11Gam (f ω)))) := by
  have hact : IsCylAct f := ⟨k, hk⟩
  unfold valCM11_2; rw [dif_pos hact]
  exact qSub_congr (cylAvgFalse_eq _ (dep_comp cm11Num hk))
    (cylAvg_eq_coinAvgQ _ (dep_comp cm11Gam hk))

/--
**Theorem 4C — Countermodel 11 (Solving the Savage + P6 Open Problem Negatively — Machine-Verified!)**:
On the atomless coin-flip space `SW_Coin (Option QUnit)` (`C = ([0, 1] ∩ ℚ) ∪ {γ}`),
the strict-intersection preorder induced by
`U1(f) = E_{P1}[fNum] + 3 · P2({f = γ})` and `U2(f) = E_{P1}[fNum] - P2({f = γ})`
satisfies `P1_Refl, P1_Trans, P2_Universal, Savage_P4, MS_P4star, P5_ThreeConseq, P6_Fineness,
Savage_P7, Savage_P7_Cond, P7_GSW, P3a_WeakMono`,
while violating `P1_ConstComplete`, `Savage_P3b`, AND `Savage_P3b_StrictForm`!
-/
theorem countermodel_Savage_with_P6_drop_Complete_breaks_P3b :
    ∃ (W : SWSpace) (R : W.Pref),
      W.P1_Refl R ∧ W.P1_Trans R ∧ W.P2_Universal R ∧ W.Savage_P4 R ∧ W.MS_P4star R ∧
      W.P5_ThreeConseq R ∧ W.P6_Fineness R ∧ W.Savage_P7 R ∧ W.Savage_P7_Cond R ∧ W.P7_GSW R ∧
      W.P3a_WeakMono R ∧ ¬ W.P1_ConstComplete R ∧ ¬ W.Savage_P3b R ∧ ¬ W.Savage_P3b_StrictForm R := by
  let W := SW_Coin (Option QUnit)
  let R : W.Pref := fun f g =>
    (qEq (valCM11_1 f) (valCM11_1 g) ∧ qEq (valCM11_2 f) (valCM11_2 g)) ∨
    (qLt (valCM11_1 g) (valCM11_1 f) ∧ qLt (valCM11_2 g) (valCM11_2 f))
  have hrefl : W.P1_Refl R := fun f _ => Or.inl ⟨qEq_refl _, qEq_refl _⟩
  have htr : W.P1_Trans R := by
    intro f g h _ _ _ h12 h23
    rcases h12 with ⟨e1, e2⟩ | ⟨l1, l2⟩ <;> rcases h23 with ⟨e3, e4⟩ | ⟨l3, l4⟩
    · exact Or.inl ⟨qEq_trans e1 e3, qEq_trans e2 e4⟩
    · exact Or.inr ⟨qLt_of_lt_of_le l3 (qLe_of_qEq e1.symm), qLt_of_lt_of_le l4 (qLe_of_qEq e2.symm)⟩
    · exact Or.inr ⟨qLt_of_le_of_lt (qLe_of_qEq e3.symm) l1, qLt_of_le_of_lt (qLe_of_qEq e4.symm) l2⟩
    · exact Or.inr ⟨qLt_of_lt_of_le l3 (qLe_of_qLt l1), qLt_of_lt_of_le l4 (qLe_of_qLt l2)⟩
  have hstrict_iff : ∀ f g, W.strict R f g ↔
      qLt (valCM11_1 g) (valCM11_1 f) ∧ qLt (valCM11_2 g) (valCM11_2 f) := by
    intro f g; constructor
    · intro ⟨hfg, hngf⟩
      rcases hfg with ⟨e1, e2⟩ | ⟨l1, l2⟩
      · exact False.elim (hngf (Or.inl ⟨e1.symm, e2.symm⟩))
      · exact ⟨l1, l2⟩
    · intro ⟨l1, l2⟩
      refine ⟨Or.inr ⟨l1, l2⟩, fun hgf => ?_⟩
      rcases hgf with ⟨e1, _⟩ | ⟨l1', _⟩
      · exact (qLt_iff_not_qLe _ _).1 l1 (qLe_of_qEq e1.symm)
      · exact (qLt_iff_not_qLe _ _).1 l1 (qLe_of_qLt l1')
  have hval_some : ∀ x : QUnit, qEq (valCM11_1 (W.constAct (some x))) x.val ∧
                                qEq (valCM11_2 (W.constAct (some x))) x.val := by
    intro x
    have h1 := valCM11_1_eq (f := W.constAct (some x)) (k := 0) (dep_const (some x))
    have h2 := valCM11_2_eq (f := W.constAct (some x)) (k := 0) (dep_const (some x))
    have e1 : qEq (coinAvgFalseQ 0 (fun _ => x.val)) x.val := by unfold coinAvgFalseQ; exact coinAvgQ_const 0 x.val
    have e2 : qEq (coinAvgQ 0 (fun _ => qZero)) qZero := coinAvgQ_const 0 qZero
    have hmul0 : qEq (qMul (qOfInt 3) qZero) qZero := by decide
    have hsub0 : qEq (qSub x.val qZero) x.val := by
      unfold qEq qSub qZero qOfInt; simp only [Int.ofNat_mul, Int.ofNat_one, Int.mul_one, Int.zero_mul, Int.sub_zero]
    exact ⟨qEq_trans h1 (qEq_trans (qAdd_congr e1 (qEq_trans (qMul3_congr e2) hmul0)) (qAdd_zero_right x.val)),
           qEq_trans h2 (qEq_trans (qSub_congr e1 e2) hsub0)⟩
  have hval_none : qEq (valCM11_1 (W.constAct none)) (qOfInt 3) ∧
                   qEq (valCM11_2 (W.constAct none)) (qOfInt (-1)) := by
    have h1 := valCM11_1_eq (f := W.constAct none) (k := 0) (dep_const none)
    have h2 := valCM11_2_eq (f := W.constAct none) (k := 0) (dep_const none)
    have e1 : qEq (coinAvgFalseQ 0 (fun _ => qZero)) qZero := by unfold coinAvgFalseQ; exact coinAvgQ_const 0 qZero
    have e2 : qEq (coinAvgQ 0 (fun _ => qOne)) qOne := coinAvgQ_const 0 qOne
    exact ⟨qEq_trans h1 (qEq_trans (qAdd_congr e1 (qMul3_congr e2)) (by decide)),
           qEq_trans h2 (qEq_trans (qSub_congr e1 e2) (by decide))⟩
  have hcPref_iff : ∀ α β : Option QUnit, W.cPref R α β ↔
      (α = none ∧ β = none) ∨ (∃ x y : QUnit, α = some x ∧ β = some y ∧ qLe y.val x.val) := by
    intro α β; constructor
    · intro h
      cases α with
      | none =>
        cases β with
        | none => exact Or.inl ⟨rfl, rfl⟩
        | some y =>
          rcases h with ⟨_, e2⟩ | ⟨_, l2⟩
          · have h2 := qEq_trans (qEq_symm hval_none.2) (qEq_trans e2 (hval_some y).2)
            have hle := qLe_trans y.property.1 (qLe_of_qEq h2.symm)
            exact absurd hle (by decide)
          · have hlt := qLt_of_le_of_lt (qLe_trans y.property.1 (qLe_of_qEq (hval_some y).2.symm))
              (qLt_of_lt_of_le l2 (qLe_of_qEq hval_none.2))
            exact absurd hlt (by decide)
      | some x =>
        cases β with
        | none =>
          rcases h with ⟨e1, _⟩ | ⟨l1, _⟩
          · have h1 := qEq_trans (qEq_symm (hval_some x).1) (qEq_trans e1 hval_none.1)
            have hle := qLe_trans (qLe_of_qEq h1.symm) x.property.2
            exact absurd hle (by decide)
          · have hlt := qLt_of_le_of_lt (qLe_of_qEq hval_none.1.symm)
              (qLt_of_lt_of_le l1 (qLe_trans (qLe_of_qEq (hval_some x).1) x.property.2))
            exact absurd hlt (by decide)
        | some y =>
          right; refine ⟨x, y, rfl, rfl, ?_⟩
          rcases h with ⟨e1, _⟩ | ⟨l1, _⟩
          · exact qLe_of_qEq (qEq_trans (qEq_symm (hval_some y).1) (qEq_trans e1.symm (hval_some x).1))
          · exact qLe_of_qLt (qLt_of_le_of_lt (qLe_of_qEq (hval_some y).1.symm)
              (qLt_of_lt_of_le l1 (qLe_of_qEq (hval_some x).1)))
    · intro h; rcases h with ⟨rfl, rfl⟩ | ⟨x, y, rfl, rfl, hle⟩
      · exact Or.inl ⟨qEq_refl _, qEq_refl _⟩
      · by_cases heq : qEq y.val x.val
        · exact Or.inl ⟨qEq_trans (hval_some x).1 (qEq_trans heq.symm (hval_some y).1.symm),
                        qEq_trans (hval_some x).2 (qEq_trans heq.symm (hval_some y).2.symm)⟩
        · have hlt : qLt y.val x.val := by unfold qLe at hle; unfold qEq at heq; unfold qLt; omega
          exact Or.inr ⟨qLt_of_le_of_lt (qLe_of_qEq (hval_some y).1) (qLt_of_lt_of_le hlt (qLe_of_qEq (hval_some x).1.symm)),
                        qLt_of_le_of_lt (qLe_of_qEq (hval_some y).2) (qLt_of_lt_of_le hlt (qLe_of_qEq (hval_some x).2.symm))⟩
  have hcStrict_iff : ∀ α β : Option QUnit, W.cStrict R α β ↔
      ∃ x y : QUnit, α = some x ∧ β = some y ∧ qLt y.val x.val := by
    intro α β; constructor
    · intro ⟨h1, h2⟩
      rcases (hcPref_iff α β).1 h1 with ⟨rfl, rfl⟩ | ⟨x, y, rfl, rfl, _⟩
      · exact False.elim (h2 (Or.inl ⟨qEq_refl _, qEq_refl _⟩))
      · refine ⟨x, y, rfl, rfl, ?_⟩
        rw [qLt_iff_not_qLe]; intro hrev
        exact h2 ((hcPref_iff (some y) (some x)).2 (Or.inr ⟨y, x, rfl, rfl, hrev⟩))
    · intro ⟨x, y, hα, hβ, hlt⟩
      subst hα; subst hβ
      refine ⟨(hcPref_iff _ _).2 (Or.inr ⟨x, y, rfl, rfl, qLe_of_qLt hlt⟩), fun hrev => ?_⟩
      rcases (hcPref_iff _ _).1 hrev with ⟨h, _⟩ | ⟨x', y', h1, h2, hle⟩
      · cases h
      · cases h1; cases h2; exact (qLt_iff_not_qLe _ _).1 hlt hle
  have hqAdd4_swap : ∀ a b c d : Q, qEq (qAdd (qAdd a b) (qAdd c d)) (qAdd (qAdd a c) (qAdd b d)) := by
    intro a b c d
    exact qEq_trans (qAdd_assoc a b (qAdd c d))
      (qEq_trans (qAdd_congr (qEq_refl a) (qEq_trans (qEq_symm (qAdd_assoc b c d))
        (qEq_trans (qAdd_congr (qAdd_comm b c) (qEq_refl d)) (qAdd_assoc c b d))))
        (qEq_symm (qAdd_assoc a c (qAdd b d))))
  have hqSub_add_cancel : ∀ u v : Q, qEq (qAdd (qSub u v) v) u := by
    intro u v; unfold qEq qAdd qSub; simp only [Int.ofNat_mul, Int.add_mul, Int.sub_mul]
    have t1 : u.num * ↑v.den * ↑v.den * ↑u.den = u.num * (↑u.den * ↑v.den * ↑v.den) := by
      rw [Int.mul_assoc u.num ↑v.den ↑v.den, Int.mul_assoc u.num (↑v.den * ↑v.den) ↑u.den,
          Int.mul_comm (↑v.den * ↑v.den) ↑u.den, ← Int.mul_assoc ↑u.den ↑v.den ↑v.den]
    have t2 : v.num * ↑u.den * ↑v.den * ↑u.den = v.num * (↑u.den * ↑v.den) * ↑u.den := by
      rw [Int.mul_assoc v.num ↑u.den ↑v.den]
    omega
  have hqSub_add : ∀ a b c d : Q, qEq (qAdd (qSub a b) (qSub c d)) (qSub (qAdd a c) (qAdd b d)) := by
    intro a b c d
    have hL : qEq (qAdd (qAdd (qSub a b) (qSub c d)) (qAdd b d)) (qAdd a c) :=
      qEq_trans (hqAdd4_swap (qSub a b) (qSub c d) b d) (qAdd_congr (hqSub_add_cancel a b) (hqSub_add_cancel c d))
    have hR : qEq (qAdd (qSub (qAdd a c) (qAdd b d)) (qAdd b d)) (qAdd a c) := hqSub_add_cancel (qAdd a c) (qAdd b d)
    have h1 := qAdd_cancel_right.1 (qLe_of_qEq (qEq_trans hL hR.symm))
    have h2 := qAdd_cancel_right.1 (qLe_of_qEq (qEq_trans hR hL.symm))
    unfold qLe at h1 h2; unfold qEq; omega
  have hqMul3_add : ∀ b d : Q, qEq (qAdd (qMul (qOfInt 3) b) (qMul (qOfInt 3) d)) (qMul (qOfInt 3) (qAdd b d)) := by
    intro b d; unfold qEq qAdd qMul qOfInt; simp only [Int.ofNat_mul, Int.ofNat_one, Int.one_mul, Int.add_mul, Int.mul_add]
    have t1 : 3 * b.num * ↑d.den * (↑b.den * ↑d.den) = 3 * (b.num * ↑d.den) * (↑b.den * ↑d.den) := by simp only [Int.mul_assoc]
    have t2 : 3 * d.num * ↑b.den * (↑b.den * ↑d.den) = 3 * (d.num * ↑b.den) * (↑b.den * ↑d.den) := by simp only [Int.mul_assoc]
    rw [t1, t2]
  have hsplice_sum : ∀ A f g h h', W.isEvent A → W.isAct f → W.isAct g → W.isAct h → W.isAct h' →
      qEq (qAdd (valCM11_1 (W.splice f A h)) (valCM11_1 (W.splice g A h')))
          (qAdd (valCM11_1 (W.splice g A h)) (valCM11_1 (W.splice f A h'))) ∧
      qEq (qAdd (valCM11_2 (W.splice f A h)) (valCM11_2 (W.splice g A h')))
          (qAdd (valCM11_2 (W.splice g A h)) (valCM11_2 (W.splice f A h'))) := by
    intro A f g h h' ⟨kA, hkA⟩ ⟨kf, hkf⟩ ⟨kg, hkg⟩ ⟨kh, hkh⟩ ⟨kh', hkh'⟩
    let k := Nat.max (Nat.max kA kf) (Nat.max kg (Nat.max kh kh'))
    have dA : DependsOn k A := dep_mono hkA (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
    have df : DependsOn k f := dep_mono hkf (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
    have dg : DependsOn k g := dep_mono hkg (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
    have dh : DependsOn k h := dep_mono hkh (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) (Nat.le_max_right _ _))
    have dh' : DependsOn k h' := dep_mono hkh' (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) (Nat.le_max_right _ _))
    have d1 : DependsOn k (W.splice f A h) := dep_mono (dep_splice df dh dA) (Nat.max_le.2 ⟨Nat.le_refl _, Nat.max_le.2 ⟨Nat.le_refl _, Nat.le_refl _⟩⟩)
    have d2 : DependsOn k (W.splice g A h) := dep_mono (dep_splice dg dh dA) (Nat.max_le.2 ⟨Nat.le_refl _, Nat.max_le.2 ⟨Nat.le_refl _, Nat.le_refl _⟩⟩)
    have d3 : DependsOn k (W.splice f A h') := dep_mono (dep_splice df dh' dA) (Nat.max_le.2 ⟨Nat.le_refl _, Nat.max_le.2 ⟨Nat.le_refl _, Nat.le_refl _⟩⟩)
    have d4 : DependsOn k (W.splice g A h') := dep_mono (dep_splice dg dh' dA) (Nat.max_le.2 ⟨Nat.le_refl _, Nat.max_le.2 ⟨Nat.le_refl _, Nat.le_refl _⟩⟩)
    have hpt_fn : ∀ (φ : Option QUnit → Q) (ω : CoinSpace),
        qEq (qAdd (φ (W.splice f A h ω)) (φ (W.splice g A h' ω)))
            (qAdd (φ (W.splice g A h ω)) (φ (W.splice f A h' ω))) := by
      intro φ ω; by_cases ha : A ω
      · rw [W.splice_pos _ _ _ ha, W.splice_pos _ _ _ ha, W.splice_pos _ _ _ ha, W.splice_pos _ _ _ ha]; exact qAdd_comm _ _
      · rw [W.splice_neg _ _ _ ha, W.splice_neg _ _ _ ha, W.splice_neg _ _ _ ha, W.splice_neg _ _ _ ha]; exact qEq_refl _
    have havg_eq : ∀ (φ : Option QUnit → Q) (shift : CoinSpace → CoinSpace),
        qEq (qAdd (coinAvgQ k (fun ω => φ (W.splice f A h (shift ω))))
                  (coinAvgQ k (fun ω => φ (W.splice g A h' (shift ω)))))
            (qAdd (coinAvgQ k (fun ω => φ (W.splice g A h (shift ω))))
                  (coinAvgQ k (fun ω => φ (W.splice f A h' (shift ω))))) := by
      intro φ shift
      have hL := coinAvgQ_add (k := k) (fun ω => φ (W.splice f A h (shift ω))) (fun ω => φ (W.splice g A h' (shift ω)))
      have hR := coinAvgQ_add (k := k) (fun ω => φ (W.splice g A h (shift ω))) (fun ω => φ (W.splice f A h' (shift ω)))
      have hm1 := coinAvgQ_mono (k := k) (fun ω => qLe_of_qEq (hpt_fn φ (shift ω)))
      have hm2 := coinAvgQ_mono (k := k) (fun ω => qLe_of_qEq (hpt_fn φ (shift ω)).symm)
      have heqM : qEq (coinAvgQ k (fun ω => qAdd (φ (W.splice f A h (shift ω))) (φ (W.splice g A h' (shift ω)))))
                      (coinAvgQ k (fun ω => qAdd (φ (W.splice g A h (shift ω))) (φ (W.splice f A h' (shift ω))))) := by
        unfold qLe at hm1 hm2; unfold qEq; omega
      exact qEq_trans (qEq_symm hL) (qEq_trans heqM hR)
    have hE1 := havg_eq cm11Num (consBit false)
    have hE2 := havg_eq cm11Gam id
    constructor
    · exact qEq_trans (qAdd_congr (valCM11_1_eq d1) (valCM11_1_eq d4))
        (qEq_trans (hqAdd4_swap _ _ _ _)
          (qEq_trans (qAdd_congr hE1 (qEq_trans (hqMul3_add _ _) (qEq_trans (qMul3_congr hE2) (qEq_symm (hqMul3_add _ _)))))
            (qEq_trans (qEq_symm (hqAdd4_swap _ _ _ _)) (qAdd_congr (valCM11_1_eq d2).symm (valCM11_1_eq d3).symm))))
    · exact qEq_trans (qAdd_congr (valCM11_2_eq d1) (valCM11_2_eq d4))
        (qEq_trans (hqSub_add _ _ _ _)
          (qEq_trans (qSub_congr hE1 hE2)
            (qEq_trans (qEq_symm (hqSub_add _ _ _ _)) (qAdd_congr (valCM11_2_eq d2).symm (valCM11_2_eq d3).symm))))
  have hcancel_eq_lt : ∀ {a b c d : Q}, qEq (qAdd a d) (qAdd b c) →
      (qEq a b ↔ qEq c d) ∧ (qLt b a ↔ qLt d c) := by
    intro a b c d hsum
    have hle_iff : qLe b a ↔ qLe d c := by
      constructor
      · intro hle
        have t1 : qLe (qAdd d a) (qAdd c a) :=
          qLe_trans (qLe_of_qEq (qAdd_comm d a)) (qLe_trans (qLe_of_qEq hsum)
            (qLe_trans (qAdd_mono hle (qLe_refl c)) (qLe_of_qEq (qAdd_comm a c))))
        exact qAdd_cancel_right.1 t1
      · intro hle
        have t1 : qLe (qAdd b c) (qAdd a c) :=
          qLe_trans (qLe_of_qEq hsum.symm) (qAdd_mono (qLe_refl a) hle)
        exact qAdd_cancel_right.1 t1
    have hge_iff : qLe a b ↔ qLe c d := by
      constructor
      · intro hle
        have t2 : qLe (qAdd c a) (qAdd d a) :=
          qLe_trans (qLe_of_qEq (qAdd_comm c a)) (qLe_trans (qAdd_mono hle (qLe_refl c))
            (qLe_trans (qLe_of_qEq hsum.symm) (qLe_of_qEq (qAdd_comm a d))))
        exact qAdd_cancel_right.1 t2
      · intro hle
        have t1 : qLe (qAdd a c) (qAdd b c) :=
          qLe_trans (qAdd_mono (qLe_refl a) hle) (qLe_of_qEq hsum)
        exact qAdd_cancel_right.1 t1
    constructor
    · constructor
      · intro hab
        have h1 := hle_iff.1 (qLe_of_qEq hab.symm); have h2 := hge_iff.1 (qLe_of_qEq hab)
        unfold qLe at h1 h2; unfold qEq; omega
      · intro hcd
        have h1 := hle_iff.2 (qLe_of_qEq hcd.symm); have h2 := hge_iff.2 (qLe_of_qEq hcd)
        unfold qLe at h1 h2; unfold qEq; omega
    · rw [qLt_iff_not_qLe, qLt_iff_not_qLe]; exact not_congr hge_iff
  have h2 : W.P2_Universal R := by
    intro A f g h h' hA hf hg hh hh'
    have hs := hsplice_sum A f g h h' hA hf hg hh hh'
    have c1 := hcancel_eq_lt hs.1
    have c2 := hcancel_eq_lt hs.2
    exact or_congr (and_congr c1.1 c2.1) (and_congr c1.2 c2.2)
  have h4s : W.MS_P4star R := by
    intro A B g h ah al bh bl hA hB hdisj hg hh hah hbh hpre
    rcases (hcStrict_iff ah al).1 hah with ⟨xa, ya, rfl, rfl, hltA⟩
    rcases (hcStrict_iff bh bl).1 hbh with ⟨xb, yb, rfl, rfl, hltB⟩
    rcases hA with ⟨kA, hkA⟩; rcases hB with ⟨kB, hkB⟩; rcases hg with ⟨kg, hkg⟩; rcases hh with ⟨kh, hkh⟩
    let k := Nat.max (Nat.max kA kB) (Nat.max kg kh)
    have dA : DependsOn k A := dep_mono hkA (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
    have dB : DependsOn k B := dep_mono hkB (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
    have dg : DependsOn k g := dep_mono hkg (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
    have dh : DependsOn k h := dep_mono hkh (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
    have hbet_iff : ∀ (x y : QUnit) (bg : CoinSpace → Option QUnit), DependsOn k bg → qLt y.val x.val →
        let L := W.splice (W.constAct (some x)) A (W.splice (W.constAct (some y)) B bg)
        let M := W.splice (W.constAct (some y)) A (W.splice (W.constAct (some x)) B bg)
        R L M ↔ qLe (coinAvgFalseQ k (indQ B)) (coinAvgFalseQ k (indQ A)) := by
      intro x y bg dbg hxy L M
      have dL : DependsOn k L := dep_mono (dep_splice (dep_const _) (dep_mono (dep_splice (dep_const _) dbg dB)
        (Nat.max_le.2 ⟨Nat.zero_le _, Nat.max_le.2 ⟨Nat.le_refl _, Nat.le_refl _⟩⟩)) dA)
        (Nat.max_le.2 ⟨Nat.zero_le _, Nat.max_le.2 ⟨Nat.le_refl _, Nat.le_refl _⟩⟩)
      have dM : DependsOn k M := dep_mono (dep_splice (dep_const _) (dep_mono (dep_splice (dep_const _) dbg dB)
        (Nat.max_le.2 ⟨Nat.zero_le _, Nat.max_le.2 ⟨Nat.le_refl _, Nat.le_refl _⟩⟩)) dA)
        (Nat.max_le.2 ⟨Nat.zero_le _, Nat.max_le.2 ⟨Nat.le_refl _, Nat.le_refl _⟩⟩)
      have hgam_eq : (fun ω => cm11Gam (L ω)) = (fun ω => cm11Gam (M ω)) := by
        funext ω; dsimp only [L, M]
        by_cases ha : A ω
        · rw [W.splice_pos _ _ _ ha, W.splice_pos _ _ _ ha]; rfl
        · rw [W.splice_neg _ _ _ ha, W.splice_neg _ _ _ ha]
          by_cases hb : B ω
          · rw [W.splice_pos _ _ _ hb, W.splice_pos _ _ _ hb]; rfl
          · rw [W.splice_neg _ _ _ hb, W.splice_neg _ _ _ hb]
      let dx := qSub x.val y.val
      have hdx_pos : qLt qZero dx := by
        unfold qLt at hxy ⊢; dsimp only [dx]; unfold qSub qZero qOfInt
        simp only [Int.ofNat_mul, Int.ofNat_one, Int.mul_one, Int.zero_mul]; omega
      have hpt_num : ∀ ω, qEq (qAdd (cm11Num (L ω)) (qMul dx (indQ B ω)))
                              (qAdd (cm11Num (M ω)) (qMul dx (indQ A ω))) := by
        have hmul0 : qEq (qMul dx qZero) qZero := by unfold qEq qMul qZero qOfInt; simp only [Int.mul_zero, Int.zero_mul]
        have hmul1 : qEq (qMul dx qOne) dx := by unfold qEq qMul qOne qOfInt; simp only [Int.ofNat_mul, Int.ofNat_one, Int.mul_one]
        have hxy_eq : qEq (qAdd x.val (qMul dx qZero)) (qAdd y.val (qMul dx qOne)) :=
          qEq_trans (qAdd_congr (qEq_refl x.val) hmul0)
            (qEq_trans (qAdd_zero_right x.val)
              (qEq_trans (qEq_symm (qEq_trans (qAdd_comm y.val dx) (hqSub_add_cancel x.val y.val)))
                (qAdd_congr (qEq_refl y.val) hmul1.symm)))
        intro ω; dsimp only [L, M]
        by_cases ha : A ω
        · have hnb : ¬ B ω := fun hb => hdisj ω ⟨ha, hb⟩
          rw [W.splice_pos _ _ _ ha, W.splice_pos _ _ _ ha]; unfold indQ; rw [if_neg hnb, if_pos ha]
          exact hxy_eq
        · rw [W.splice_neg _ _ _ ha, W.splice_neg _ _ _ ha]
          by_cases hb : B ω
          · rw [W.splice_pos _ _ _ hb, W.splice_pos _ _ _ hb]; unfold indQ; rw [if_pos hb, if_neg ha]
            exact hxy_eq.symm
          · rw [W.splice_neg _ _ _ hb, W.splice_neg _ _ _ hb]; unfold indQ; rw [if_neg hb, if_neg ha]; exact qEq_refl _
      have hmul_avg : ∀ (c : Q) (F : CoinSpace → Q),
          qEq (coinAvgQ k (fun ω => qMul c (F ω))) (qMul c (coinAvgQ k F)) := by
        intro c F; unfold coinAvgQ coinSumQ
        have hlist : ∀ (l : List CoinSpace), qEq (listSumQ (l.map (fun ω => qMul c (F ω)))) (qMul c (listSumQ (l.map F))) := by
          intro l; induction l with
          | nil => simp only [List.map_nil, listSumQ]; unfold qEq qMul qZero qOfInt; simp only [Int.mul_zero, Int.zero_mul]
          | cons a tl ih =>
            simp only [List.map_cons, listSumQ]
            have hdist : ∀ u v : Q, qEq (qAdd (qMul c u) (qMul c v)) (qMul c (qAdd u v)) := by
              intro u v; unfold qEq qAdd qMul; simp only [Int.ofNat_mul, Int.add_mul, Int.mul_add]
              have e1 : c.num * u.num * (↑c.den * ↑v.den) * (↑c.den * (↑u.den * ↑v.den)) =
                        c.num * (u.num * ↑v.den) * (↑c.den * ↑u.den * (↑c.den * ↑v.den)) := by
                calc c.num * u.num * (↑c.den * ↑v.den) * (↑c.den * (↑u.den * ↑v.den))
                    = c.num * u.num * ↑c.den * ↑v.den * ↑c.den * ↑u.den * ↑v.den := by simp only [Int.mul_assoc]
                  _ = c.num * u.num * ↑v.den * ↑c.den * ↑c.den * ↑u.den * ↑v.den := by
                      rw [Int.mul_assoc (c.num * u.num) ↑c.den ↑v.den, Int.mul_comm (↑c.den : Int) ↑v.den, ← Int.mul_assoc (c.num * u.num)]
                  _ = c.num * u.num * ↑v.den * ↑c.den * ↑u.den * ↑c.den * ↑v.den := by
                      rw [Int.mul_assoc (c.num * u.num * ↑v.den * ↑c.den) ↑c.den ↑u.den, Int.mul_comm (↑c.den : Int) ↑u.den, ← Int.mul_assoc (c.num * u.num * ↑v.den * ↑c.den)]
                  _ = c.num * (u.num * ↑v.den) * (↑c.den * ↑u.den * (↑c.den * ↑v.den)) := by simp only [Int.mul_assoc]
              have e2 : c.num * v.num * (↑c.den * ↑u.den) * (↑c.den * (↑u.den * ↑v.den)) =
                        c.num * (v.num * ↑u.den) * (↑c.den * ↑u.den * (↑c.den * ↑v.den)) := by
                calc c.num * v.num * (↑c.den * ↑u.den) * (↑c.den * (↑u.den * ↑v.den))
                    = c.num * v.num * ↑c.den * ↑u.den * ↑c.den * ↑u.den * ↑v.den := by simp only [Int.mul_assoc]
                  _ = c.num * v.num * ↑u.den * ↑c.den * ↑c.den * ↑u.den * ↑v.den := by
                      rw [Int.mul_assoc (c.num * v.num) ↑c.den ↑u.den, Int.mul_comm (↑c.den : Int) ↑u.den, ← Int.mul_assoc (c.num * v.num)]
                  _ = c.num * v.num * ↑u.den * ↑c.den * ↑u.den * ↑c.den * ↑v.den := by
                      rw [Int.mul_assoc (c.num * v.num * ↑u.den * ↑c.den) ↑c.den ↑u.den, Int.mul_comm (↑c.den : Int) ↑u.den, ← Int.mul_assoc (c.num * v.num * ↑u.den * ↑c.den)]
                  _ = c.num * (v.num * ↑u.den) * (↑c.den * ↑u.den * (↑c.den * ↑v.den)) := by simp only [Int.mul_assoc]
              rw [e1, e2]
            exact qEq_trans (qAdd_congr (qEq_refl _) ih) (hdist _ _)
        exact qEq_trans ((qDivPow2_eq_iff k).2 (hlist (allPrefixes k)))
          (by unfold qEq qDivPow2 qMul; simp only [Int.ofNat_mul, Int.mul_assoc])
      have havg_num : qEq (qAdd (coinAvgFalseQ k (fun ω => cm11Num (L ω))) (qMul dx (coinAvgFalseQ k (indQ B))))
                          (qAdd (coinAvgFalseQ k (fun ω => cm11Num (M ω))) (qMul dx (coinAvgFalseQ k (indQ A)))) := by
        have hL := coinAvgQ_add (k := k) (fun ω => cm11Num (L (consBit false ω))) (fun ω => qMul dx (indQ B (consBit false ω)))
        have hR := coinAvgQ_add (k := k) (fun ω => cm11Num (M (consBit false ω))) (fun ω => qMul dx (indQ A (consBit false ω)))
        have hm1 := coinAvgQ_mono (k := k) (fun ω => qLe_of_qEq (hpt_num (consBit false ω)))
        have hm2 := coinAvgQ_mono (k := k) (fun ω => qLe_of_qEq (hpt_num (consBit false ω)).symm)
        have heqM : qEq (coinAvgQ k (fun ω => qAdd (cm11Num (L (consBit false ω))) (qMul dx (indQ B (consBit false ω)))))
                        (coinAvgQ k (fun ω => qAdd (cm11Num (M (consBit false ω))) (qMul dx (indQ A (consBit false ω))))) := by
          unfold qLe at hm1 hm2; unfold qEq; omega
        exact qEq_trans (qAdd_congr (qEq_refl _) (qEq_symm (hmul_avg dx _)))
          (qEq_trans (qEq_symm hL) (qEq_trans heqM (qEq_trans hR (qAdd_congr (qEq_refl _) (hmul_avg dx _)))))
      have hnum_ord : (qEq (coinAvgFalseQ k (fun ω => cm11Num (L ω))) (coinAvgFalseQ k (fun ω => cm11Num (M ω))) ↔
                       qEq (coinAvgFalseQ k (indQ A)) (coinAvgFalseQ k (indQ B))) ∧
                      (qLt (coinAvgFalseQ k (fun ω => cm11Num (M ω))) (coinAvgFalseQ k (fun ω => cm11Num (L ω))) ↔
                       qLt (coinAvgFalseQ k (indQ B)) (coinAvgFalseQ k (indQ A))) := by
        have hc := hcancel_eq_lt havg_num
        have hmul_pos_le : ∀ p q : Q, qLe (qMul dx p) (qMul dx q) ↔ qLe p q := by
          intro p q; unfold qLe qMul; simp only [Int.ofNat_mul]
          have hdxn : (0 : Int) < dx.num := by unfold qLt qZero qOfInt at hdx_pos; simp only [Int.zero_mul, Int.ofNat_one, Int.mul_one] at hdx_pos; omega
          have hdxd := qDen_pos_int dx
          have hpos : (0 : Int) < dx.num * ↑dx.den := Int.mul_pos hdxn hdxd
          have e1 : dx.num * p.num * (↑dx.den * ↑q.den) = (p.num * ↑q.den) * (dx.num * ↑dx.den) := by
            calc dx.num * p.num * (↑dx.den * ↑q.den)
                = dx.num * (p.num * ↑dx.den) * ↑q.den := by simp only [Int.mul_assoc]
              _ = dx.num * (↑dx.den * p.num) * ↑q.den := by rw [Int.mul_comm p.num ↑dx.den]
              _ = (dx.num * ↑dx.den) * (p.num * ↑q.den) := by simp only [Int.mul_assoc]
              _ = (p.num * ↑q.den) * (dx.num * ↑dx.den) := Int.mul_comm _ _
          have e2 : dx.num * q.num * (↑dx.den * ↑p.den) = (q.num * ↑p.den) * (dx.num * ↑dx.den) := by
            calc dx.num * q.num * (↑dx.den * ↑p.den)
                = dx.num * (q.num * ↑dx.den) * ↑p.den := by simp only [Int.mul_assoc]
              _ = dx.num * (↑dx.den * q.num) * ↑p.den := by rw [Int.mul_comm q.num ↑dx.den]
              _ = (dx.num * ↑dx.den) * (q.num * ↑p.den) := by simp only [Int.mul_assoc]
              _ = (q.num * ↑p.den) * (dx.num * ↑dx.den) := Int.mul_comm _ _
          rw [e1, e2]
          exact ⟨fun h => int_mul_le_of_pos hpos h, fun h => Int.mul_le_mul_of_nonneg_right h (by omega)⟩
        have hmul_eq : ∀ p q : Q, qEq (qMul dx p) (qMul dx q) ↔ qEq p q := fun p q => by
          constructor <;> intro h
          · have l1 := (hmul_pos_le p q).1 (qLe_of_qEq h); have l2 := (hmul_pos_le q p).1 (qLe_of_qEq h.symm)
            unfold qLe at l1 l2; unfold qEq; omega
          · have l1 := (hmul_pos_le p q).2 (qLe_of_qEq h); have l2 := (hmul_pos_le q p).2 (qLe_of_qEq h.symm)
            unfold qLe at l1 l2; unfold qEq; omega
        have hmul_lt : ∀ p q : Q, qLt (qMul dx p) (qMul dx q) ↔ qLt p q := fun p q => by
          rw [qLt_iff_not_qLe, qLt_iff_not_qLe, hmul_pos_le]
        exact ⟨hc.1.trans (hmul_eq _ _), hc.2.trans (hmul_lt _ _)⟩
      have hU1_ord : (qEq (valCM11_1 L) (valCM11_1 M) ↔ qEq (coinAvgFalseQ k (fun ω => cm11Num (L ω))) (coinAvgFalseQ k (fun ω => cm11Num (M ω)))) ∧
                     (qLt (valCM11_1 M) (valCM11_1 L) ↔ qLt (coinAvgFalseQ k (fun ω => cm11Num (M ω))) (coinAvgFalseQ k (fun ω => cm11Num (L ω)))) := by
        have h1L : qEq (valCM11_1 L) (qAdd (coinAvgFalseQ k (fun ω => cm11Num (L ω))) (qMul (qOfInt 3) (coinAvgQ k (fun ω => cm11Gam (M ω))))) := by
          have h0 := valCM11_1_eq dL
          have hcg : coinAvgQ k (fun ω => cm11Gam (L ω)) = coinAvgQ k (fun ω => cm11Gam (M ω)) := congrArg (coinAvgQ k) hgam_eq
          rw [hcg] at h0; exact h0
        have h1M := valCM11_1_eq dM
        have hsum : qEq (qAdd (valCM11_1 L) (coinAvgFalseQ k (fun ω => cm11Num (M ω))))
                        (qAdd (valCM11_1 M) (coinAvgFalseQ k (fun ω => cm11Num (L ω)))) := by
          have s1 := qAdd_congr h1L (qEq_refl (coinAvgFalseQ k (fun ω => cm11Num (M ω))))
          have s2 := qAdd_congr h1M (qEq_refl (coinAvgFalseQ k (fun ω => cm11Num (L ω))))
          have sw : ∀ a b c : Q, qEq (qAdd (qAdd a c) b) (qAdd (qAdd b c) a) := fun a b c =>
            qEq_trans (qAdd_assoc a c b) (qEq_trans (qAdd_congr (qEq_refl a) (qAdd_comm c b))
              (qEq_trans (qEq_symm (qAdd_assoc a b c)) (qEq_trans (qAdd_congr (qAdd_comm a b) (qEq_refl c))
                (qEq_trans (qAdd_assoc b a c) (qEq_trans (qAdd_congr (qEq_refl b) (qAdd_comm a c)) (qEq_symm (qAdd_assoc b c a)))))))
          exact qEq_trans s1 (qEq_trans (sw _ _ _) s2.symm)
        have hc := hcancel_eq_lt hsum
        exact hc
      have hU2_ord : (qEq (valCM11_2 L) (valCM11_2 M) ↔ qEq (coinAvgFalseQ k (fun ω => cm11Num (L ω))) (coinAvgFalseQ k (fun ω => cm11Num (M ω)))) ∧
                     (qLt (valCM11_2 M) (valCM11_2 L) ↔ qLt (coinAvgFalseQ k (fun ω => cm11Num (M ω))) (coinAvgFalseQ k (fun ω => cm11Num (L ω)))) := by
        have h2L : qEq (valCM11_2 L) (qSub (coinAvgFalseQ k (fun ω => cm11Num (L ω))) (coinAvgQ k (fun ω => cm11Gam (M ω)))) := by
          have h0 := valCM11_2_eq dL
          have hcg : coinAvgQ k (fun ω => cm11Gam (L ω)) = coinAvgQ k (fun ω => cm11Gam (M ω)) := congrArg (coinAvgQ k) hgam_eq
          rw [hcg] at h0; exact h0
        have h2M := valCM11_2_eq dM
        have hle_sub : ∀ a b c : Q, qLe (qSub a c) (qSub b c) ↔ qLe a b := by
          intro a b c; unfold qLe qSub; simp only [Int.ofNat_mul, Int.sub_mul]
          have hdc := qDen_pos_int c; have hpos : (0 : Int) < ↑c.den * ↑c.den := Int.mul_pos hdc hdc
          have e1 : a.num * ↑c.den * (↑b.den * ↑c.den) = (a.num * ↑b.den) * (↑c.den * ↑c.den) := by
            calc a.num * ↑c.den * (↑b.den * ↑c.den)
                = a.num * (↑c.den * ↑b.den) * ↑c.den := by simp only [Int.mul_assoc]
              _ = a.num * (↑b.den * ↑c.den) * ↑c.den := by rw [Int.mul_comm (↑c.den : Int) ↑b.den]
              _ = (a.num * ↑b.den) * (↑c.den * ↑c.den) := by simp only [Int.mul_assoc]
          have e2 : b.num * ↑c.den * (↑a.den * ↑c.den) = (b.num * ↑a.den) * (↑c.den * ↑c.den) := by
            calc b.num * ↑c.den * (↑a.den * ↑c.den)
                = b.num * (↑c.den * ↑a.den) * ↑c.den := by simp only [Int.mul_assoc]
              _ = b.num * (↑a.den * ↑c.den) * ↑c.den := by rw [Int.mul_comm (↑c.den : Int) ↑a.den]
              _ = (b.num * ↑a.den) * (↑c.den * ↑c.den) := by simp only [Int.mul_assoc]
          have e3 : c.num * ↑a.den * (↑b.den * ↑c.den) = c.num * ↑b.den * (↑a.den * ↑c.den) := by
            calc c.num * ↑a.den * (↑b.den * ↑c.den)
                = c.num * (↑a.den * ↑b.den) * ↑c.den := by simp only [Int.mul_assoc]
              _ = c.num * (↑b.den * ↑a.den) * ↑c.den := by rw [Int.mul_comm (↑a.den : Int) ↑b.den]
              _ = c.num * ↑b.den * (↑a.den * ↑c.den) := by simp only [Int.mul_assoc]
          rw [e1, e2, e3]
          exact ⟨fun h => int_mul_le_of_pos hpos (by omega), fun h => by have := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hpos); omega⟩
        constructor
        · constructor <;> intro h
          · have l1 := (hle_sub _ _ _).1 ((qLe_congr h2L h2M).1 (qLe_of_qEq h))
            have l2 := (hle_sub _ _ _).1 ((qLe_congr h2M h2L).1 (qLe_of_qEq h.symm))
            unfold qLe at l1 l2; unfold qEq; omega
          · exact qEq_trans h2L (qEq_trans (qSub_congr h (qEq_refl _)) h2M.symm)
        · rw [qLt_iff_not_qLe, qLt_iff_not_qLe, qLe_congr h2L h2M, hle_sub]
      change (qEq (valCM11_1 L) (valCM11_1 M) ∧ qEq (valCM11_2 L) (valCM11_2 M)) ∨
             (qLt (valCM11_1 M) (valCM11_1 L) ∧ qLt (valCM11_2 M) (valCM11_2 L)) ↔ _
      rw [hU1_ord.1, hU2_ord.1, hU1_ord.2, hU2_ord.2, hnum_ord.1, hnum_ord.2]
      constructor
      · intro h; rcases h with ⟨heq, _⟩ | ⟨hlt, _⟩
        · exact qLe_of_qEq heq.symm
        · exact qLe_of_qLt hlt
      · intro hle
        by_cases heq : qEq (coinAvgFalseQ k (indQ A)) (coinAvgFalseQ k (indQ B))
        · exact Or.inl ⟨heq, heq⟩
        · have hlt : qLt (coinAvgFalseQ k (indQ B)) (coinAvgFalseQ k (indQ A)) := by
            unfold qLe at hle; unfold qEq at heq; unfold qLt; omega
          exact Or.inr ⟨hlt, hlt⟩
    exact (hbet_iff xb yb h dh hltB).2 ((hbet_iff xa ya g dg hltA).1 hpre)
  have h4 : W.Savage_P4 R := by
    intro A B α β α' β' hA hB hαβ hαβ' hpre
    let A' : CoinSpace → Prop := fun ω => A ω ∧ ¬ B ω
    let B' : CoinSpace → Prop := fun ω => B ω ∧ ¬ A ω
    have hA' : W.isEvent A' := W.ev_inter A _ hA (W.ev_compl B hB)
    have hB' : W.isEvent B' := W.ev_inter B _ hB (W.ev_compl A hA)
    let bg1 := W.splice (W.constAct α) (fun ω => A ω ∧ B ω) (W.constAct β)
    let bg2 := W.splice (W.constAct α') (fun ω => A ω ∧ B ω) (W.constAct β')
    have hbg1 : W.isAct bg1 := W.isAct_splice (W.const_act α) (W.const_act β) (W.ev_inter A B hA hB)
    have hbg2 : W.isAct bg2 := W.isAct_splice (W.const_act α') (W.const_act β') (W.ev_inter A B hA hB)
    have e1 : W.splice (W.constAct α) A (W.constAct β) =
              W.splice (W.constAct α) A' (W.splice (W.constAct β) B' bg1) := by
      funext ω; dsimp only [A', B', bg1]; by_cases ha : A ω <;> by_cases hb : B ω
      · rw [W.splice_pos _ _ _ ha, W.splice_neg _ _ _ (fun h => h.2 hb), W.splice_neg _ _ _ (fun h => h.2 ha), W.splice_pos _ _ _ ⟨ha, hb⟩]
      · rw [W.splice_pos _ _ _ ha, W.splice_pos _ _ _ ⟨ha, hb⟩]
      · rw [W.splice_neg _ _ _ ha, W.splice_neg _ _ _ (fun h => ha h.1), W.splice_pos _ _ _ ⟨hb, ha⟩]
      · rw [W.splice_neg _ _ _ ha, W.splice_neg _ _ _ (fun h => ha h.1), W.splice_neg _ _ _ (fun h => hb h.1), W.splice_neg _ _ _ (fun h => ha h.1)]
    have e2 : W.splice (W.constAct α) B (W.constAct β) =
              W.splice (W.constAct β) A' (W.splice (W.constAct α) B' bg1) := by
      funext ω; dsimp only [A', B', bg1]; by_cases ha : A ω <;> by_cases hb : B ω
      · rw [W.splice_pos _ _ _ hb, W.splice_neg _ _ _ (fun h => h.2 hb), W.splice_neg _ _ _ (fun h => h.2 ha), W.splice_pos _ _ _ ⟨ha, hb⟩]
      · rw [W.splice_neg _ _ _ hb, W.splice_pos _ _ _ ⟨ha, hb⟩]
      · rw [W.splice_pos _ _ _ hb, W.splice_neg _ _ _ (fun h => ha h.1), W.splice_pos _ _ _ ⟨hb, ha⟩]
      · rw [W.splice_neg _ _ _ hb, W.splice_neg _ _ _ (fun h => ha h.1), W.splice_neg _ _ _ (fun h => hb h.1), W.splice_neg _ _ _ (fun h => ha h.1)]
    have e3 : W.splice (W.constAct α') A (W.constAct β') =
              W.splice (W.constAct α') A' (W.splice (W.constAct β') B' bg2) := by
      funext ω; dsimp only [A', B', bg2]; by_cases ha : A ω <;> by_cases hb : B ω
      · rw [W.splice_pos _ _ _ ha, W.splice_neg _ _ _ (fun h => h.2 hb), W.splice_neg _ _ _ (fun h => h.2 ha), W.splice_pos _ _ _ ⟨ha, hb⟩]
      · rw [W.splice_pos _ _ _ ha, W.splice_pos _ _ _ ⟨ha, hb⟩]
      · rw [W.splice_neg _ _ _ ha, W.splice_neg _ _ _ (fun h => ha h.1), W.splice_pos _ _ _ ⟨hb, ha⟩]
      · rw [W.splice_neg _ _ _ ha, W.splice_neg _ _ _ (fun h => ha h.1), W.splice_neg _ _ _ (fun h => hb h.1), W.splice_neg _ _ _ (fun h => ha h.1)]
    have e4 : W.splice (W.constAct α') B (W.constAct β') =
              W.splice (W.constAct β') A' (W.splice (W.constAct α') B' bg2) := by
      funext ω; dsimp only [A', B', bg2]; by_cases ha : A ω <;> by_cases hb : B ω
      · rw [W.splice_pos _ _ _ hb, W.splice_neg _ _ _ (fun h => h.2 hb), W.splice_neg _ _ _ (fun h => h.2 ha), W.splice_pos _ _ _ ⟨ha, hb⟩]
      · rw [W.splice_neg _ _ _ hb, W.splice_pos _ _ _ ⟨ha, hb⟩]
      · rw [W.splice_pos _ _ _ hb, W.splice_neg _ _ _ (fun h => ha h.1), W.splice_pos _ _ _ ⟨hb, ha⟩]
      · rw [W.splice_neg _ _ _ hb, W.splice_neg _ _ _ (fun h => ha h.1), W.splice_neg _ _ _ (fun h => hb h.1), W.splice_neg _ _ _ (fun h => ha h.1)]
    rw [e3, e4]; rw [e1, e2] at hpre
    exact h4s A' B' bg1 bg2 α β α' β' hA' hB' (fun _ h => h.1.2 h.2.1) hbg1 hbg2 hαβ hαβ' hpre
  have h53 : W.P5_ThreeConseq R :=
    ⟨some quOne, some quHalf, some quZero,
     (hcStrict_iff _ _).2 ⟨quOne, quHalf, rfl, rfl, by decide⟩,
     (hcStrict_iff _ _).2 ⟨quHalf, quZero, rfl, rfl, by decide⟩⟩
  have h6 : W.P6_Fineness R := by
    have hex_5 : ∀ x y : Q, qLt x y → ∃ m : Nat, qLt (qAdd x (qMul (qOfInt 5) (qInvPow2 m))) y := by
      intro x y hxy
      have hgap : qLt qZero (qDivPow2 (qSub y x) 3) := by
        unfold qLt at hxy ⊢; unfold qDivPow2 qSub qZero qOfInt pow2
        simp only [Int.ofNat_mul, Int.ofNat_one, Int.mul_one, Int.zero_mul]; omega
      let ⟨m, hm⟩ := exists_invPow2_lt hgap
      refine ⟨m, ?_⟩
      have h58 : qLe (qMul (qOfInt 5) (qInvPow2 m)) (qMul (qOfInt 8) (qInvPow2 m)) := by
        unfold qLe qMul qOfInt qInvPow2; simp only [Int.ofNat_mul, Int.ofNat_one, Int.one_mul, Int.mul_one]
        have := pow2_pos m; omega
      have h8lt : qLt (qMul (qOfInt 8) (qInvPow2 m)) (qSub y x) := by
        unfold qLt at hm ⊢
        change (0 * ↑(pow2 m) + 1 * 1) * ↑((qSub y x).den * 8) < (qSub y x).num * ↑(1 * pow2 m) at hm
        change (8 * 1) * ↑(qSub y x).den < (qSub y x).num * ↑(1 * pow2 m)
        simp only [Int.ofNat_mul, Int.ofNat_one, Int.mul_one, Int.one_mul, Int.zero_mul, Int.zero_add] at hm ⊢
        omega
      have hlt5 := qLt_of_le_of_lt h58 h8lt
      have hxadd : qEq (qAdd x (qSub y x)) y := by
        unfold qEq qAdd qSub; simp only [Int.ofNat_mul, Int.add_mul, Int.sub_mul]
        have e1 : x.num * (↑y.den * ↑x.den) * ↑y.den = x.num * ↑y.den * (↑x.den * ↑y.den) := by simp only [Int.mul_assoc]
        have e2 : y.num * ↑x.den * ↑x.den * ↑y.den = y.num * (↑x.den * (↑y.den * ↑x.den)) := by
          rw [Int.mul_comm (↑y.den : Int) ↑x.den]; simp only [Int.mul_assoc]
        have e3 : x.num * ↑y.den * ↑x.den * ↑y.den = x.num * ↑y.den * (↑x.den * ↑y.den) := Int.mul_assoc _ _ _
        omega
      exact qLt_of_lt_of_le (qAdd_strict_right (qLe_refl x) hlt5) (qLe_of_qEq hxadd)
    have hchange_P1 : ∀ {k m : Nat} {F G : CoinSpace → Q} {j : Fin (pow2 m)},
        DependsOn k F → DependsOn k G →
        (∀ ω, qLe qZero (F ω) ∧ qLe (F ω) qOne) →
        (∀ ω, qLe qZero (G ω) ∧ qLe (G ω) qOne) →
        (∀ ω, ¬ coinCell m j ω → F ω = G ω) →
        qLe (coinAvgFalseQ k F) (qAdd (coinAvgFalseQ k G) (qMul (qOfInt 2) (qInvPow2 m))) ∧
        qLe (coinAvgFalseQ k G) (qAdd (coinAvgFalseQ k F) (qMul (qOfInt 2) (qInvPow2 m))) := by
      intro k m F G j hF hG hF01 hG01 hag
      let d := Nat.max k m
      have hFd : DependsOn d F := dep_mono hF (Nat.le_max_left k m)
      have hGd : DependsOn d G := dep_mono hG (Nat.le_max_left k m)
      have hCd : DependsOn d (indQ (coinCell m j)) := dep_mono (dep_indQ (dep_coinCell m j)) (Nat.le_max_right k m)
      have hstep : ∀ A B : CoinSpace → Q,
          (∀ ω, qLe qZero (A ω) ∧ qLe (A ω) qOne) → (∀ ω, qLe qZero (B ω) ∧ qLe (B ω) qOne) →
          (∀ ω, ¬ coinCell m j ω → A ω = B ω) →
          qLe (coinAvgFalseQ d A) (qAdd (coinAvgFalseQ d B) (qMul (qOfInt 2) (qInvPow2 m))) := by
        intro A B hA01 hB01 hag'
        have hpt : ∀ ω, qLe (A (consBit false ω)) (qAdd (B (consBit false ω)) (indQ (coinCell m j) (consBit false ω))) := by
          intro ω; by_cases hc : coinCell m j (consBit false ω)
          · unfold indQ; rw [if_pos hc]
            exact qLe_trans (hA01 _).2 (qLe_trans (qLe_of_qEq (qEq_symm (qAdd_zero_right qOne)))
              (qLe_trans (qLe_of_qEq (qAdd_comm qOne qZero)) (qAdd_mono (hB01 _).1 (qLe_refl qOne))))
          · unfold indQ; rw [if_neg hc, hag' _ hc]; exact qLe_of_qEq (qEq_symm (qAdd_zero_right _))
        have h1 := qLe_trans (coinAvgQ_mono (k := d) hpt) (qLe_of_qEq (coinAvgQ_add (k := d) _ _))
        have h2 := coinAvgFalseQ_le_two_coinAvgQ hCd (fun ω => by unfold indQ; split <;> decide)
        have h3 := qEq_trans (coinAvgQ_eq_of_dep hCd (dep_indQ (dep_coinCell m j))) (coinAvgQ_coinCell m j)
        have h2mul : qEq (qAdd (qInvPow2 m) (qInvPow2 m)) (qMul (qOfInt 2) (qInvPow2 m)) := by
          unfold qEq qAdd qMul qOfInt qInvPow2; simp only [Int.ofNat_mul, Int.ofNat_one, Int.mul_one, Int.one_mul, Int.add_mul]; omega
        exact qLe_trans h1 (qAdd_mono (qLe_refl _) (qLe_trans h2 (qLe_of_qEq (qEq_trans (qAdd_congr h3 h3) h2mul))))
      exact ⟨qLe_trans (qLe_of_qEq (coinAvgFalseQ_eq_of_dep hF hFd))
              (qLe_trans (hstep F G hF01 hG01 hag) (qAdd_mono (qLe_of_qEq (coinAvgFalseQ_eq_of_dep hGd hG)) (qLe_refl _))),
             qLe_trans (qLe_of_qEq (coinAvgFalseQ_eq_of_dep hG hGd))
              (qLe_trans (hstep G F hG01 hF01 (fun ω h => (hag ω h).symm)) (qAdd_mono (qLe_of_qEq (coinAvgFalseQ_eq_of_dep hFd hF)) (qLe_refl _)))⟩
    have hchange_U : ∀ (α : Option QUnit) (f : CoinSpace → Option QUnit) (kf m : Nat) (j : Fin (pow2 m)),
        DependsOn kf f →
        let h := W.splice (W.constAct α) (coinCell m j) f
        qLe (valCM11_1 f) (qAdd (valCM11_1 h) (qMul (qOfInt 5) (qInvPow2 m))) ∧
        qLe (valCM11_1 h) (qAdd (valCM11_1 f) (qMul (qOfInt 5) (qInvPow2 m))) ∧
        qLe (valCM11_2 f) (qAdd (valCM11_2 h) (qMul (qOfInt 5) (qInvPow2 m))) ∧
        qLe (valCM11_2 h) (qAdd (valCM11_2 f) (qMul (qOfInt 5) (qInvPow2 m))) := by
      intro α f kf m j hkf h
      let d := Nat.max kf m
      have hfd : DependsOn d f := dep_mono hkf (Nat.le_max_left kf m)
      have hhd : DependsOn d h := dep_mono (dep_splice (dep_const α) hkf (dep_coinCell m j))
        (Nat.max_le.2 ⟨Nat.zero_le _, Nat.max_le.2 ⟨Nat.le_max_left kf m, Nat.le_max_right kf m⟩⟩)
      have hnum01 : ∀ c : Option QUnit, qLe qZero (cm11Num c) ∧ qLe (cm11Num c) qOne := fun c => by
        cases c with | none => exact ⟨by decide, by decide⟩ | some x => exact x.property
      have hgam01 : ∀ c : Option QUnit, qLe qZero (cm11Gam c) ∧ qLe (cm11Gam c) qOne := fun c => by
        cases c with | none => exact ⟨by decide, by decide⟩ | some _ => dsimp only [cm11Gam]; exact ⟨by decide, by decide⟩
      have b1 := hchange_P1 (k := d) (m := m) (j := j) (dep_comp cm11Num hfd) (dep_comp cm11Num hhd)
        (fun ω => hnum01 _) (fun ω => hnum01 _) (fun ω hnc => by dsimp only [h]; rw [W.splice_neg _ _ _ hnc])
      have b2 := coinAvgQ_change_on_cell (k := d) (m := m) (j := j) (dep_comp cm11Gam hfd) (dep_comp cm11Gam hhd)
        (fun ω => hgam01 _) (fun ω => hgam01 _) (fun ω hnc => by dsimp only [h]; rw [W.splice_neg _ _ _ hnc])
      have h3m : ∀ a b : Q, qLe a (qAdd b (qInvPow2 m)) → qLe (qMul (qOfInt 3) a) (qAdd (qMul (qOfInt 3) b) (qMul (qOfInt 3) (qInvPow2 m))) := by
        intro a b hab
        let s := qAdd b (qInvPow2 m)
        have h1 : qLe (qMul (qOfInt 3) a) (qMul (qOfInt 3) s) := by
          change qLe a s at hab
          unfold qLe at hab ⊢; unfold qMul qOfInt; simp only [Int.ofNat_mul, Int.ofNat_one, Int.one_mul]
          calc 3 * a.num * ↑s.den = 3 * (a.num * ↑s.den) := Int.mul_assoc _ _ _
            _ ≤ 3 * (s.num * ↑a.den) := Int.mul_le_mul_of_nonneg_left hab (by omega)
            _ = 3 * s.num * ↑a.den := (Int.mul_assoc _ _ _).symm
        exact qLe_trans h1 (qLe_of_qEq (qEq_symm (hqMul3_add b (qInvPow2 m))))
      have h23 : qEq (qAdd (qMul (qOfInt 2) (qInvPow2 m)) (qMul (qOfInt 3) (qInvPow2 m))) (qMul (qOfInt 5) (qInvPow2 m)) := by
        unfold qEq qAdd qMul qOfInt qInvPow2; simp only [Int.ofNat_mul, Int.ofNat_one, Int.mul_one, Int.one_mul]
        rw [Int.add_mul]; simp only [Int.mul_assoc]; omega
      have h21 : qLe (qAdd (qMul (qOfInt 2) (qInvPow2 m)) (qInvPow2 m)) (qMul (qOfInt 5) (qInvPow2 m)) := by
        unfold qLe qAdd qMul qOfInt qInvPow2; simp only [Int.ofNat_mul, Int.ofNat_one, Int.mul_one, Int.one_mul]
        have hp : (0 : Int) < (pow2 m : Int) := by have := pow2_pos m; omega
        rw [Int.add_mul]; simp only [Int.mul_assoc]
        have hpos2 : 0 ≤ (↑(pow2 m) : Int) * ↑(pow2 m) := Int.mul_nonneg (by omega) (by omega)
        omega
      have hsub_bd : ∀ a1 a2 b1 b2 e1 e2 : Q,
          qLe a1 (qAdd a2 e1) → qLe b2 (qAdd b1 e2) →
          qLe (qSub a1 b1) (qAdd (qSub a2 b2) (qAdd e1 e2)) := by
        intro a1 a2 b1 b2 e1 e2 ha hb
        have hsum := qAdd_mono ha hb
        have hswap := qLe_trans hsum (qLe_of_qEq (hqAdd4_swap a2 e1 b1 e2))
        have hsub_cancel : ∀ u v : Q, qEq (qAdd (qSub u v) v) u := fun u v => by
          unfold qEq qAdd qSub; simp only [Int.ofNat_mul, Int.add_mul, Int.sub_mul]
          have t1 : u.num * ↑v.den * ↑v.den * ↑u.den = u.num * (↑u.den * ↑v.den * ↑v.den) := by
            rw [Int.mul_assoc u.num ↑v.den, Int.mul_assoc u.num (↑v.den * ↑v.den),
                Int.mul_comm (↑v.den * ↑v.den) ↑u.den, ← Int.mul_assoc ↑u.den ↑v.den]
          have t2 : v.num * ↑u.den * ↑v.den * ↑u.den = v.num * (↑u.den * ↑v.den) * ↑u.den := by
            rw [Int.mul_assoc v.num ↑u.den]
          omega
        have hl : qEq (qAdd (qSub a1 b1) (qAdd b1 b2)) (qAdd a1 b2) :=
          qEq_trans (qEq_symm (qAdd_assoc (qSub a1 b1) b1 b2)) (qAdd_congr (hsub_cancel a1 b1) (qEq_refl b2))
        have hr : qEq (qAdd (qAdd (qSub a2 b2) (qAdd e1 e2)) (qAdd b1 b2)) (qAdd (qAdd a2 b1) (qAdd e1 e2)) := by
          have s1 := qAdd_congr (qEq_refl (qAdd (qSub a2 b2) (qAdd e1 e2))) (qAdd_comm b1 b2)
          have s2 := hqAdd4_swap (qSub a2 b2) (qAdd e1 e2) b2 b1
          have s3 := qAdd_congr (hsub_cancel a2 b2) (qAdd_comm (qAdd e1 e2) b1)
          have s4 := qEq_symm (qAdd_assoc a2 b1 (qAdd e1 e2))
          exact qEq_trans s1 (qEq_trans s2 (qEq_trans s3 s4))
        exact qAdd_cancel_right.1 (qLe_trans (qLe_of_qEq hl) (qLe_trans hswap (qLe_of_qEq hr.symm)))
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact qLe_trans (qLe_of_qEq (valCM11_1_eq hfd))
          (qLe_trans (qAdd_mono b1.1 (h3m _ _ b2.1))
            (qLe_trans (qLe_of_qEq (hqAdd4_swap _ _ _ _))
              (qAdd_mono (qLe_of_qEq (valCM11_1_eq hhd).symm) (qLe_of_qEq h23))))
      · exact qLe_trans (qLe_of_qEq (valCM11_1_eq hhd))
          (qLe_trans (qAdd_mono b1.2 (h3m _ _ b2.2))
            (qLe_trans (qLe_of_qEq (hqAdd4_swap _ _ _ _))
              (qAdd_mono (qLe_of_qEq (valCM11_1_eq hfd).symm) (qLe_of_qEq h23))))
      · exact qLe_trans (qLe_of_qEq (valCM11_2_eq hfd))
          (qLe_trans (hsub_bd _ _ _ _ _ _ b1.1 b2.2)
            (qAdd_mono (qLe_of_qEq (valCM11_2_eq hhd).symm) h21))
      · exact qLe_trans (qLe_of_qEq (valCM11_2_eq hhd))
          (qLe_trans (hsub_bd _ _ _ _ _ _ b1.2 b2.1)
            (qAdd_mono (qLe_of_qEq (valCM11_2_eq hfd).symm) h21))
    intro α f g ⟨kf, hkf⟩ _
    have hinv_mono : ∀ {m1 m2 : Nat}, m1 ≤ m2 → qLe (qMul (qOfInt 5) (qInvPow2 m2)) (qMul (qOfInt 5) (qInvPow2 m1)) := by
      intro m1 m2 hle
      have hp : pow2 m1 ≤ pow2 m2 := by
        have hdiff : m2 = m1 + (m2 - m1) := by omega
        rw [hdiff]; generalize m2 - m1 = d; induction d with
        | zero => exact Nat.le_refl _
        | succ d ih => rw [Nat.add_succ, pow2_succ]; omega
      unfold qLe qMul qOfInt qInvPow2; simp only [Int.ofNat_mul, Int.ofNat_one, Int.mul_one, Int.one_mul]; omega
    constructor
    · intro hfg
      have ⟨h1, h2⟩ := (hstrict_iff f g).1 hfg
      let ⟨m1, hm1⟩ := hex_5 _ _ h1
      let ⟨m2, hm2⟩ := hex_5 _ _ h2
      let m := Nat.max m1 m2
      refine ⟨pow2 m, coinCell m, ⟨fun j => ⟨m, dep_coinCell m j⟩, coinCell_cover m, coinCell_disjoint m⟩, fun j => ?_⟩
      have ch := hchange_U α f kf m j hkf
      have g1 : qLt (valCM11_1 g) (valCM11_1 (W.splice (W.constAct α) (coinCell m j) f)) := by
        rw [qLt_iff_not_qLe]; intro hle
        exact (qLt_iff_not_qLe _ _).1 hm1 (qLe_trans ch.1 (qAdd_mono hle (hinv_mono (Nat.le_max_left m1 m2))))
      have g2 : qLt (valCM11_2 g) (valCM11_2 (W.splice (W.constAct α) (coinCell m j) f)) := by
        rw [qLt_iff_not_qLe]; intro hle
        exact (qLt_iff_not_qLe _ _).1 hm2 (qLe_trans ch.2.2.1 (qAdd_mono hle (hinv_mono (Nat.le_max_right m1 m2))))
      exact (hstrict_iff _ _).2 ⟨g1, g2⟩
    · intro hgf
      have ⟨h1, h2⟩ := (hstrict_iff g f).1 hgf
      let ⟨m1, hm1⟩ := hex_5 _ _ h1
      let ⟨m2, hm2⟩ := hex_5 _ _ h2
      let m := Nat.max m1 m2
      refine ⟨pow2 m, coinCell m, ⟨fun j => ⟨m, dep_coinCell m j⟩, coinCell_cover m, coinCell_disjoint m⟩, fun j => ?_⟩
      have ch := hchange_U α f kf m j hkf
      have g1 : qLt (valCM11_1 (W.splice (W.constAct α) (coinCell m j) f)) (valCM11_1 g) :=
        qLt_of_le_of_lt (qLe_trans ch.2.1 (qAdd_mono (qLe_refl _) (hinv_mono (Nat.le_max_left m1 m2)))) hm1
      have g2 : qLt (valCM11_2 (W.splice (W.constAct α) (coinCell m j) f)) (valCM11_2 g) :=
        qLt_of_le_of_lt (qLe_trans ch.2.2.2 (qAdd_mono (qLe_refl _) (hinv_mono (Nat.le_max_right m1 m2)))) hm2
      exact (hstrict_iff _ _).2 ⟨g1, g2⟩
  have h7_master : ∀ (f G h : CoinSpace → Option QUnit) (A : CoinSpace → Prop),
      W.isAct f → W.isAct G → W.isAct h → W.isEvent A → (∃ ω, A ω) →
      ((∀ ω, A ω → R (W.splice (W.constAct (f ω)) A h) G) → R (W.splice f A h) G) ∧
      ((∀ ω, A ω → R G (W.splice (W.constAct (f ω)) A h)) → R G (W.splice f A h)) := by
    intro f G h A ⟨kf, hkf⟩ ⟨kG, _⟩ ⟨kh, hkh⟩ ⟨kA, hkA⟩ ⟨ω0, hω0⟩
    let k := Nat.max (Nat.max kf kG) (Nat.max kh kA)
    have df : DependsOn k f := dep_mono hkf (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
    have dh : DependsOn k h := dep_mono hkh (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
    have dA : DependsOn k A := dep_mono hkA (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
    let zAct := W.splice (W.constAct (some quZero)) A h
    have dz : DependsOn k zAct := dep_mono (dep_splice (dep_const _) dh dA)
      (Nat.max_le.2 ⟨Nat.zero_le _, Nat.max_le.2 ⟨Nat.le_refl _, Nat.le_refl _⟩⟩)
    let p1 := coinAvgFalseQ k (indQ A)
    let p2 := coinAvgQ k (indQ A)
    let numA : CoinSpace → Q := fun ω => @ite Q (A ω) (Classical.propDecidable (A ω)) (cm11Num (f ω)) qZero
    let gamA : CoinSpace → Q := fun ω => @ite Q (A ω) (Classical.propDecidable (A ω)) (cm11Gam (f ω)) qZero
    let r1 := coinAvgFalseQ k numA
    let q2 := coinAvgQ k gamA
    let df1 := qAdd r1 (qMul (qOfInt 3) q2)
    let df2 := qSub r1 q2
    let c1 := qSub (valCM11_1 G) (valCM11_1 zAct)
    let c2 := qSub (valCM11_2 G) (valCM11_2 zAct)
    have hp1_le_2p2 : qLe p1 (qAdd p2 p2) := coinAvgFalseQ_le_two_coinAvgQ (dep_indQ dA) (fun ω => by unfold indQ; split <;> decide)
    have hp2_nn : qLe qZero p2 := (coinAvgQ_01 (fun ω => by unfold indQ; split <;> exact ⟨by decide, by decide⟩)).1
    have hp1_nn : qLe qZero p1 := (coinAvgQ_01 (fun ω => by unfold indQ; split <;> exact ⟨by decide, by decide⟩)).1
    have hq2_bd : qLe qZero q2 ∧ qLe q2 p2 := by
      constructor
      · exact (coinAvgQ_01 (fun ω => by
          dsimp only [gamA]; by_cases ha : A ω
          · rw [if_pos ha]; cases f ω with | none => exact ⟨by decide, by decide⟩ | some _ => dsimp only [cm11Gam]; exact ⟨by decide, by decide⟩
          · rw [if_neg ha]; exact ⟨by decide, by decide⟩)).1
      · apply coinAvgQ_mono; intro ω; unfold indQ; dsimp only [gamA]; by_cases ha : A ω
        · rw [if_pos ha, if_pos ha]; cases f ω with | none => exact qLe_refl qOne | some _ => dsimp only [cm11Gam]; decide
        · rw [if_neg ha, if_neg ha]; exact qLe_refl qZero
    have hr1_nn : qLe qZero r1 :=
      (coinAvgQ_01 (fun ω => by
        dsimp only [numA]; by_cases ha : A (consBit false ω)
        · rw [if_pos ha]; cases f (consBit false ω) with | none => exact ⟨by decide, by decide⟩ | some x => exact x.property
        · rw [if_neg ha]; exact ⟨by decide, by decide⟩)).1
    have hU_fAh : qEq (valCM11_1 (W.splice f A h)) (qAdd (valCM11_1 zAct) df1) ∧
                  qEq (valCM11_2 (W.splice f A h)) (qAdd (valCM11_2 zAct) df2) := by
      have dfAh : DependsOn k (W.splice f A h) := dep_mono (dep_splice df dh dA)
        (Nat.max_le.2 ⟨Nat.le_refl _, Nat.max_le.2 ⟨Nat.le_refl _, Nat.le_refl _⟩⟩)
      have eNum : ∀ ω, qEq (cm11Num (W.splice f A h ω)) (qAdd (cm11Num (zAct ω)) (numA ω)) := by
        intro ω; dsimp only [zAct, numA]; by_cases ha : A ω
        · rw [W.splice_pos _ _ _ ha, W.splice_pos _ _ _ ha, if_pos ha]
          change qEq (cm11Num (f ω)) (qAdd qZero (cm11Num (f ω)))
          exact qEq_symm (qEq_trans (qAdd_comm qZero _) (qAdd_zero_right _))
        · rw [W.splice_neg _ _ _ ha, W.splice_neg _ _ _ ha, if_neg ha]
          exact qEq_symm (qAdd_zero_right _)
      have eGam : ∀ ω, qEq (cm11Gam (W.splice f A h ω)) (qAdd (cm11Gam (zAct ω)) (gamA ω)) := by
        intro ω; dsimp only [zAct, gamA]; by_cases ha : A ω
        · rw [W.splice_pos _ _ _ ha, W.splice_pos _ _ _ ha, if_pos ha]
          change qEq (cm11Gam (f ω)) (qAdd qZero (cm11Gam (f ω)))
          exact qEq_symm (qEq_trans (qAdd_comm qZero _) (qAdd_zero_right _))
        · rw [W.splice_neg _ _ _ ha, W.splice_neg _ _ _ ha, if_neg ha]
          exact qEq_symm (qAdd_zero_right _)
      have hEN : qEq (coinAvgFalseQ k (fun ω => cm11Num (W.splice f A h ω)))
                     (qAdd (coinAvgFalseQ k (fun ω => cm11Num (zAct ω))) r1) := by
        have hm1 := coinAvgQ_mono (k := k) (fun ω => qLe_of_qEq (eNum (consBit false ω)))
        have hm2 := coinAvgQ_mono (k := k) (fun ω => qLe_of_qEq (eNum (consBit false ω)).symm)
        have heqM : qEq (coinAvgFalseQ k (fun ω => cm11Num (W.splice f A h ω)))
                        (coinAvgQ k (fun ω => qAdd (cm11Num (zAct (consBit false ω))) (numA (consBit false ω)))) := by
          unfold coinAvgFalseQ; dsimp only []; unfold qLe at hm1 hm2; unfold qEq; omega
        exact qEq_trans heqM (coinAvgQ_add _ _)
      have hEG : qEq (coinAvgQ k (fun ω => cm11Gam (W.splice f A h ω)))
                     (qAdd (coinAvgQ k (fun ω => cm11Gam (zAct ω))) q2) := by
        have hm1 := coinAvgQ_mono (k := k) (fun ω => qLe_of_qEq (eGam ω))
        have hm2 := coinAvgQ_mono (k := k) (fun ω => qLe_of_qEq (eGam ω).symm)
        have heqM : qEq (coinAvgQ k (fun ω => cm11Gam (W.splice f A h ω)))
                        (coinAvgQ k (fun ω => qAdd (cm11Gam (zAct ω)) (gamA ω))) := by
          unfold qLe at hm1 hm2; unfold qEq; omega
        exact qEq_trans heqM (coinAvgQ_add _ _)
      constructor
      · exact qEq_trans (valCM11_1_eq dfAh)
          (qEq_trans (qAdd_congr hEN (qEq_trans (qMul3_congr hEG) (qEq_symm (hqMul3_add _ _))))
            (qEq_trans (hqAdd4_swap _ _ _ _) (qAdd_congr (valCM11_1_eq dz).symm (qEq_refl _))))
      · exact qEq_trans (valCM11_2_eq dfAh)
          (qEq_trans (qSub_congr hEN hEG)
            (qEq_trans (qEq_symm (hqSub_add _ _ _ _)) (qAdd_congr (valCM11_2_eq dz).symm (qEq_refl _))))
    have hmul_avg_k : ∀ (c : Q) (F : CoinSpace → Q),
        qEq (coinAvgQ k (fun ω => qMul c (F ω))) (qMul c (coinAvgQ k F)) := by
      intro c F; unfold coinAvgQ coinSumQ
      have hlist : ∀ (l : List CoinSpace), qEq (listSumQ (l.map (fun ω => qMul c (F ω)))) (qMul c (listSumQ (l.map F))) := by
        intro l; induction l with
        | nil => simp only [List.map_nil, listSumQ]; unfold qEq qMul qZero qOfInt; simp only [Int.mul_zero, Int.zero_mul]
        | cons a tl ih =>
          simp only [List.map_cons, listSumQ]
          have hdist : ∀ u v : Q, qEq (qAdd (qMul c u) (qMul c v)) (qMul c (qAdd u v)) := by
            intro u v; unfold qEq qAdd qMul; simp only [Int.ofNat_mul, Int.add_mul, Int.mul_add]
            have e1 : c.num * u.num * (↑c.den * ↑v.den) * (↑c.den * (↑u.den * ↑v.den)) =
                      c.num * (u.num * ↑v.den) * (↑c.den * ↑u.den * (↑c.den * ↑v.den)) := by
              calc c.num * u.num * (↑c.den * ↑v.den) * (↑c.den * (↑u.den * ↑v.den))
                  = c.num * u.num * ↑c.den * ↑v.den * ↑c.den * ↑u.den * ↑v.den := by simp only [Int.mul_assoc]
                _ = c.num * u.num * ↑v.den * ↑c.den * ↑c.den * ↑u.den * ↑v.den := by
                    rw [Int.mul_assoc (c.num * u.num) ↑c.den ↑v.den, Int.mul_comm (↑c.den : Int) ↑v.den, ← Int.mul_assoc (c.num * u.num)]
                _ = c.num * u.num * ↑v.den * ↑c.den * ↑u.den * ↑c.den * ↑v.den := by
                    rw [Int.mul_assoc (c.num * u.num * ↑v.den * ↑c.den) ↑c.den ↑u.den, Int.mul_comm (↑c.den : Int) ↑u.den, ← Int.mul_assoc (c.num * u.num * ↑v.den * ↑c.den)]
                _ = c.num * (u.num * ↑v.den) * (↑c.den * ↑u.den * (↑c.den * ↑v.den)) := by simp only [Int.mul_assoc]
            have e2 : c.num * v.num * (↑c.den * ↑u.den) * (↑c.den * (↑u.den * ↑v.den)) =
                      c.num * (v.num * ↑u.den) * (↑c.den * ↑u.den * (↑c.den * ↑v.den)) := by
              calc c.num * v.num * (↑c.den * ↑u.den) * (↑c.den * (↑u.den * ↑v.den))
                  = c.num * v.num * ↑c.den * ↑u.den * ↑c.den * ↑u.den * ↑v.den := by simp only [Int.mul_assoc]
                _ = c.num * v.num * ↑u.den * ↑c.den * ↑c.den * ↑u.den * ↑v.den := by
                    rw [Int.mul_assoc (c.num * v.num) ↑c.den ↑u.den, Int.mul_comm (↑c.den : Int) ↑u.den, ← Int.mul_assoc (c.num * v.num)]
                _ = c.num * v.num * ↑u.den * ↑c.den * ↑u.den * ↑c.den * ↑v.den := by
                    rw [Int.mul_assoc (c.num * v.num * ↑u.den * ↑c.den) ↑c.den ↑u.den, Int.mul_comm (↑c.den : Int) ↑u.den, ← Int.mul_assoc (c.num * v.num * ↑u.den * ↑c.den)]
                _ = c.num * (v.num * ↑u.den) * (↑c.den * ↑u.den * (↑c.den * ↑v.den)) := by simp only [Int.mul_assoc]
            rw [e1, e2]
          exact qEq_trans (qAdd_congr (qEq_refl _) ih) (hdist _ _)
      exact qEq_trans ((qDivPow2_eq_iff k).2 (hlist (allPrefixes k)))
        (by unfold qEq qDivPow2 qMul; simp only [Int.ofNat_mul, Int.mul_assoc])
    have hU_const_some : ∀ x : QUnit,
        qEq (valCM11_1 (W.splice (W.constAct (some x)) A h)) (qAdd (valCM11_1 zAct) (qMul x.val p1)) ∧
        qEq (valCM11_2 (W.splice (W.constAct (some x)) A h)) (qAdd (valCM11_2 zAct) (qMul x.val p1)) := by
      intro x
      have dc : DependsOn k (W.splice (W.constAct (some x)) A h) := dep_mono (dep_splice (dep_const _) dh dA)
        (Nat.max_le.2 ⟨Nat.zero_le _, Nat.max_le.2 ⟨Nat.le_refl _, Nat.le_refl _⟩⟩)
      have eGam : (fun ω => cm11Gam (W.splice (W.constAct (some x)) A h ω)) = (fun ω => cm11Gam (zAct ω)) := by
        funext ω; dsimp only [zAct]; by_cases ha : A ω
        · rw [W.splice_pos _ _ _ ha, W.splice_pos _ _ _ ha]; rfl
        · rw [W.splice_neg _ _ _ ha, W.splice_neg _ _ _ ha]
      have eNum : ∀ ω, qEq (cm11Num (W.splice (W.constAct (some x)) A h ω))
                           (qAdd (cm11Num (zAct ω)) (qMul x.val (indQ A ω))) := by
        intro ω; dsimp only [zAct]; unfold indQ; by_cases ha : A ω
        · rw [W.splice_pos _ _ _ ha, W.splice_pos _ _ _ ha, if_pos ha]
          change qEq x.val (qAdd qZero (qMul x.val qOne))
          unfold qEq qAdd qMul qZero qOne qOfInt; simp only [Int.ofNat_mul, Int.ofNat_one, Int.mul_one, Int.one_mul, Int.zero_mul, Int.zero_add]
        · rw [W.splice_neg _ _ _ ha, W.splice_neg _ _ _ ha, if_neg ha]
          change qEq (cm11Num (h ω)) (qAdd (cm11Num (h ω)) (qMul x.val qZero))
          have hz : qEq (qMul x.val qZero) qZero := by unfold qEq qMul qZero qOfInt; simp only [Int.mul_zero, Int.zero_mul]
          exact qEq_symm (qEq_trans (qAdd_congr (qEq_refl _) hz) (qAdd_zero_right _))
      have hEN : qEq (coinAvgFalseQ k (fun ω => cm11Num (W.splice (W.constAct (some x)) A h ω)))
                     (qAdd (coinAvgFalseQ k (fun ω => cm11Num (zAct ω))) (qMul x.val p1)) := by
        have hm1 := coinAvgQ_mono (k := k) (fun ω => qLe_of_qEq (eNum (consBit false ω)))
        have hm2 := coinAvgQ_mono (k := k) (fun ω => qLe_of_qEq (eNum (consBit false ω)).symm)
        have heqM : qEq (coinAvgFalseQ k (fun ω => cm11Num (W.splice (W.constAct (some x)) A h ω)))
                        (coinAvgQ k (fun ω => qAdd (cm11Num (zAct (consBit false ω))) (qMul x.val (indQ A (consBit false ω))))) := by
          unfold coinAvgFalseQ; dsimp only []; unfold qLe at hm1 hm2; unfold qEq; omega
        exact qEq_trans heqM (qEq_trans (coinAvgQ_add _ _) (qAdd_congr (qEq_refl _) (hmul_avg_k x.val _)))
      have hcg : coinAvgQ k (fun ω => cm11Gam (W.splice (W.constAct (some x)) A h ω)) = coinAvgQ k (fun ω => cm11Gam (zAct ω)) :=
        congrArg (coinAvgQ k) eGam
      have h1 := valCM11_1_eq dc; rw [hcg] at h1
      have h2 := valCM11_2_eq dc; rw [hcg] at h2
      have hadd_sub_r : ∀ a b c : Q, qEq (qSub (qAdd a b) c) (qAdd (qSub a c) b) := by
        intro a b c; have h0 := qEq_symm (qAdd_zero_right c)
        exact qEq_trans (qSub_congr (qEq_refl _) h0)
          (qEq_trans (qEq_symm (hqSub_add a c b qZero)) (qAdd_congr (qEq_refl _) (by
            unfold qEq qSub qZero qOfInt; simp only [Int.ofNat_mul, Int.ofNat_one, Int.mul_one, Int.zero_mul, Int.sub_zero])))
      have hadd_r : ∀ a b c : Q, qEq (qAdd (qAdd a b) c) (qAdd (qAdd a c) b) := fun a b c =>
        qEq_trans (qAdd_assoc a b c) (qEq_trans (qAdd_congr (qEq_refl a) (qAdd_comm b c)) (qEq_symm (qAdd_assoc a c b)))
      exact ⟨qEq_trans h1 (qEq_trans (qAdd_congr hEN (qEq_refl _))
              (qEq_trans (hadd_r _ _ _) (qAdd_congr (valCM11_1_eq dz).symm (qEq_refl _)))),
             qEq_trans h2 (qEq_trans (qSub_congr hEN (qEq_refl _))
              (qEq_trans (hadd_sub_r _ _ _) (qAdd_congr (valCM11_2_eq dz).symm (qEq_refl _))))⟩
    have hU_const_none :
        qEq (valCM11_1 (W.splice (W.constAct none) A h)) (qAdd (valCM11_1 zAct) (qMul (qOfInt 3) p2)) ∧
        qEq (valCM11_2 (W.splice (W.constAct none) A h)) (qAdd (valCM11_2 zAct) (qSub qZero p2)) := by
      have dc : DependsOn k (W.splice (W.constAct none) A h) := dep_mono (dep_splice (dep_const _) dh dA)
        (Nat.max_le.2 ⟨Nat.zero_le _, Nat.max_le.2 ⟨Nat.le_refl _, Nat.le_refl _⟩⟩)
      have eNum : (fun ω => cm11Num (W.splice (W.constAct none) A h ω)) = (fun ω => cm11Num (zAct ω)) := by
        funext ω; dsimp only [zAct]; by_cases ha : A ω
        · rw [W.splice_pos _ _ _ ha, W.splice_pos _ _ _ ha]; rfl
        · rw [W.splice_neg _ _ _ ha, W.splice_neg _ _ _ ha]
      have eGam : ∀ ω, qEq (cm11Gam (W.splice (W.constAct none) A h ω)) (qAdd (cm11Gam (zAct ω)) (indQ A ω)) := by
        intro ω; dsimp only [zAct]; unfold indQ; by_cases ha : A ω
        · rw [W.splice_pos _ _ _ ha, W.splice_pos _ _ _ ha, if_pos ha]; exact qEq_symm (qEq_trans (qAdd_comm qZero qOne) (qAdd_zero_right qOne))
        · rw [W.splice_neg _ _ _ ha, W.splice_neg _ _ _ ha, if_neg ha]; exact qEq_symm (qAdd_zero_right _)
      have hEG : qEq (coinAvgQ k (fun ω => cm11Gam (W.splice (W.constAct none) A h ω)))
                     (qAdd (coinAvgQ k (fun ω => cm11Gam (zAct ω))) p2) := by
        have hm1 := coinAvgQ_mono (k := k) (fun ω => qLe_of_qEq (eGam ω))
        have hm2 := coinAvgQ_mono (k := k) (fun ω => qLe_of_qEq (eGam ω).symm)
        have heqM : qEq (coinAvgQ k (fun ω => cm11Gam (W.splice (W.constAct none) A h ω)))
                        (coinAvgQ k (fun ω => qAdd (cm11Gam (zAct ω)) (indQ A ω))) := by
          unfold qLe at hm1 hm2; unfold qEq; omega
        exact qEq_trans heqM (coinAvgQ_add _ _)
      have hcn : coinAvgFalseQ k (fun ω => cm11Num (W.splice (W.constAct none) A h ω)) = coinAvgFalseQ k (fun ω => cm11Num (zAct ω)) :=
        congrArg (coinAvgFalseQ k) eNum
      have h1 := valCM11_1_eq dc; rw [hcn] at h1
      have h2 := valCM11_2_eq dc; rw [hcn] at h2
      have hzero_l : ∀ a : Q, qEq (qAdd a qZero) a := qAdd_zero_right
      exact ⟨qEq_trans h1 (qEq_trans (qAdd_congr (qEq_refl _) (qEq_trans (qMul3_congr hEG) (qEq_symm (hqMul3_add _ _))))
              (qEq_trans (qEq_symm (qAdd_assoc _ _ _)) (qAdd_congr (valCM11_1_eq dz).symm (qEq_refl _)))),
             qEq_trans h2 (qEq_trans (qSub_congr (hzero_l _).symm hEG)
              (qEq_trans (qEq_symm (hqSub_add _ _ _ _)) (qAdd_congr (valCM11_2_eq dz).symm (qEq_refl _))))⟩
    have hshift_cmp : ∀ (a b d : Q),
        (qEq (qAdd a d) b ↔ qEq d (qSub b a)) ∧
        (qLt b (qAdd a d) ↔ qLt (qSub b a) d) ∧
        (qLt (qAdd a d) b ↔ qLt d (qSub b a)) := by
      intro a b d
      have hba : qEq (qAdd a (qSub b a)) b := by
        unfold qEq qAdd qSub; simp only [Int.ofNat_mul, Int.add_mul, Int.sub_mul]
        have e1 : a.num * (↑b.den * ↑a.den) * ↑b.den = a.num * ↑b.den * (↑a.den * ↑b.den) := by simp only [Int.mul_assoc]
        have e2 : b.num * ↑a.den * ↑a.den * ↑b.den = b.num * (↑a.den * (↑b.den * ↑a.den)) := by
          rw [Int.mul_comm (↑b.den : Int) ↑a.den]; simp only [Int.mul_assoc]
        have e3 : a.num * ↑b.den * ↑a.den * ↑b.den = a.num * ↑b.den * (↑a.den * ↑b.den) := Int.mul_assoc _ _ _
        omega
      have hle1 : qLe b (qAdd a d) ↔ qLe (qSub b a) d := by
        rw [qLe_congr hba.symm (qEq_refl _), qLe_congr (qAdd_comm a _) (qAdd_comm a _), qAdd_cancel_right]
      have hle2 : qLe (qAdd a d) b ↔ qLe d (qSub b a) := by
        rw [qLe_congr (qEq_refl _) hba.symm, qLe_congr (qAdd_comm a _) (qAdd_comm a _), qAdd_cancel_right]
      refine ⟨?_, ?_, ?_⟩
      · constructor <;> intro h
        · have l1 := hle1.1 (qLe_of_qEq h.symm); have l2 := hle2.1 (qLe_of_qEq h)
          unfold qLe at l1 l2; unfold qEq; omega
        · have l1 := hle1.2 (qLe_of_qEq h.symm); have l2 := hle2.2 (qLe_of_qEq h)
          unfold qLe at l1 l2; unfold qEq; omega
      · rw [qLt_iff_not_qLe, qLt_iff_not_qLe]; exact not_congr hle2
      · rw [qLt_iff_not_qLe, qLt_iff_not_qLe]; exact not_congr hle1
    let pairPref : Q × Q → Q × Q → Prop := fun p q =>
      (qEq p.1 q.1 ∧ qEq p.2 q.2) ∨ (qLt q.1 p.1 ∧ qLt q.2 p.2)
    have hR_to_pair : ∀ (act : CoinSpace → Option QUnit) (d1 d2 : Q),
        qEq (valCM11_1 act) (qAdd (valCM11_1 zAct) d1) → qEq (valCM11_2 act) (qAdd (valCM11_2 zAct) d2) →
        (R act G ↔ pairPref (d1, d2) (c1, c2)) ∧ (R G act ↔ pairPref (c1, c2) (d1, d2)) := by
      intro act d1 d2 e1 e2
      have s1 := hshift_cmp (valCM11_1 zAct) (valCM11_1 G) d1
      have s2 := hshift_cmp (valCM11_2 zAct) (valCM11_2 G) d2
      have hEq1 : qEq (valCM11_1 act) (valCM11_1 G) ↔ qEq d1 c1 :=
        ⟨fun h => s1.1.1 (qEq_trans e1.symm h), fun h => qEq_trans e1 (s1.1.2 h)⟩
      have hEq2 : qEq (valCM11_2 act) (valCM11_2 G) ↔ qEq d2 c2 :=
        ⟨fun h => s2.1.1 (qEq_trans e2.symm h), fun h => qEq_trans e2 (s2.1.2 h)⟩
      have hEq1' : qEq (valCM11_1 G) (valCM11_1 act) ↔ qEq c1 d1 :=
        ⟨fun h => (hEq1.1 h.symm).symm, fun h => (hEq1.2 h.symm).symm⟩
      have hEq2' : qEq (valCM11_2 G) (valCM11_2 act) ↔ qEq c2 d2 :=
        ⟨fun h => (hEq2.1 h.symm).symm, fun h => (hEq2.2 h.symm).symm⟩
      have hGt1 : qLt (valCM11_1 G) (valCM11_1 act) ↔ qLt c1 d1 :=
        ⟨fun h => s1.2.1.1 (qLt_of_lt_of_le h (qLe_of_qEq e1)), fun h => qLt_of_lt_of_le (s1.2.1.2 h) (qLe_of_qEq e1.symm)⟩
      have hGt2 : qLt (valCM11_2 G) (valCM11_2 act) ↔ qLt c2 d2 :=
        ⟨fun h => s2.2.1.1 (qLt_of_lt_of_le h (qLe_of_qEq e2)), fun h => qLt_of_lt_of_le (s2.2.1.2 h) (qLe_of_qEq e2.symm)⟩
      have hLt1 : qLt (valCM11_1 act) (valCM11_1 G) ↔ qLt d1 c1 :=
        ⟨fun h => s1.2.2.1 (qLt_of_le_of_lt (qLe_of_qEq e1.symm) h), fun h => qLt_of_le_of_lt (qLe_of_qEq e1) (s1.2.2.2 h)⟩
      have hLt2 : qLt (valCM11_2 act) (valCM11_2 G) ↔ qLt d2 c2 :=
        ⟨fun h => s2.2.2.1 (qLt_of_le_of_lt (qLe_of_qEq e2.symm) h), fun h => qLt_of_le_of_lt (qLe_of_qEq e2) (s2.2.2.2 h)⟩
      exact ⟨or_congr (and_congr hEq1 hEq2) (and_congr hGt1 hGt2),
             or_congr (and_congr hEq1' hEq2') (and_congr hLt1 hLt2)⟩
    by_cases hhas_some : ∃ ω, A ω ∧ (∃ x, f ω = some x)
    · let Anum : CoinSpace → Prop := fun ω => A ω ∧ (∃ x, f ω = some x)
      have dAnum : DependsOn k Anum := fun ω₁ ω₂ heq => by dsimp only [Anum]; rw [dA ω₁ ω₂ heq, df ω₁ ω₂ heq]
      let ⟨smin, smax, hminA, hmaxA, hminmax⟩ := dep_attains_min_max (dep_comp cm11Num df) dAnum hhas_some
      rcases hminA.2 with ⟨m0, hm0⟩; rcases hmaxA.2 with ⟨M0, hM0⟩
      by_cases hhas_none : ∃ ω, A ω ∧ f ω = none
      · let ⟨sγ, hsγA, hsγN⟩ := hhas_none
        have hbd_df1_lo : qLe (qMul m0.val p1) df1 := by
          have hpt : ∀ ω, qLe (qMul m0.val (indQ A ω)) (qAdd (numA ω) (gamA ω)) := by
            intro ω; unfold indQ; dsimp only [numA, gamA]; by_cases ha : A ω
            · rw [if_pos ha, if_pos ha, if_pos ha]
              have hmul1 : qEq (qMul m0.val qOne) m0.val := by
                unfold qEq qMul qOne qOfInt; simp only [Int.ofNat_mul, Int.ofNat_one, Int.mul_one]
              cases hfw : f ω with
              | none =>
                change qLe (qMul m0.val qOne) (qAdd qZero qOne)
                exact qLe_trans (qLe_of_qEq hmul1) (qLe_trans m0.property.2
                  (qLe_of_qEq (qEq_symm (qEq_trans (qAdd_comm qZero qOne) (qAdd_zero_right qOne)))))
              | some x =>
                change qLe (qMul m0.val qOne) (qAdd x.val qZero)
                have hle := (hminmax ω ⟨ha, x, hfw⟩).1; rw [hm0, hfw] at hle
                exact qLe_trans (qLe_of_qEq hmul1) (qLe_trans hle (qLe_of_qEq (qEq_symm (qAdd_zero_right x.val))))
            · rw [if_neg ha, if_neg ha, if_neg ha]
              have hmul0 : qEq (qMul m0.val qZero) qZero := by unfold qEq qMul qZero qOfInt; simp only [Int.mul_zero, Int.zero_mul]
              exact qLe_of_qEq (qEq_trans hmul0 (qEq_symm (qAdd_zero_right qZero)))
          have h1 := qLe_trans (qLe_of_qEq (hmul_avg_k m0.val _).symm)
            (qLe_trans (coinAvgQ_mono (fun ω => hpt (consBit false ω))) (qLe_of_qEq (coinAvgQ_add _ _)))
          have hgamA_dep : DependsOn k gamA := fun ω₁ ω₂ heq => by
            dsimp only [gamA]; rw [dA ω₁ ω₂ heq, df ω₁ ω₂ heq]
          have h2 := coinAvgFalseQ_le_two_coinAvgQ hgamA_dep (fun ω => by
            dsimp only [gamA]; by_cases ha : A ω
            · rw [if_pos ha]; cases f ω with | none => decide | some _ => dsimp only [cm11Gam]; decide
            · rw [if_neg ha]; decide)
          have h23 : qLe (qAdd q2 q2) (qMul (qOfInt 3) q2) := by
            unfold qLe qAdd qMul qOfInt; simp only [Int.ofNat_mul, Int.ofNat_one, Int.one_mul]
            have hnn := hq2_bd.1; unfold qLe qZero qOfInt at hnn; simp only [Int.zero_mul, Int.ofNat_one, Int.mul_one] at hnn
            have hd := qDen_pos_int q2
            have h2q : (q2.num * ↑q2.den + q2.num * ↑q2.den) * ↑q2.den = 2 * (q2.num * (↑q2.den * ↑q2.den)) := by
              rw [Int.add_mul]; simp only [Int.mul_assoc]; omega
            have h3q : 3 * q2.num * (↑q2.den * ↑q2.den) = 3 * (q2.num * (↑q2.den * ↑q2.den)) := Int.mul_assoc _ _ _
            have hnn2 : 0 ≤ q2.num * (↑q2.den * ↑q2.den) := Int.mul_nonneg hnn (Int.mul_nonneg (by omega) (by omega))
            omega
          exact qLe_trans h1 (qAdd_mono (qLe_refl r1) (qLe_trans h2 h23))
        have hbd_df2_lo : qLe (qSub qZero p2) df2 := by
          dsimp only [df2]; unfold qLe qSub qZero qOfInt; simp only [Int.ofNat_mul, Int.ofNat_one, Int.mul_one, Int.one_mul, Int.zero_mul, Int.zero_sub]
          have h1 := hr1_nn; unfold qLe qZero qOfInt at h1; simp only [Int.zero_mul, Int.ofNat_one, Int.mul_one] at h1
          have h2 := hq2_bd.2; unfold qLe at h2
          have hdr1 := qDen_pos_int r1; have hdq2 := qDen_pos_int q2; have hdp2 := qDen_pos_int p2
          have m1 : 0 ≤ r1.num * ↑q2.den * ↑p2.den := Int.mul_nonneg (Int.mul_nonneg h1 (by omega)) (by omega)
          have m2 : q2.num * ↑p2.den * ↑r1.den ≤ p2.num * ↑q2.den * ↑r1.den := Int.mul_le_mul_of_nonneg_right h2 (by omega)
          rw [Int.sub_mul]
          have e1 : (-p2.num) * (↑r1.den * ↑q2.den) = -(p2.num * ↑q2.den * ↑r1.den) := by
            calc (-p2.num) * (↑r1.den * ↑q2.den) = -(p2.num * (↑r1.den * ↑q2.den)) := Int.neg_mul _ _
              _ = -(p2.num * (↑q2.den * ↑r1.den)) := by rw [Int.mul_comm (↑r1.den : Int) ↑q2.den]
              _ = -(p2.num * ↑q2.den * ↑r1.den) := by rw [Int.mul_assoc]
          have e2 : q2.num * ↑r1.den * ↑p2.den = q2.num * ↑p2.den * ↑r1.den := by
            calc q2.num * ↑r1.den * ↑p2.den = q2.num * (↑r1.den * ↑p2.den) := Int.mul_assoc _ _ _
              _ = q2.num * (↑p2.den * ↑r1.den) := by rw [Int.mul_comm (↑r1.den : Int) ↑p2.den]
              _ = q2.num * ↑p2.den * ↑r1.den := (Int.mul_assoc _ _ _).symm
          rw [e1, e2]; omega
        have hbd_df1_hi : qLe df1 (qMul (qOfInt 3) p2) := by
          have hr1_le : qLe r1 (qAdd (qSub p2 q2) (qSub p2 q2)) := by
            have hpt : ∀ ω, qLe (numA ω) (qSub (indQ A ω) (gamA ω)) := by
              intro ω; unfold indQ; dsimp only [numA, gamA]; by_cases ha : A ω
              · rw [if_pos ha, if_pos ha, if_pos ha]
                cases f ω with
                | none => change qLe qZero (qSub qOne qOne); decide
                | some x =>
                  change qLe x.val (qSub qOne qZero)
                  exact qLe_trans x.property.2 (show qLe qOne (qSub qOne qZero) by decide)
              · rw [if_neg ha, if_neg ha, if_neg ha]; decide
            have hd_diff : DependsOn k (fun ω => qSub (indQ A ω) (gamA ω)) :=
              fun ω₁ ω₂ heq => by dsimp only [gamA]; rw [dep_indQ dA ω₁ ω₂ heq, dA ω₁ ω₂ heq, df ω₁ ω₂ heq]
            have hnn_diff : ∀ ω, qLe qZero (qSub (indQ A ω) (gamA ω)) := fun ω => by
              unfold indQ; dsimp only [gamA]; by_cases ha : A ω
              · rw [if_pos ha, if_pos ha]; cases f ω with | none => decide | some _ => dsimp only [cm11Gam]; decide
              · rw [if_neg ha, if_neg ha]; decide
            have h1 := coinAvgQ_mono (k := k) (fun ω => hpt (consBit false ω))
            have h2 := coinAvgFalseQ_le_two_coinAvgQ hd_diff hnn_diff
            have hsub_avg : qEq (coinAvgQ k (fun ω => qSub (indQ A ω) (gamA ω))) (qSub p2 q2) := by
              have hpt_add : ∀ ω, qEq (qAdd (qSub (indQ A ω) (gamA ω)) (gamA ω)) (indQ A ω) := fun ω => by
                unfold indQ; dsimp only [gamA]; by_cases ha : A ω
                · rw [if_pos ha, if_pos ha]; cases f ω with | none => decide | some _ => dsimp only [cm11Gam]; decide
                · rw [if_neg ha, if_neg ha]; decide
              have hsum : qEq (qAdd (coinAvgQ k (fun ω => qSub (indQ A ω) (gamA ω))) q2) p2 := by
                have hadd := qEq_symm (coinAvgQ_add (k := k) (fun ω => qSub (indQ A ω) (gamA ω)) gamA)
                have m1 := coinAvgQ_mono (k := k) (fun ω => qLe_of_qEq (hpt_add ω))
                have m2 := coinAvgQ_mono (k := k) (fun ω => qLe_of_qEq (hpt_add ω).symm)
                have heq : qEq (coinAvgQ k (fun ω => qAdd (qSub (indQ A ω) (gamA ω)) (gamA ω))) p2 := by
                  dsimp only [p2]; unfold qLe at m1 m2; unfold qEq; omega
                exact qEq_trans hadd heq
              have hs := hshift_cmp q2 p2 (coinAvgQ k (fun ω => qSub (indQ A ω) (gamA ω)))
              exact hs.1.1 (qEq_trans (qAdd_comm _ _) hsum)
            exact qLe_trans h1 (qLe_trans h2 (qLe_of_qEq (qAdd_congr hsub_avg hsub_avg)))
          have halg : qLe (qAdd (qAdd (qSub p2 q2) (qSub p2 q2)) (qMul (qOfInt 3) q2)) (qMul (qOfInt 3) p2) := by
            have hs : qEq (qAdd (qSub p2 q2) (qSub p2 q2)) (qSub (qAdd p2 p2) (qAdd q2 q2)) := hqSub_add p2 q2 p2 q2
            have h3q : qEq (qMul (qOfInt 3) q2) (qAdd (qAdd q2 q2) q2) := by
              unfold qEq qMul qAdd qOfInt; simp only [Int.ofNat_mul, Int.ofNat_one, Int.one_mul, Int.add_mul, Int.mul_assoc]; omega
            have h3p : qEq (qMul (qOfInt 3) p2) (qAdd (qAdd p2 p2) p2) := by
              unfold qEq qMul qAdd qOfInt; simp only [Int.ofNat_mul, Int.ofNat_one, Int.one_mul, Int.add_mul, Int.mul_assoc]; omega
            have hcan : qEq (qAdd (qSub (qAdd p2 p2) (qAdd q2 q2)) (qAdd (qAdd q2 q2) q2)) (qAdd (qAdd p2 p2) q2) := by
              have hsub_add_c : ∀ a b : Q, qEq (qAdd (qSub a b) b) a := fun a b => by
                unfold qEq qAdd qSub; simp only [Int.ofNat_mul, Int.add_mul, Int.sub_mul]
                have e1 : a.num * ↑b.den * ↑b.den * ↑a.den = a.num * (↑a.den * ↑b.den * ↑b.den) := by
                  rw [Int.mul_assoc a.num ↑b.den, Int.mul_assoc a.num (↑b.den * ↑b.den),
                      Int.mul_comm (↑b.den * ↑b.den) ↑a.den, ← Int.mul_assoc ↑a.den ↑b.den]
                have e2 : b.num * ↑a.den * ↑b.den * ↑a.den = b.num * (↑a.den * ↑b.den) * ↑a.den := by
                  rw [Int.mul_assoc b.num ↑a.den]
                omega
              exact qEq_trans (qEq_symm (qAdd_assoc _ _ _)) (qAdd_congr (hsub_add_c _ _) (qEq_refl q2))
            exact qLe_trans (qLe_of_qEq (qEq_trans (qAdd_congr hs h3q) hcan))
              (qLe_trans (qAdd_mono (qLe_refl _) hq2_bd.2) (qLe_of_qEq h3p.symm))
          exact qLe_trans (qAdd_mono hr1_le (qLe_refl _)) halg
        have hbd_df2_hi : qLe df2 (qMul M0.val p1) := by
          have hr1_le_M : qLe r1 (qMul M0.val p1) := by
            have hpt : ∀ ω, qLe (numA ω) (qMul M0.val (indQ A ω)) := by
              intro ω; unfold indQ; dsimp only [numA]; by_cases ha : A ω
              · rw [if_pos ha, if_pos ha]
                have hmul1 : qEq (qMul M0.val qOne) M0.val := by
                  unfold qEq qMul qOne qOfInt; simp only [Int.ofNat_mul, Int.ofNat_one, Int.mul_one]
                cases hfw : f ω with
                | none => exact qLe_trans M0.property.1 (qLe_of_qEq hmul1.symm)
                | some x =>
                  have hle := (hminmax ω ⟨ha, x, hfw⟩).2; rw [hM0, hfw] at hle
                  exact qLe_trans hle (qLe_of_qEq hmul1.symm)
              · rw [if_neg ha, if_neg ha]
                have hmul0 : qEq (qMul M0.val qZero) qZero := by unfold qEq qMul qZero qOfInt; simp only [Int.mul_zero, Int.zero_mul]
                exact qLe_of_qEq hmul0.symm
            exact qLe_trans (coinAvgQ_mono (fun ω => hpt (consBit false ω))) (qLe_of_qEq (hmul_avg_k M0.val _))
          have hsub_le : qLe (qSub r1 q2) r1 := by
            unfold qLe qSub; simp only [Int.ofNat_mul, Int.sub_mul]
            have hnn := hq2_bd.1; unfold qLe qZero qOfInt at hnn; simp only [Int.zero_mul, Int.ofNat_one, Int.mul_one] at hnn
            have hdr := qDen_pos_int r1
            have hm : 0 ≤ q2.num * ↑r1.den * ↑r1.den := Int.mul_nonneg (Int.mul_nonneg hnn (by omega)) (by omega)
            have e1 : r1.num * ↑q2.den * ↑r1.den = r1.num * (↑r1.den * ↑q2.den) := by
              rw [Int.mul_comm (↑r1.den : Int) ↑q2.den]; simp only [Int.mul_assoc]
            omega
          exact qLe_trans hsub_le hr1_le_M
        have hm0p1_nn : qLe qZero (qMul m0.val p1) :=
          qLe_trans (by decide : qLe qZero (qMul qZero qZero)) (qMul_nonneg_mono (qLe_refl _) (qLe_refl _) m0.property.1 hp1_nn)
        have hM0p1_nn : qLe qZero (qMul M0.val p1) :=
          qLe_trans (by decide : qLe qZero (qMul qZero qZero)) (qMul_nonneg_mono (qLe_refl _) (qLe_refl _) M0.property.1 hp1_nn)
        have hM0p1_le_3p2 : qLe (qMul M0.val p1) (qMul (qOfInt 3) p2) := by
          have h1 : qLe (qMul M0.val p1) p1 := by
            have h1' := qMul_nonneg_mono M0.property.1 hp1_nn M0.property.2 (qLe_refl p1)
            have e1 : qEq (qMul qOne p1) p1 := by unfold qEq qMul qOne qOfInt; simp only [Int.ofNat_mul, Int.ofNat_one, Int.one_mul]
            exact qLe_trans h1' (qLe_of_qEq e1)
          have h23 : qLe (qAdd p2 p2) (qMul (qOfInt 3) p2) := by
            unfold qLe qAdd qMul qOfInt; simp only [Int.ofNat_mul, Int.ofNat_one, Int.one_mul]
            have hnn := hp2_nn; unfold qLe qZero qOfInt at hnn; simp only [Int.zero_mul, Int.ofNat_one, Int.mul_one] at hnn
            have hd := qDen_pos_int p2
            have h2p : (p2.num * ↑p2.den + p2.num * ↑p2.den) * ↑p2.den = 2 * (p2.num * (↑p2.den * ↑p2.den)) := by
              rw [Int.add_mul]; simp only [Int.mul_assoc]; omega
            have h3p : 3 * p2.num * (↑p2.den * ↑p2.den) = 3 * (p2.num * (↑p2.den * ↑p2.den)) := Int.mul_assoc _ _ _
            have hnn2 : 0 ≤ p2.num * (↑p2.den * ↑p2.den) := Int.mul_nonneg hnn (Int.mul_nonneg (by omega) (by omega))
            omega
          exact qLe_trans h1 (qLe_trans hp1_le_2p2 h23)
        have hm0p1_le_3p2 : qLe (qMul m0.val p1) (qMul (qOfInt 3) p2) := by
          have h1 : qLe (qMul m0.val p1) p1 := by
            have h1' := qMul_nonneg_mono m0.property.1 hp1_nn m0.property.2 (qLe_refl p1)
            have e1 : qEq (qMul qOne p1) p1 := by unfold qEq qMul qOne qOfInt; simp only [Int.ofNat_mul, Int.ofNat_one, Int.one_mul]
            exact qLe_trans h1' (qLe_of_qEq e1)
          have h23 : qLe (qAdd p2 p2) (qMul (qOfInt 3) p2) := by
            unfold qLe qAdd qMul qOfInt; simp only [Int.ofNat_mul, Int.ofNat_one, Int.one_mul]
            have hnn := hp2_nn; unfold qLe qZero qOfInt at hnn; simp only [Int.zero_mul, Int.ofNat_one, Int.mul_one] at hnn
            have hd := qDen_pos_int p2
            have h2p : (p2.num * ↑p2.den + p2.num * ↑p2.den) * ↑p2.den = 2 * (p2.num * (↑p2.den * ↑p2.den)) := by
              rw [Int.add_mul]; simp only [Int.mul_assoc]; omega
            have h3p : 3 * p2.num * (↑p2.den * ↑p2.den) = 3 * (p2.num * (↑p2.den * ↑p2.den)) := Int.mul_assoc _ _ _
            have hnn2 : 0 ≤ p2.num * (↑p2.den * ↑p2.den) := Int.mul_nonneg hnn (Int.mul_nonneg (by omega) (by omega))
            omega
          exact qLe_trans h1 (qLe_trans hp1_le_2p2 h23)
        have hnp2_le0 : qLe (qSub qZero p2) qZero := by
          unfold qLe at hp2_nn ⊢; unfold qSub; unfold qZero qOfInt at hp2_nn ⊢
          simp only [Int.ofNat_mul, Int.ofNat_one, Int.mul_one, Int.zero_mul, Int.zero_sub] at hp2_nn ⊢; omega
        have hp2_zero_collapses : qEq p2 qZero → qEq df1 qZero ∧ qEq df2 qZero := by
          intro hp20
          have hq20 : qEq q2 qZero := by
            have l1 := hq2_bd.1; have l2 := qLe_trans hq2_bd.2 (qLe_of_qEq hp20)
            unfold qLe at l1 l2; unfold qEq; omega
          have hp10 : qEq p1 qZero := by
            have l1 := hp1_nn; have l2 := qLe_trans hp1_le_2p2 (qLe_of_qEq (qEq_trans (qAdd_congr hp20 hp20) (qAdd_zero_right qZero)))
            unfold qLe at l1 l2; unfold qEq; omega
          have hr10 : qEq r1 qZero := by
            have hle1 : qLe r1 p1 := by
              apply coinAvgQ_mono; intro ω; unfold indQ; dsimp only [numA]; by_cases ha : A (consBit false ω)
              · rw [if_pos ha, if_pos ha]; cases f (consBit false ω) with | none => decide | some x => exact x.property.2
              · rw [if_neg ha, if_neg ha]; exact qLe_refl qZero
            have l1 := hr1_nn; have l2 := qLe_trans hle1 (qLe_of_qEq hp10)
            unfold qLe at l1 l2; unfold qEq; omega
          exact ⟨qEq_trans (qAdd_congr hr10 (qEq_trans (qMul3_congr hq20) (show qEq (qMul (qOfInt 3) qZero) qZero by decide))) (qAdd_zero_right qZero),
                 qEq_trans (qSub_congr hr10 hq20) (show qEq (qSub qZero qZero) qZero by decide)⟩
        constructor
        · intro hall
          have p_m0 := (hR_to_pair _ _ _ (hU_const_some m0).1 (hU_const_some m0).2).1.1 (by rw [← hm0]; exact hall smin hminA.1)
          have p_g  := (hR_to_pair _ _ _ hU_const_none.1 hU_const_none.2).1.1 (by rw [← hsγN]; exact hall sγ hsγA)
          apply (hR_to_pair _ _ _ hU_fAh.1 hU_fAh.2).1.2
          rcases p_m0 with ⟨_, em2⟩ | ⟨lm1, _⟩ <;> rcases p_g with ⟨eg1, eg2⟩ | ⟨_, lg2⟩
          · have hle0 : qLe qZero (qSub qZero p2) := qLe_trans hm0p1_nn (qLe_of_qEq (qEq_trans em2 eg2.symm))
            have hp20 : qEq p2 qZero := by
              unfold qLe at hle0 hp2_nn; unfold qSub at hle0; unfold qZero qOfInt at hle0 hp2_nn; unfold qEq qZero qOfInt
              simp only [Int.ofNat_mul, Int.ofNat_one, Int.mul_one, Int.zero_mul, Int.zero_sub] at hle0 hp2_nn ⊢; omega
            have hcol := hp2_zero_collapses hp20
            have h3p20 : qEq (qMul (qOfInt 3) p2) qZero := qEq_trans (qMul3_congr hp20) (by decide)
            have hnp20 : qEq (qSub qZero p2) qZero := qEq_trans (qSub_congr (qEq_refl qZero) hp20) (by decide)
            exact Or.inl ⟨qEq_trans hcol.1 (qEq_trans h3p20.symm eg1), qEq_trans hcol.2 (qEq_trans hnp20.symm eg2)⟩
          · exact False.elim ((qLt_iff_not_qLe _ _).1 (qLt_of_le_of_lt (qLe_trans hm0p1_nn (qLe_of_qEq em2)) lg2) hnp2_le0)
          · exact False.elim ((qLt_iff_not_qLe _ _).1 (qLt_of_le_of_lt (qLe_of_qEq eg1) lm1) hm0p1_le_3p2)
          · exact Or.inr ⟨qLt_of_lt_of_le lm1 hbd_df1_lo, qLt_of_lt_of_le lg2 hbd_df2_lo⟩
        · intro hall
          have p_M0 := (hR_to_pair _ _ _ (hU_const_some M0).1 (hU_const_some M0).2).2.1 (by rw [← hM0]; exact hall smax hmaxA.1)
          have p_g  := (hR_to_pair _ _ _ hU_const_none.1 hU_const_none.2).2.1 (by rw [← hsγN]; exact hall sγ hsγA)
          apply (hR_to_pair _ _ _ hU_fAh.1 hU_fAh.2).2.2
          rcases p_M0 with ⟨eM1, eM2⟩ | ⟨_, lM2⟩ <;> rcases p_g with ⟨eg1, eg2⟩ | ⟨lg1, _⟩
          · have hle0 : qLe qZero (qSub qZero p2) := qLe_trans hM0p1_nn (qLe_of_qEq (qEq_trans eM2.symm eg2))
            have hp20 : qEq p2 qZero := by
              unfold qLe at hle0 hp2_nn; unfold qSub at hle0; unfold qZero qOfInt at hle0 hp2_nn; unfold qEq qZero qOfInt
              simp only [Int.ofNat_mul, Int.ofNat_one, Int.mul_one, Int.zero_mul, Int.zero_sub] at hle0 hp2_nn ⊢; omega
            have hcol := hp2_zero_collapses hp20
            have h3p20 : qEq (qMul (qOfInt 3) p2) qZero := qEq_trans (qMul3_congr hp20) (by decide)
            have hnp20 : qEq (qSub qZero p2) qZero := qEq_trans (qSub_congr (qEq_refl qZero) hp20) (by decide)
            exact Or.inl ⟨qEq_trans eg1 (qEq_trans h3p20 hcol.1.symm), qEq_trans eg2 (qEq_trans hnp20 hcol.2.symm)⟩
          · exact False.elim ((qLt_iff_not_qLe _ _).1 (qLt_of_lt_of_le lg1 (qLe_of_qEq eM1)) hM0p1_le_3p2)
          · exact False.elim ((qLt_iff_not_qLe _ _).1 (qLt_of_le_of_lt hM0p1_nn (qLt_of_lt_of_le lM2 (qLe_of_qEq eg2))) hnp2_le0)
          · exact Or.inr ⟨qLt_of_le_of_lt hbd_df1_hi lg1, qLt_of_le_of_lt hbd_df2_hi lM2⟩
      · have hq2_zero : qEq q2 qZero := by
          have hall0 : ∀ ω, gamA ω = qZero := fun ω => by
            dsimp only [gamA]; by_cases ha : A ω
            · rw [if_pos ha]; cases hfw : f ω with
              | none => exact False.elim (hhas_none ⟨ω, ha, hfw⟩)
              | some _ => rfl
            · rw [if_neg ha]
          have : gamA = (fun _ => qZero) := funext hall0
          dsimp only [q2]; rw [this]; exact coinAvgQ_const k qZero
        have hdf1_r1 : qEq df1 r1 := qEq_trans (qAdd_congr (qEq_refl r1) (qEq_trans (qMul3_congr hq2_zero) (show qEq (qMul (qOfInt 3) qZero) qZero by decide))) (qAdd_zero_right r1)
        have hdf2_r1 : qEq df2 r1 := qEq_trans (qSub_congr (qEq_refl r1) hq2_zero) (by
          unfold qEq qSub qZero qOfInt; simp only [Int.ofNat_mul, Int.ofNat_one, Int.mul_one, Int.zero_mul, Int.sub_zero])
        have hr1_lo : qLe (qMul m0.val p1) r1 := by
          have hpt : ∀ ω, qLe (qMul m0.val (indQ A ω)) (numA ω) := fun ω => by
            unfold indQ; dsimp only [numA]; by_cases ha : A ω
            · rw [if_pos ha, if_pos ha]
              cases hfw : f ω with
              | none => exact False.elim (hhas_none ⟨ω, ha, hfw⟩)
              | some x =>
                have hmul1 : qEq (qMul m0.val qOne) m0.val := by unfold qEq qMul qOne qOfInt; simp only [Int.ofNat_mul, Int.ofNat_one, Int.mul_one]
                have hle := (hminmax ω ⟨ha, x, hfw⟩).1; rw [hm0, hfw] at hle
                exact qLe_trans (qLe_of_qEq hmul1) hle
            · rw [if_neg ha, if_neg ha]
              exact qLe_of_qEq (by unfold qEq qMul qZero qOfInt; simp only [Int.mul_zero, Int.zero_mul])
          exact qLe_trans (qLe_of_qEq (hmul_avg_k m0.val _).symm) (coinAvgQ_mono (fun ω => hpt (consBit false ω)))
        have hr1_hi : qLe r1 (qMul M0.val p1) := by
          have hpt : ∀ ω, qLe (numA ω) (qMul M0.val (indQ A ω)) := fun ω => by
            unfold indQ; dsimp only [numA]; by_cases ha : A ω
            · rw [if_pos ha, if_pos ha]
              cases hfw : f ω with
              | none => exact False.elim (hhas_none ⟨ω, ha, hfw⟩)
              | some x =>
                have hmul1 : qEq (qMul M0.val qOne) M0.val := by unfold qEq qMul qOne qOfInt; simp only [Int.ofNat_mul, Int.ofNat_one, Int.mul_one]
                have hle := (hminmax ω ⟨ha, x, hfw⟩).2; rw [hM0, hfw] at hle
                exact qLe_trans hle (qLe_of_qEq hmul1.symm)
            · rw [if_neg ha, if_neg ha]
              exact qLe_of_qEq (qEq_symm (by unfold qEq qMul qZero qOfInt; simp only [Int.mul_zero, Int.zero_mul]))
          exact qLe_trans (coinAvgQ_mono (fun ω => hpt (consBit false ω))) (qLe_of_qEq (hmul_avg_k M0.val _))
        constructor
        · intro hall
          have p_m0 := (hR_to_pair _ _ _ (hU_const_some m0).1 (hU_const_some m0).2).1.1 (by rw [← hm0]; exact hall smin hminA.1)
          apply (hR_to_pair _ _ _ hU_fAh.1 hU_fAh.2).1.2
          rcases p_m0 with ⟨em1, em2⟩ | ⟨lm1, lm2⟩
          · by_cases heq : qEq (qMul m0.val p1) r1
            · exact Or.inl ⟨qEq_trans hdf1_r1 (qEq_trans heq.symm em1), qEq_trans hdf2_r1 (qEq_trans heq.symm em2)⟩
            · have hlt : qLt (qMul m0.val p1) r1 := by unfold qLe at hr1_lo; unfold qEq at heq; unfold qLt; omega
              exact Or.inr ⟨qLt_of_le_of_lt (qLe_of_qEq em1.symm) (qLt_of_lt_of_le hlt (qLe_of_qEq hdf1_r1.symm)),
                            qLt_of_le_of_lt (qLe_of_qEq em2.symm) (qLt_of_lt_of_le hlt (qLe_of_qEq hdf2_r1.symm))⟩
          · exact Or.inr ⟨qLt_of_lt_of_le lm1 (qLe_trans hr1_lo (qLe_of_qEq hdf1_r1.symm)),
                          qLt_of_lt_of_le lm2 (qLe_trans hr1_lo (qLe_of_qEq hdf2_r1.symm))⟩
        · intro hall
          have p_M0 := (hR_to_pair _ _ _ (hU_const_some M0).1 (hU_const_some M0).2).2.1 (by rw [← hM0]; exact hall smax hmaxA.1)
          apply (hR_to_pair _ _ _ hU_fAh.1 hU_fAh.2).2.2
          rcases p_M0 with ⟨eM1, eM2⟩ | ⟨lM1, lM2⟩
          · by_cases heq : qEq r1 (qMul M0.val p1)
            · exact Or.inl ⟨qEq_trans eM1 (qEq_trans heq.symm hdf1_r1.symm), qEq_trans eM2 (qEq_trans heq.symm hdf2_r1.symm)⟩
            · have hlt : qLt r1 (qMul M0.val p1) := by unfold qLe at hr1_hi; unfold qEq at heq; unfold qLt; omega
              exact Or.inr ⟨qLt_of_le_of_lt (qLe_of_qEq hdf1_r1) (qLt_of_lt_of_le hlt (qLe_of_qEq eM1.symm)),
                            qLt_of_le_of_lt (qLe_of_qEq hdf2_r1) (qLt_of_lt_of_le hlt (qLe_of_qEq eM2.symm))⟩
          · exact Or.inr ⟨qLt_of_le_of_lt (qLe_trans (qLe_of_qEq hdf1_r1) hr1_hi) lM1,
                          qLt_of_le_of_lt (qLe_trans (qLe_of_qEq hdf2_r1) hr1_hi) lM2⟩
    · have heq : W.splice (W.constAct (f ω0)) A h = W.splice f A h := funext (fun ω => by
        by_cases ha : A ω
        · rw [W.splice_pos _ _ _ ha, W.splice_pos _ _ _ ha]
          have h1 : f ω0 = none := by cases h0 : f ω0 with | none => rfl | some x => exact False.elim (hhas_some ⟨ω0, hω0, x, h0⟩)
          have h2 : f ω = none := by cases h' : f ω with | none => rfl | some x => exact False.elim (hhas_some ⟨ω, ha, x, h'⟩)
          rw [h1, h2]; rfl
        · rw [W.splice_neg _ _ _ ha, W.splice_neg _ _ _ ha])
      exact ⟨fun hall => by have hr := hall ω0 hω0; rw [heq] at hr; exact hr,
             fun hall => by have hr := hall ω0 hω0; rw [heq] at hr; exact hr⟩
  have h7sav : W.Savage_P7 R := fun f g A hf hg hA hne => by
    have hm := h7_master f g f A hf hg hf hA hne
    have hff : W.splice f A f = f := funext (fun ω => by
      by_cases ha : A ω
      · rw [W.splice_pos _ _ _ ha]
      · rw [W.splice_neg _ _ _ ha])
    rw [hff] at hm; exact hm
  have h7cond : W.Savage_P7_Cond R := fun f g h A hf hg hh hA hne =>
    ⟨(h7_master f (W.splice g A h) h A hf (W.isAct_splice hg hh hA) hh hA hne).1,
     (h7_master g (W.splice f A h) h A hg (W.isAct_splice hf hh hA) hh hA hne).2⟩
  have h7sw : W.P7_GSW R := fun f g A hf hg hA hne _ => h7sav f g A hf hg hA hne
  have h3a : W.P3a_WeakMono R := by
    intro A f α β hA hf hαβ
    let g := W.splice (W.constAct α) A (W.constAct β)
    have hg : W.isAct g := W.isAct_splice (W.const_act α) (W.const_act β) hA
    have hbet : R g (W.constAct β) :=
      (h7sav g (W.constAct β) (fun _ => True) hg (W.const_act β) W.ev_univ ⟨W.s0, trivial⟩).1 (fun s _ => by
        rw [W.splice_eq_left]; dsimp only [g]
        by_cases ha : A s
        · rw [W.splice_pos _ _ _ ha]; exact hαβ
        · rw [W.splice_neg _ _ _ ha]; exact hrefl _ (W.const_act β))
    have hβeq : W.constAct β = W.splice (W.constAct β) A (W.constAct β) := by
      funext s; by_cases ha : A s
      · rw [W.splice_pos _ _ _ ha]
      · rw [W.splice_neg _ _ _ ha]
    rw [hβeq] at hbet
    exact (h2 A (W.constAct α) (W.constAct β) (W.constAct β) f hA
      (W.const_act α) (W.const_act β) (W.const_act β) hf).1 hbet
  have hnotCC : ¬ W.P1_ConstComplete R := by
    intro hcc
    cases hcc none (some quZero) with
    | inl h => rcases (hcPref_iff _ _).1 h with ⟨_, h0⟩ | ⟨_, _, h0, _, _⟩ <;> cases h0
    | inr h => rcases (hcPref_iff _ _).1 h with ⟨h0, _⟩ | ⟨_, _, _, h0, _⟩ <;> cases h0
  let A : CoinSpace → Prop := fun ω => ω 0 = true
  have hA : W.isEvent A := ⟨1, fun ω₁ ω₂ h => by dsimp only [A]; rw [h 0 Nat.zero_lt_one]⟩
  have hAnn : ¬ W.Savage_IsNull R A := by
    intro hnull
    have hind := hnull (W.constAct none) (W.constAct (some quZero)) (W.constAct (some quZero))
      (W.const_act _) (W.const_act _) (W.const_act _)
    let f1 := W.splice (W.constAct none) A (W.constAct (some quZero))
    have df1 : DependsOn 1 f1 := dep_mono (dep_splice (dep_const _) (dep_const _) (fun ω₁ ω₂ h => by dsimp only [A]; rw [h 0 Nat.zero_lt_one]))
      (Nat.max_le.2 ⟨Nat.zero_le _, Nat.max_le.2 ⟨Nat.zero_le _, Nat.le_refl _⟩⟩)
    have hU1_f1 : qEq (valCM11_1 f1) ⟨3, 2, by omega⟩ := by
      have hv := valCM11_1_eq df1
      have eNum : (fun ω => cm11Num (f1 (consBit false ω))) = (fun _ => qZero) := funext (fun ω => by
        dsimp only [f1]; rw [W.splice_neg _ _ _ (show ¬ A (consBit false ω) from Bool.false_ne_true)]; rfl)
      have h0 : qEq (coinAvgFalseQ 1 (fun ω => cm11Num (f1 ω))) qZero := by
        unfold coinAvgFalseQ; rw [eNum]; exact coinAvgQ_const 1 qZero
      have h1 : qEq (coinAvgQ 1 (fun ω => cm11Gam (f1 ω))) qHalf := by
        unfold coinAvgQ coinSumQ allPrefixes listSumQ; simp only [List.map, List.append]
        have p0 : f1 (consBit false (fun _ => false)) = some quZero := W.splice_neg _ _ _ Bool.false_ne_true
        have p1 : f1 (consBit true (fun _ => false)) = none := W.splice_pos _ _ _ rfl
        rw [p0, p1]; unfold cm11Gam qEq qDivPow2 qAdd qZero qOne qHalf qOfInt pow2; decide
      exact qEq_trans hv (qEq_trans (qAdd_congr h0 (qMul3_congr h1)) (by decide))
    have h0eq : W.splice (W.constAct (some quZero)) A (W.constAct (some quZero)) = W.constAct (some quZero) := by
      funext ω; by_cases ha : A ω
      · rw [W.splice_pos _ _ _ ha]
      · rw [W.splice_neg _ _ _ ha]
    have hU1_0 : qEq (valCM11_1 (W.constAct (some quZero))) qZero := (hval_some quZero).1
    have hU2_0 : qEq (valCM11_2 (W.constAct (some quZero))) qZero := (hval_some quZero).2
    have hU2_f1 : qEq (valCM11_2 f1) ⟨-1, 2, by omega⟩ := by
      have hv := valCM11_2_eq df1
      have eNum : (fun ω => cm11Num (f1 (consBit false ω))) = (fun _ => qZero) := funext (fun ω => by
        dsimp only [f1]; rw [W.splice_neg _ _ _ (show ¬ A (consBit false ω) from Bool.false_ne_true)]; rfl)
      have h0 : qEq (coinAvgFalseQ 1 (fun ω => cm11Num (f1 ω))) qZero := by
        unfold coinAvgFalseQ; rw [eNum]; exact coinAvgQ_const 1 qZero
      have h1 : qEq (coinAvgQ 1 (fun ω => cm11Gam (f1 ω))) qHalf := by
        unfold coinAvgQ coinSumQ allPrefixes listSumQ; simp only [List.map, List.append]
        have p0 : f1 (consBit false (fun _ => false)) = some quZero := W.splice_neg _ _ _ Bool.false_ne_true
        have p1 : f1 (consBit true (fun _ => false)) = none := W.splice_pos _ _ _ rfl
        rw [p0, p1]; unfold cm11Gam qEq qDivPow2 qAdd qZero qOne qHalf qOfInt pow2; decide
      exact qEq_trans hv (qEq_trans (qSub_congr h0 h1) (by decide))
    rw [h0eq] at hind
    rcases hind.1 with ⟨e1, _⟩ | ⟨_, l2⟩
    · have hbad := qEq_trans hU1_f1.symm (qEq_trans e1 hU1_0)
      exact absurd hbad (by decide)
    · have hbad := qLt_of_le_of_lt (qLe_of_qEq hU2_0.symm) (qLt_of_lt_of_le l2 (qLe_of_qEq hU2_f1))
      exact absurd hbad (by decide)
  have hbet : R (W.splice (W.constAct (some quZero)) A (W.constAct (some quZero)))
                (W.splice (W.constAct (some quOne)) A (W.constAct (some quZero))) := by
    let f1 := W.splice (W.constAct (some quOne)) A (W.constAct (some quZero))
    have df1 : DependsOn 1 f1 := dep_mono (dep_splice (dep_const _) (dep_const _) (fun ω₁ ω₂ h => by dsimp only [A]; rw [h 0 Nat.zero_lt_one]))
      (Nat.max_le.2 ⟨Nat.zero_le _, Nat.max_le.2 ⟨Nat.zero_le _, Nat.le_refl _⟩⟩)
    have h0eq : W.splice (W.constAct (some quZero)) A (W.constAct (some quZero)) = W.constAct (some quZero) := by
      funext ω; by_cases ha : A ω
      · rw [W.splice_pos _ _ _ ha]
      · rw [W.splice_neg _ _ _ ha]
    have eNum : (fun ω => cm11Num (f1 (consBit false ω))) = (fun _ => qZero) := funext (fun ω => by
      dsimp only [f1]; rw [W.splice_neg _ _ _ (show ¬ A (consBit false ω) from Bool.false_ne_true)]; rfl)
    have eGam : (fun ω => cm11Gam (f1 ω)) = (fun _ => qZero) := funext (fun ω => by
      dsimp only [f1]; by_cases ha : A ω
      · rw [W.splice_pos _ _ _ ha]; rfl
      · rw [W.splice_neg _ _ _ ha]; rfl)
    have hU1_f1 : qEq (valCM11_1 f1) qZero := by
      have hv := valCM11_1_eq df1; unfold coinAvgFalseQ at hv
      have hn : coinAvgQ 1 (fun ω => cm11Num (f1 (consBit false ω))) = coinAvgQ 1 (fun _ => qZero) := congrArg (coinAvgQ 1) eNum
      have hg : coinAvgQ 1 (fun ω => cm11Gam (f1 ω)) = coinAvgQ 1 (fun _ => qZero) := congrArg (coinAvgQ 1) eGam
      rw [hn, hg] at hv
      exact qEq_trans hv (qEq_trans (qAdd_congr (coinAvgQ_const 1 qZero) (qEq_trans (qMul3_congr (coinAvgQ_const 1 qZero)) (show qEq (qMul (qOfInt 3) qZero) qZero by decide))) (qAdd_zero_right qZero))
    have hU2_f1 : qEq (valCM11_2 f1) qZero := by
      have hv := valCM11_2_eq df1; unfold coinAvgFalseQ at hv
      have hn : coinAvgQ 1 (fun ω => cm11Num (f1 (consBit false ω))) = coinAvgQ 1 (fun _ => qZero) := congrArg (coinAvgQ 1) eNum
      have hg : coinAvgQ 1 (fun ω => cm11Gam (f1 ω)) = coinAvgQ 1 (fun _ => qZero) := congrArg (coinAvgQ 1) eGam
      rw [hn, hg] at hv
      exact qEq_trans hv (qEq_trans (qSub_congr (coinAvgQ_const 1 qZero) (coinAvgQ_const 1 qZero)) (show qEq (qSub qZero qZero) qZero by decide))
    rw [h0eq]
    exact Or.inl ⟨qEq_trans (hval_some quZero).1 hU1_f1.symm, qEq_trans (hval_some quZero).2 hU2_f1.symm⟩
  have hnot3b : ¬ W.Savage_P3b R := by
    intro h3b
    have h := h3b A (W.constAct (some quZero)) (some quZero) (some quOne) hA hAnn (W.const_act _) hbet
    rcases (hcPref_iff _ _).1 h with ⟨h0, _⟩ | ⟨_, _, h1, h2, hle⟩
    · cases h0
    · cases h1; cases h2; exact absurd hle (by decide)
  have hnot3bs : ¬ W.Savage_P3b_StrictForm R := by
    intro h3bs
    have hst := h3bs A (W.constAct (some quZero)) (some quOne) (some quZero) hA hAnn (W.const_act _)
      ((hcStrict_iff _ _).2 ⟨quOne, quZero, rfl, rfl, by decide⟩)
    exact hst.2 hbet
  exact ⟨W, R, hrefl, htr, h2, h4, h4s, h53, h6, h7sav, h7cond, h7sw, h3a, hnotCC, hnot3b, hnot3bs⟩

end SarinWakkerAxioms

/-! ## Part VII: Machine-Checked Axiom Audit (`#print axioms`) -/

#print axioms SarinWakkerAxioms.SWSpace.P3a_from_preorder_P4_P5three_P7step3
#print axioms SarinWakkerAxioms.SWSpace.P3b_strict_from_preorder_P2_P4_P5three_P7step3
#print axioms SarinWakkerAxioms.SWSpace.P3_redundant_in_SW92
#print axioms SarinWakkerAxioms.P3_not_redundant_two_conseq
#print axioms SarinWakkerAxioms.countermodel_drop_P1
#print axioms SarinWakkerAxioms.countermodel_drop_P2
#print axioms SarinWakkerAxioms.countermodel_drop_P4
#print axioms SarinWakkerAxioms.countermodel_drop_P5
#print axioms SarinWakkerAxioms.countermodel_drop_P6
#print axioms SarinWakkerAxioms.countermodel_drop_P7
#print axioms SarinWakkerAxioms.SWSpace.P5w_implies_P5_under_P1_P7
#print axioms SarinWakkerAxioms.SWSpace.ePref_ge_empty_of_P7w
#print axioms SarinWakkerAxioms.SWSpace.ePref_le_univ_of_P7w
#print axioms SarinWakkerAxioms.SWSpace.P7_for_UA_target_of_P7w
#print axioms SarinWakkerAxioms.SWSpace.P3_UA_of_P7w
#print axioms SarinWakkerAxioms.SWSpace.P7_and_P3_of_P7w_and_uaEquiv
#print axioms SarinWakkerAxioms.SWSpace.P7_of_P7w_and_orderDense
#print axioms SarinWakkerAxioms.countermodel_P7w_strictly_weaker_and_P5w_boundary
#print axioms SarinWakkerAxioms.countermodel_P5w_three_acts_not_P5_three_conseq
#print axioms SarinWakkerAxioms.countermodel_drop_P1_Trans_breaks_P3
#print axioms SarinWakkerAxioms.SWSpace.Savage_P3_of_complete_no_trans
#print axioms SarinWakkerAxioms.countermodel_Savage_drop_Complete_breaks_P3b
#print axioms SarinWakkerAxioms.SWSpace.two_conseq_prob_calibrated_suff
#print axioms SarinWakkerAxioms.SWSpace.two_conseq_qual_prob_and_fine_on_UA
#print axioms SarinWakkerAxioms.SWSpace.MS_P3_of_constComplete_indiffSub
#print axioms SarinWakkerAxioms.SWSpace.Gilboa_P2_com_tautology_on_bool
#print axioms SarinWakkerAxioms.P3_not_redundant_two_conseq_with_Gilboa_P2com
#print axioms SarinWakkerAxioms.gilboa_5pair_comonotonic_STP_fails_for_unanimity_CEU
#print axioms SarinWakkerAxioms.countermodel_MS_indiffSub_independent
#print axioms SarinWakkerAxioms.SWSpace.Savage_P3_of_constComplete_no_trans
#print axioms SarinWakkerAxioms.SWSpace.Savage_P3b_strict_of_preorder_connected
#print axioms SarinWakkerAxioms.countermodel_Savage_with_P6_drop_Complete_breaks_P3b
