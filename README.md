# Replication Package: Non-Separable Rationality

**Paper:** *Non-Separable Rationality: Cardinality Phase Transitions, Order-Theoretic Duality, and Minimal Axiomatizations of Ambiguous Choice*  
**Author:** Chunhei Kwong (The Chinese University of Hong Kong)  
**ORCID:** [0009-0008-8140-2162](https://orcid.org/0009-0008-8140-2162)  
**Contact:** `1155235542@link.cuhk.edu.hk`

---

## Overview

This repository contains the standalone, zero-dependency **Lean 4** formalization (`SarinWakkerAxioms.lean`, 9,513 lines, 32 audited theorems) accompanying the paper. Every audited declaration compiles directly from Lean 4's core kernel without Mathlib or any external packages, depending solely on Lean's three standard logical axioms (`propext`, `Classical.choice`, `Quot.sound`), with **zero errors**, **zero warnings**, and **zero `sorryAx`**.

### Scope of Machine Verification
- **Machine-verified in Lean 4 (32 audited theorems):** All algebraic implications, cardinality phase-transition constructions (including the full sufficiency direction and qualitative-probability/fineness core of Theorem 2), granular order-theoretic duality theorems and countermodels (including CM9, CM10, and the atomless coin-space version of CM11 with full Savage P6), cross-model taxonomy theorems (Machina–Schmeidler 1992 with CM12, and Gilboa 1987 with Remark 1's 5-pair comonotonicity boundary), strict mutual independence of $\mathcal{S}_6$ (CM1–CM6), act-level nontriviality boundaries (CM7–CM8), and telescoping P6–P2 recovery under strict-premise dominance $\mathrm{P7}^w$ (Theorem 7).
- **Analytic proofs in the paper:** Real-analytic measure extensions on Borel $\sigma$-algebras (invoking Fishburn 1970 Theorem 14.2 in Theorem 2's necessity step, Sarin & Wakker 1992 Appendix A1 in Corollary 1, and Appendix A.1–A.5 on $([0,1], \mathcal{B}([0,1]), \lambda)$ and $\mathbb{N}\times[0,1]$) are proved analytically in the manuscript.

---

## Quick Verification (One Command)

### 1. Install Lean 4.10.0
Install `elan` (the official Lean version manager) from [https://github.com/leanprover/elan](https://github.com/leanprover/elan), then select Lean `4.10.0`:

```bash
elan toolchain install leanprover/lean4:v4.10.0
```

Alternatively, download the standalone `lean-4.10.0` binary directly from [Lean 4 Releases (v4.10.0)](https://github.com/leanprover/lean4/releases/tag/v4.10.0).

### 2. Run the Full Verification and Axiom Audit

```bash
lean SarinWakkerAxioms.lean
```

(Or explicitly with elan: `lean +leanprover/lean4:v4.10.0 SarinWakkerAxioms.lean`.)

### 3. Expected Output
- **Runtime:** ~2–4 minutes on a standard laptop CPU (single-file kernel check including exhaustive kernel verification of all 5,832 triples in Countermodel 9).
- **Exit code:** `0`
- **Diagnostics:** `0 errors`, `0 warnings`
- **Axiom audit (`#print axioms`):** 32 lines printed to stdout, every single one reporting exclusively:
  ```text
  [propext, Classical.choice, Quot.sound]
  ```
  with **zero occurrences of `sorryAx`**.

---

## Correspondence Between Paper Results and Lean 4 Declarations

| Paper Result | Lean 4 Declaration (`SarinWakkerAxioms.lean`) |
| --- | --- |
| Thm. 1(a) — Model-independent P3a | `SWSpace.P3a_from_preorder_P4_P5three_P7step3` |
| Thm. 1(b) — Strict-form P3b (no completeness/P6) | `SWSpace.P3b_strict_from_preorder_P2_P4_P5three_P7step3` |
| Thm. 1(c) — Full P3 redundancy in SW92 | `SWSpace.P3_redundant_in_SW92` |
| Thm. 2 ($\Leftarrow$) — Probability-calibrated sufficiency | `SWSpace.two_conseq_prob_calibrated_suff` |
| Thm. 2 ($\Rightarrow$) — Qualitative probability & fineness on UA | `SWSpace.two_conseq_qual_prob_and_fine_on_UA` |
| Ex. 1 — Polynomial non-monotonic capacity $\psi$ ($|\mathcal{C}/{\sim}|=2$) | `P3_not_redundant_two_conseq` |
| Thm. 3(a) — Hartmann (2020) under full completeness | `SWSpace.Savage_P3_of_complete_no_trans` |
| Thm. 3(a) — Sharpened Hartmann under consequence completeness | `SWSpace.Savage_P3_of_constComplete_no_trans` |
| Thm. 3(b) — Consequence connectedness eliminates completeness | `SWSpace.Savage_P3b_strict_of_preorder_connected` |
| Thm. 3(c) — CM10 (finite 2-state SEU without completeness) | `countermodel_Savage_drop_Complete_breaks_P3b` |
| Thm. 3(c) — CM11 (atomless SEU + full P6 without completeness) | `countermodel_Savage_with_P6_drop_Complete_breaks_P3b` |
| Thm. 3(e) — CM9 (27-act cycle: CEU needs transitivity) | `countermodel_drop_P1_Trans_breaks_P3` |
| Thm. 4(a)–(b) — Machina–Schmeidler (1992) P3 redundancy | `SWSpace.MS_P3_of_constComplete_indiffSub` |
| Thm. 4(c) — CM12 (strict independence of `IndiffSub`) | `countermodel_MS_indiffSub_independent` |
| Thm. 5(a) — Gilboa (1987) 6-pair $\mathrm{P2}^{\mathrm{com}}$ tautology at $|\mathcal{C}/{\sim}|=2$ | `SWSpace.Gilboa_P2_com_tautology_on_bool` |
| Thm. 5(b) — Polynomial $\psi$ satisfies $\mathrm{P2}^{\mathrm{com}}$ & breaks P3a | `P3_not_redundant_two_conseq_with_Gilboa_P2com` |
| Rem. 1 — 5-of-6-pair comonotonic STP fails for unanimity CEU | `gilboa_5pair_comonotonic_STP_fails_for_unanimity_CEU` |
| Thm. 6 — CM1 ($\neg\mathrm{P1}_c$) | `countermodel_drop_P1` |
| Thm. 6 — CM2 ($\neg\mathrm{P2}$) | `countermodel_drop_P2` |
| Thm. 6 — CM3 ($\neg\mathrm{P4}$) | `countermodel_drop_P4` |
| Thm. 6 — CM4 ($\neg\mathrm{P5}$) | `countermodel_drop_P5` |
| Thm. 6 — CM5 ($\neg\mathrm{P6}$) | `countermodel_drop_P6` |
| Thm. 6 — CM6 ($\neg\mathrm{P7}$, tail-jump) | `countermodel_drop_P7` |
| Prop. 1(a) — $\mathrm{P5}^w \Rightarrow \mathrm{P5}$ under P1 + P7 | `SWSpace.P5w_implies_P5_under_P1_P7` |
| Prop. 1(b) — CM8 ($\mathrm{P5}^w_{\ge 3} \not\Rightarrow \mathrm{P5}_{\ge 3}$) | `countermodel_P5w_three_acts_not_P5_three_conseq` |
| Prop. 1(c) — CM7 ($\mathrm{P7}^w$ boundary & $\mathrm{P5}^w \not\Rightarrow \mathrm{P5}$) | `countermodel_P7w_strictly_weaker_and_P5w_boundary` |
| Thm. 7(a) — Global event bounds under $\mathrm{P7}^w$ (2 theorems) | `SWSpace.ePref_ge_empty_of_P7w`, `SWSpace.ePref_le_univ_of_P7w` |
| Thm. 7(b) — Full weak-premise P7 for UA-equivalent targets | `SWSpace.P7_for_UA_target_of_P7w` |
| Thm. 7(c) — Full P3 on unambiguous acts under $\mathrm{P7}^w$ | `SWSpace.P3_UA_of_P7w` |
| Thm. 7(d) — Direct global recovery (2 theorems) | `SWSpace.P7_and_P3_of_P7w_and_uaEquiv`, `SWSpace.P7_of_P7w_and_orderDense` |

---

## License

Released under the [MIT License](LICENSE).
