# Freiman $3k - 4$, Vosper, Kneser, Multivariate Nullstellensatz, Chevalley–Warning, Ruzsa Modeling, All-Prime Affine Ovals & Positional-Game Phase Inversions in Zero-Mathlib Lean 4

**Author:** Alexander Stephen Donahue (`Independent Researcher, Spokane, Washington, USA`)  
**ORCID:** [`0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648)  
**Repository:** [`0thernes/erdos-142-freiman3k4-vosper-nullstellensatz-and-ruzsa-modeling`](https://github.com/0thernes/erdos-142-freiman3k4-vosper-nullstellensatz-and-ruzsa-modeling)  
**Toolchain:** `leanprover/lean4:v4.36.0` (100% zero-Mathlib, `autoImplicit = false`, `warningAsError = true`)  
**License:** Code (`*.lean`, `scripts/`, `.github/`): `Apache-2.0`; Manuscripts & docs (`paper/`, `dist/`, `*.md`): `CC-BY-4.0`.

> **Epistemic Status & Transparency Notice:**  
> - **Not peer reviewed.** Formalization architecture, proof engineering, certificate generation, and manuscript drafting were AI-assisted and independently machine-checked by the Lean `v4.36.0` kernel, `lake env leanchecker --fresh`, and an AST-audited zero-float Python 3 oracle with live tamper rejection.  
> - **Grand Problem Status:** **Erdős Problem #142 (\$10,000) remains OPEN WORLDWIDE** (`0 / 1,900` grand Mega-Atlas problems retired). Pillar 3's `erdos142_ruzsa_km_bridge_reduction` is explicitly tagged **`REDUCTION_ONLY`** (it formalizes the Ruzsa modeling transfer from 3-AP-free integer sets to cyclic $\mathbb{Z}/M\mathbb{Z}$ upper bounds; it does not prove the analytic Kelley–Meka bound or resolve Erdős #142).  
> - All classical theorems formalized in Pillars 1–4A are strictly credited to their original authors (see `THIRD_PARTY_NOTICES.md` and `STATEMENT_FIDELITY.md`).

---

## Executive Summary (11 Lean Files · 12,619 Lines · 314 Theorems · 448 Declarations · 0 Mathlib)

| Pillar | Lean Module | Key Machine-Checked Theorems | Sharpness Control |
|---|---|---|---|
| **Core** | `InverseFrontier/Core.lean` | Elementary primality, extended Euclid `egcd`/`modInv`, Euclid's lemma, factorial/binomial identities, Fermat's Little Theorem, list Cauchy–Schwarz, pigeonhole (`52` theorems) | — |
| **Pillar 1** | `InverseFrontier/NullstellensatzCW.lean` | Multivariate Combinatorial Nullstellensatz (Alon 1999, all primes $p$, all dims $n$), Cauchy–Davenport, Erdős–Heilbronn distinct & restricted sumsets ($2|A|-3$), Chevalley–Warning count divisibility & second root, Erdős–Ginzburg–Ziv for **all $n \ge 1$** (`92` theorems) | `control_erdos_heilbronn_tight`, `control_chevalley_warning_degree_sharp`, `control_egz_tight_2n_minus_2` ($\forall n \ge 2$) |
| **Pillar 2** | `InverseFrontier/FreimanVosperPollard.lean` | Pollard's $t$-fold sumset theorem (all primes $p$, Dyson $e$-transform), Vosper's inverse Cauchy–Davenport theorem (all primes $p$), Kneser's cyclic sumset theorem for **all $m \ge 1$** (DeVos 2013 convergent descent), Freiman's $3k - 4$ theorem over $\mathbb{Z}$ (`63` theorems) | `control_vosper_sharp_p_minus_1` ($\mathbb{Z}/7\mathbb{Z}$), `control_freiman_sharp_3k_minus_3` ($[0,1,2,10]$) |
| **Pillar 3** | `InverseFrontier/RuzsaModelingAndEnergy.lean` | Ruzsa's all-$s$ modeling lemma over $\mathbb{Z}$, universal $k$-AP-free transfer ($\forall k \ge 3, s \ge k-1$, zero coprimality), Katz–Koester inclusion & energy boost, Schoen–Shkredov all-$k$ higher-energy hierarchy ($E_2, E_3, E_4, E_k$), and **`REDUCTION_ONLY`** `erdos142_ruzsa_km_bridge_reduction` (`23` theorems) | `nonvacuity_all_four_pillars` |
| **Pillar 4** | `InverseFrontier/AffineOvalsAndPositionalGames.lean` + `GameCerts.lean` | All-odd-prime affine ovals $\mathrm{arc}(\mathrm{AG}(2, p)) = p + 1$ (non-QR conic $x^2 - d y^2 \equiv 1$ + exterior-point parity), Qvist tangent parity ($t(A)=1$, $t(Y)+2s(Y)=p+1$, $t(Y)$ even), Hales–Jewett/Beck Pairing Strategy Theorem, and **pure-kernel (`0 native_decide`) positional-game phase inversions**: $M_{\mathrm{BF}}(3) = 10$, cyclic 4-AP $7 \to 8 \to 9$ non-monotonicity, and the $\mathbb{Z}/7\mathbb{Z}$–$\mathbb{Z}/8\mathbb{Z}$–$\mathbb{Z}/9\mathbb{Z}$ Fano-skewed $\{0,1,2,4\}$ vs 4-AP $\{0,1,2,3\}$ **triple phase inversion & density paradox** (Breaker wins MF on 32 skewed lines in $\mathbb{Z}/8\mathbb{Z}$ via 4 antipodal pairs while Maker wins BF on 18 4-AP lines!) (`66` theorems) | `ag2_2_hyperoval` ($\mathrm{arc}(\mathrm{AG}(2,2)) = 4$) |
| **Palomar & Controls** | `NonVacuityAndControls.lean`, `Challenge.lean`, `Solution.lean`, `VerifyAxioms.lean` | Pure `Prop` challenges `C1`–`C4`, complete discharges `solve_C1`–`solve_C4`, 6 sharp boundary controls, non-vacuity witnesses, and 40-declaration `#print axioms` audit (`18` theorems) | Live `1 = 2` & `sorry` Lean kernel tamper rejection |

---

## Independent Verification & Reproduction

```bash
# 1. Build entire zero-Mathlib Lean 4.36.0 suite (0 errors, 0 warnings)
lake build InverseFrontier Challenge Solution

# 2. Fresh independent kernel replay via leanchecker
lake env leanchecker --fresh InverseFrontier
lake env leanchecker --fresh Solution

# 3. Exhaustive 40-declaration kernel axiom audit
lake env lean VerifyAxioms.lean

# 4. AST-audited zero-float zero-ast.Div Python oracle + live Lean kernel tamper rejection
python3 scripts/verify_inverse_frontier.py --tamper-test

# 5. Verify SHA-256 manifest
sha256sum -c CHECKSUMS.sha256
```

## Verbatim Kernel Axiom Audit Summary (`audit_artifacts/verify_axioms_output.txt`)

All **40 / 40** audited declarations in `VerifyAxioms.lean` depend strictly on Lean's standard foundational axioms `⊆ [propext, Classical.choice, Quot.sound]` — with **ZERO** `sorryAx`, **ZERO** `Lean.ofReduceBool`, **ZERO** `Lean.trustCompiler`, and **ZERO** custom axioms (`maker_breaker_exclusive` uses zero axioms; `ruzsa_model_preserves_kAP_free` and `egz_2n_minus_2_all_n_sharp` are strictly choice-free inside `[propext, Quot.sound]`).

See [`STATEMENT_FIDELITY.md`](STATEMENT_FIDELITY.md), [`CLAIMS.md`](CLAIMS.md), [`THIRD_PARTY_NOTICES.md`](THIRD_PARTY_NOTICES.md), and the frozen AMS-LaTeX monograph in [`dist/Donahue_2026_freiman3k4_vosper_nullstellensatz_and_ruzsa_modeling.pdf`](dist/Donahue_2026_freiman3k4_vosper_nullstellensatz_and_ruzsa_modeling.pdf).
