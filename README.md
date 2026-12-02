# Collatz-Emriye (v6.4): Pure 2-Adic Hydrogen Focus, Dual-Domain CTZ & Zero-Float Carry-Diophantine Certificates

**Author:** Ergin Tekin ([ergintekin.com.tr](https://ergintekin.com.tr) · ergin@outlook.com)  
**Live Interactive Simulator & Condition Matrix:** [https://ergintekin.com.tr](https://ergintekin.com.tr)  
**MSC 2020:** Primary 11B83; Secondary 11K65, 37P99, 68V20

---

## Overview

**Collatz-Emrye** is a modular proof architecture and interactive verification suite for the  + 1$ problem built strictly on the ** = 2$ (hydrogen) 2-adic transfer operator**, Ruelle–Perron–Frobenius (RPF) spectral gap bounds, and a 6-layer boundary sensitivity framework (**L1–L6**).

Unlike multi-base ( \in \{2,3\}$) shell expansions that yield only almost-everywhere density bounds, Collatz-Emrye isolates the pointwise closure threshold (**Candidate Lemma L6-A**) via cumulative 2-adic carry-remainder tracking ($\mathcal{C}_k$) and outward-rounded, **zero-float** rational logarithmic bounds.

### Key Architectural Advantages

1. **Pure  = 2$ Hydrogen Focus & L1–L6 Condition Matrix:**
   * **L1–L4 (Analytical Core):** Bounds odd Mersenne tails ( = 2^\alpha - 1$), even-island contractions ($\beta$),  = 2$ RPF spectral contraction ($|\lambda_2| < 1$), and Lyapunov potential descent (n) = \ln(n) + \Phi(n)$ around the net drift $\ln(3/4) \approx -0.28768$.
   * **L5 (Finite Kernel):** Anchors the base threshold to Barina's computational verification boundary ( \ge 2^{71}$).
   * **L6-A (Pointwise Carry-Diophantine Bridge):** Guarantees trajectory contraction ( < n_0$) the exact instant cumulative 2-adic valuation $ and carry term $\mathcal{C}_k(n_0)$ satisfy:
     UTF8n_0 \cdot 2^{A_k} > 3^k \cdot n_0 + \mathcal{C}_k(n_0), \qquad \mathcal{C}_{k+\alpha} = 3^\alpha \mathcal{C}_k + 2^{A_k}(3^\alpha - 2^\alpha)UTF8
2. **AST-Audited Zero-Float Rational Certifier (erifier/verify_l6a_live.py):**
   * Uses **100% pure Python int and ractions.Fraction**—zero loat literals, zero math/
umpy imports, and self-inspects its own AST prior to issuing certificates.
   * Integrates **Dual-Domain CTZ ($\alpha = \operatorname{ctz}(n+1)$, $\beta = \operatorname{ctz}(n')$)** block jumps to certify critical resonance seeds up to ^{521} - 1$ in milliseconds.
3. **Standalone Lean 4 Kernel (lean/CollatzEmriye.lean):**
   * Formalizes the Mersenne block carry identity ^\alpha(2^\alpha - 1) + (3^\alpha - 2^\alpha) = 2^\alpha(3^\alpha - 1)$ and strict carry positivity ($\mathcal{C}_\alpha \ge 1$) with **zero Mathlib dependencies and zero sorry**.
4. **4-Language Interactive Web Lab (web/index.html):**
   * Live Lyapunov trajectory simulator, L1–L6 relaxation testbed, real-time certificate loader, and SHA-256 integrity verifier in **Turkish, English, German, and Russian**.

---

## Repository Structure

\\\	ext
.
├── .github/workflows/verify.yml   # Automated GitHub Actions CI verification
├── LICENSE                        # MIT License
├── README.md                      # Documentation
├── SHA256SUMS.txt                 # Cryptographic integrity seal
├── lean/
│   └── CollatzEmriye.lean         # Standalone Lean 4 formalization (0 Mathlib, 0 sorry)
├── verifier/
│   ├── verify_l6a_live.py         # AST-audited Zero-Float + Barina CTZ certifier
│   └── run_all_checks.py          # One-command end-to-end verification suite
├── certs/
│   └── L6A_CERTIFICATES.json      # Verified rational lower-bound certificates
└── web/
    └── index.html                 # 4-language live simulator & condition matrix
\\\

---

## Quickstart Verification

No external dependencies required—runs on standard Python 3.10+:

\\\ash
python verifier/run_all_checks.py
\\\

### Certified Resonance Targets (certs/L6A_CERTIFICATES.json)

| Target $ | Odd Steps $ | CTZ Block Jumps | 2-Adic Exp $ | Max Mersenne Tail | Rational Lower Bound $\ln(2^{A_k}/3^k)$ | Status |
|---|---:|---:|---:|---:|---:|---|
| 27 | 37 | 15 | 59 | 5 bit | +0.24702897 | RATIONAL EXACT |
| 2^19 - 1 | 35 | 14 | 58 | 19 bit | +1.75110636 | RATIONAL EXACT |
| 2^31 - 1 | 72 | 21 | 115 | 31 bit | +0.61184098 | RATIONAL EXACT |
| 2^61 - 1 | 128 | 38 | 203 | 61 bit | +0.08650470 | RATIONAL EXACT |
| 2^89 - 1 | 273 | 83 | 437 | 89 bit | +2.98363784 | RATIONAL EXACT |
| 2^127 - 1 | 295 | 82 | 468 | 127 bit | +0.30225534 | RATIONAL EXACT |
| 2^521 - 1 | 1121 | 321 | 1779 | 521 bit | +1.56445861 | RATIONAL EXACT |

---

## License

MIT License — Open for academic review, reproduction, and extension.