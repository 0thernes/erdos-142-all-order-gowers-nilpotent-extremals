# Replication & Independent Verification Guide (`REPLICATION.md`)

## Prerequisites
- **Lean 4:** `leanprover/lean4:v4.36.0` (installed automatically via `elan` from `lean-toolchain`; **zero Mathlib**).
- **Python 3:** Standard library only (`Python 3.9+`, zero external packages, zero floating-point operations).
- **LaTeX (optional, to rebuild PDF):** `tectonic 0.17.0` (or TeX Live `pdflatex` + `bibtex`).

## Step-by-Step Verification

```bash
# 1. Verify SHA-256 cryptographic integrity of every tracked file
sha256sum --strict -c CHECKSUMS.sha256

# 2. Run the AST-audited zero-float exact-integer Python oracle (offline, ~2 seconds)
python3 -I -B scripts/verify_all_order.py

# 3. Run full Lean 4.36.0 zero-Mathlib build + 68-declaration #print axioms audit
#    + independent `lake env leanchecker --fresh` replay + live sorry-tamper test (~2 minutes)
python3 -I -B scripts/verify_all_order.py --with-lean
```

## Manual Standalone Lean Commands

```bash
# Build all libraries (autoImplicit = false, warningAsError = true)
lake build

# Inspect verbatim axiom dependencies for all 68 audited crown declarations
lake env lean VerifyAxioms.lean

# Independently re-check compiled .olean environments from scratch
lake env leanchecker --fresh AllOrderFrontier
lake env leanchecker --fresh Solution
```

## Rebuilding the AMS-LaTeX White Paper

```bash
tectonic -X compile paper/main.tex --outdir paper/build --keep-intermediates
```
