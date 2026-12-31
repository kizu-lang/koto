# koto

[English](README.md) | [日本語](README.ja.md)

Zero-dependency formal verification toolkit written in pure Kizu — combining a dependent-type theorem prover, a verified numerical analyzer, and a high-speed state-machine model checker in a single ~3.1 MiB native binary (no JVM, Lean, Node, Z3, or C runtime).

## Overview

| Pillar | Syntax | Scope | Independent Cross-Verifier |
| --- | --- | --- | --- |
| Theorem Prover | `module` | Dependent-type CIC kernel, tactics, typeclasses, std math library | `tools/verify_cic.py` |
| Numerical Verifier | `numeric` / `discover` | Exact `BigInt`/`BigRat` intervals, IEEE-754, transcendentals, bound discovery | `tools/verify_num.py` |
| Model Checker | `spec` | Bit-packed BFS, bytecode VM, AArch64 JIT, parallel BFS, inductive prover, MBT | `tools/verify_cert.py` |

## Capabilities

### 1. Theorem Prover (`module`)
- Trusted Calculus of Inductive Constructions (CIC) kernel (`src/cic/`) with universe hierarchy (`Prop` / `Type u`), indexed inductive families, strict positivity, WHNF, η-equality, and proof irrelevance.
- Implicit arguments, metavariable unification, `structure`/`class`/`instance` typeclasses, `match` elaboration, rational literals (`#3`, `#-1/2`, `#0.005`), and kernel-checked tactics (`intro`, `apply`, `rfl`, `rw`, `simp`, `induction`, `cases`, `numeric`, etc.).
- Sound CIC ↔ numerical reflection (`numeric` tactic) backed by verified interval certificates.
- Module `import` and verified standard library (`lib/std/`: `std.logic`, `std.nat`, `std.data`, `std.algebra`, `std.real` — 155 kernel-checked declarations).

### 2. Numerical & Bound Verifier (`numeric` / `discover`)
- Arbitrary-precision `BigInt` and `BigRat` (`src/bigint/`) with exact rational interval enclosures for polynomials, rational expressions, `sqrt`, IEEE-754 (`f32`/`f64`), and transcendentals (`exp`, `sin`, `cos`, `ln`, `atan`, `pi`, `e`).
- Forward-mode AD centered form, monotonicity endpoint reduction, and 2nd-order Taylor form for tight zero-epsilon bounds.
- Multi-core proving (`--jobs 1..4`) and certified global optimization / bound discovery (`koto discover`).
- Verified outward-rounded `f64` interval linear algebra and eigenvalue enclosures (`src/linalg/`).

### 3. Model Checker, Inductive Prover & MBT (`spec`)
- High-speed explicit-state BFS: fixed-width bit-packed states, direct open-addressing hash tables, lazy counterexample trace reconstruction, register bytecode VM with incremental invariant masks, built-in AArch64 whole-loop JIT (macOS arm64, automatic fallback to VM on other targets), and lock-free sharded parallel BFS (`--jobs 1..4`).
- Weak fairness (`fair action` with Tarjan SCC lasso counterexamples), multi-override mutation testing (`mutant`), guided simulation (`koto sim`), deterministic trace generation (`koto trace`), and interactive HTML/Mermaid reports (`--html`, `--mermaid`).
- COI-sliced unbounded 1-step inductive prover (`QF_LIA`/`QF_ALIA`), LCF structural induction kernel, `std::machine` JSON importer (`koto import-machine`), and content-hashed selective verification cache (`--no-cache` to bypass).

## Model Checker Benchmarks

Measured on Apple M4 Max (macOS arm64, `--no-cache`, median wall time and Peak RSS across equivalent models with 1-to-1 identical distinct states and transitions vs sTLA+ 1.34.0 AArch64 JIT):

| Model | States / Transitions | koto 1T | sTLA+ 1T | koto 4T | sTLA+ 4T | 4T Peak RSS (koto / sTLA+) |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| DieHard | 16 / 96 | 4.74 ms | 12.31 ms | 4.41 ms | 13.27 ms | 2.9 / 19.7 MiB |
| TwoPhase (N=6) | 50,816 / 256k | 8.65 ms | 18.87 ms | 6.58 ms | 20.93 ms | 7.6 / 30.0 MiB |
| Bakery (N=4) | 23,734 / 67k | 6.92 ms | 17.87 ms | 6.17 ms | 22.09 ms | 5.4 / 30.9 MiB |
| MESI (N=6) | 77,493 / 1.01M | 18.62 ms | 30.28 ms | 11.00 ms | 28.20 ms | 14.0 / 43.3 MiB |
| MultiCounter (26⁴) | 456,976 / 5.35M | 31.22 ms | 35.46 ms | 15.87 ms | 28.86 ms | 25.4 / 51.0 MiB |

Binary size: 3.12 MiB (`koto`) vs 47.25 MiB (`stla-macos-arm64`).

## Build & Test

Requires the [Kizu](https://github.com/kizu-lang/kizu) toolchain (`kizu`) and Python 3 (stdlib only, for cross-verifiers).

```sh
kizu check . && kizu lint . && kizu test .
kizu build --target native --opt -o ./koto .
python3 tools/test_verifiers.py
```

## Quick Start

```sh
# 1. Dependent-type proof + independent CIC certificate check
./koto check examples/math_stdlib_demo.koto --cert stdlib_cert.json
python3 tools/verify_cic.py stdlib_cert.json

# 2. Parallel numerical verification & bound discovery + zero-float check
./koto check examples/num_transcendental.koto --jobs 4 --cert num_cert.json
python3 tools/verify_num.py num_cert.json
./koto discover examples/num_discovery.koto --jobs 4 --cert disc_cert.json
python3 tools/verify_num.py disc_cert.json

# 3. Specification model checking + HTML report + certificate check
./koto check examples/kizu_provenance_safety.koto --jobs 4 --cert prov_cert.json --html prov_report.html
python3 tools/verify_cert.py prov_cert.json
```

## CLI Commands

| Command | Purpose |
| --- | --- |
| `koto check <file.koto>` | Check specs, theorems, or numerical proofs (`--jobs`, `--cert`, `--html`, `--mermaid`, `--no-cache`) |
| `koto prove <file.koto>` | Run unbounded inductive / theorem proving |
| `koto discover <file.koto>` | Certified global min/max bound discovery (`--jobs`, `--cert`, `--emit-num`) |
| `koto sim <file.koto>` | Guided / lazy simulation with ITF or JSON trace output |
| `koto trace <file.koto>` | Deterministic MBT trace generation (`--count`, `--steps`, `--itf`) |
| `koto test <file.koto>` | Run embedded tests (`--filter`) |
| `koto suite <manifest.txt>` | Run a multi-target verification suite |
| `koto eval-cic <file.koto> <expr>` | Evaluate a CIC expression to normal form |
| `koto smt2 <file.koto>` | Export spec verification conditions as SMT-LIB2 |
| `koto export-cert <file.koto>` | Export verification certificate JSON |
| `koto import-machine <table.json>` | Import `std::machine` JSON tables as `spec` or `cic` `.koto` files |

## Repository Layout

| Path | Description |
| --- | --- |
| `src/cic/` | Dependent-type CIC kernel, elaborator, tactics, and module loader |
| `src/num/`, `src/bigint/`, `src/linalg/` | Exact rational/interval verifier, arbitrary-precision arithmetic, `f64` eigenvalue engine |
| `src/eval/` | Model checker engine (bit-packed layout, hash tables, bytecode VM, AArch64 JIT, parallel BFS) |
| `src/prover/`, `src/kernel/` | Unbounded inductive prover and LCF structural induction kernel |
| `src/sim/`, `src/report/`, `src/cache/` | Simulator/MBT trace generator, HTML/Mermaid reports, content-hashed cache |
| `lib/std/` | Verified standard math library (`std.prelude`, `std.logic`, `std.nat`, `std.data`, `std.algebra`, `std.real`) |
| `examples/` | Example proofs, numerical bounds, and protocol/concurrency specifications |
| `tools/` | Independent stdlib-only Python cross-verifiers (`verify_cic.py`, `verify_num.py`, `verify_cert.py`) |
