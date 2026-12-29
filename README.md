# koto

Zero-dependency, pure-Kizu unified formal proof assistant, numerical analysis verifier, and specification model checker (~2.6 MiB single optimized native binary on macOS arm64 — no JVM, no Lean, no Node, no Z3, no C runtime).

## Three Unified Pillars (`.koto`)

1. **Dependent-Type Theorem Prover (`module` — CIC Kernel, Lean 4 replacement)**
   - Locally-nameless De Bruijn **Calculus of Inductive Constructions (CIC)** trusted kernel (`src/cic/cic.kizu`): universe hierarchy (`Prop` impredicative, `Type u` predicative), parameterized & indexed dependent inductive families (`Vec A n`, `Eq`, `Acc` well-founded recursion), strict positivity, subsingleton large-elimination gate (`Prop -> Type`), WHNF (β/δ/ζ/ι reduction + higher-order recursors), η-equality, proof irrelevance.
   - Lean 4-style ergonomics: implicit arguments `{x : A}` + `@name` explicit override + higher-order-pattern metavariable unification (zero metavariables ever cross into the kernel), `structure` / `class` / `instance` / `[inst : C T]` typeclass synthesis with auto-generated dependent projections, `match` expression sugar elaborating to `I.rec`, rational literal syntax (`#3`, `#-1/2`, `#0.005`), and kernel-verified tactics (`intro`/`intros`, `exact`, `apply`, `rfl`, `rewrite`/`rw [h1, <- h2]`, `simp [lem1, ...]`, `induction`, `cases`, `have`, `assumption`, `constructor`/`split`, `left`/`right`, `exists`).
   - **Sound CIC ↔ Numeric Reflection (`numeric` tactic)**: proves real-analysis / IEEE-754 bounds directly inside CIC theorems via verified interval certificates (`numeric_theorem`), cross-checked by both `verify_cic.py` and `verify_num.py` with zero unverified axioms.
   - **Module `import` & Verified Standard Math Library (`lib/std/`)**: `import std.prelude` (`std.logic`, `std.nat`, `std.data`, `std.algebra`, `std.real` — 155 kernel-checked declarations including `Monoid`/`Group`/`Semiring` + verified real-analysis lemmas) with diamond deduplication and cycle checks.
   - Independent stdlib-only Python cross-verifier: `tools/verify_cic.py`.

2. **Verified Numerical, IEEE-754 & Automated Bound Discovery Engine (`numeric` / `discover`)**
   - Pure-Kizu arbitrary-precision `BigInt` & `BigRat` (`src/bigint/bigint.kizu`, base-$10^9$ limbs, exact Knuth division, limb-shifted fixed-point arithmetic, verified `isqrt`, zero `i64` overflow).
   - Verified exact rational interval enclosures for polynomial/rational/sqrt/IEEE-754 (`f32`/`f64`) AND **transcendental functions & constants** (`exp`, `sin`, `cos`, `ln`, `atan`, `pi`, `e`) with proven Lagrange/alternating remainder bounds, forward-mode AD centered-form (MVF), monotonicity endpoint reduction, and univariate 2nd-order Taylor form — proving exact zero-epsilon inequalities (`exp(x) >= 1 + x`, `sin(x) <= x`, `ln(1+x) <= x`, `atan(x) <= x`) in 1 box.
   - **Multi-Core Parallel Proving (`--jobs 1..4`)** via `std::thread::Pool` with deterministic certificate tree stitching + **Certified Global Optimization & Bound Discovery (`koto discover`)**: automatically discovers tight global min/max bounds (`minimize`/`maximize`/`bounds`) + witness points via best-first interval branch-and-bound (per-iteration scratch regions, degree-4 1D Taylor jets, two-sided smooth `abs`) and synthesizes an independently verifiable `koto-num-cert-v1` proof certificate.
   - **Verified Hardware-Speed `f64` Interval & Quantum Eigenvalue Engine (`koto::linalg`)**: bit-exact outward-rounded `F64Iv` arithmetic, Krylov-Weinstein residual enclosure, Cauchy-Interlacing / Sylvester inertia gap certification, and Temple's $O(\rho^2)$ ground-state energy lower bound (~`1e-14` width in `< 0.1 ms` on discretized quantum Hamiltonians).
   - Independent zero-float stdlib-only Python cross-verifier: `tools/verify_num.py`.

3. **State-Machine Model Checker, Inductive Prover & MBT (`spec` — Quint / TLC replacement)**
   - Explicit-state BFS (reporting exact `total_edges`), hash-consed ADT/Map/Set `ValHeap` (`set_remove`/`set_size`), `else if`, expression `let`, per-instance weak fairness (`fair action`, O(V+E) Tarjan SCC lasso counterexamples), multi-override mutation testing (`mutant` with `override const` + multiple `override action`), novelty-guided simulator (`koto sim`), deterministic MBT traces (`koto trace` / `koto::sim`), COI-sliced unbounded 1-step inductive prover (`QF_LIA` / `QF_ALIA` McCarthy + Ackermann + Farkas), LCF first-order structural induction kernel (`tools/verify_cert.py`), `std::machine` JSON importer (`koto import-machine`), and zero-dependency interactive HTML reports (`--html`).

## Usage

```sh
kizu check . && kizu lint . && kizu test .
kizu build --target native --opt -o ./koto .
wc -c ./koto
python3 tools/test_verifiers.py

# 1. CIC dependent-type math proofs & verified standard library
./koto check examples/math_stdlib_demo.koto --cert stdlib_cert.json
python3 tools/verify_cic.py stdlib_cert.json
./koto check examples/math_phase2.koto --cert cic2_cert.json
python3 tools/verify_cic.py cic2_cert.json

# 2. Parallel verified IEEE-754, transcendental proofs & automated bound discovery
./koto check examples/num_transcendental.koto --jobs 4 --cert num_trans_cert.json
python3 tools/verify_num.py num_trans_cert.json
./koto discover examples/num_discovery.koto --jobs 4 --cert disc_cert.json
python3 tools/verify_num.py disc_cert.json

# 3. Protocol, concurrency, memory safety & MBT specifications
./koto check examples/kizu_provenance_safety.koto --cert prov_cert.json --html prov_report.html
python3 tools/verify_cert.py prov_cert.json
```
