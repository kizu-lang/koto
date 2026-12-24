# koto

Zero-dependency, pure-Kizu unified formal proof assistant, numerical analysis verifier, and specification model checker (~1.4 MB single native binary — no JVM, no Lean, no Node, no Z3, no C runtime).

## Three Unified Pillars (`.koto`)

1. **Dependent-Type Theorem Prover (`module` — CIC Kernel, Lean 4 replacement)**
   - Locally-nameless De Bruijn **Calculus of Inductive Constructions (CIC)** trusted kernel (`src/cic/cic.kizu`): universe hierarchy (`Prop` impredicative, `Type u` predicative), parameterized & indexed dependent inductive families (`Vec A n`, `Eq`, `Acc` well-founded recursion), strict positivity, subsingleton large-elimination gate (`Prop -> Type`), WHNF (β/δ/ζ/ι reduction + higher-order recursors), η-equality, proof irrelevance.
   - Lean 4-style ergonomics: implicit arguments `{x : A}` + `@name` explicit override + higher-order-pattern metavariable unification (zero metavariables ever cross into the kernel), `structure` / `class` / `instance` / `[inst : C T]` typeclass synthesis with auto-generated dependent projections, `match` expression sugar elaborating to `I.rec`, rational literal syntax (`#3`, `#-1/2`, `#0.005`), and kernel-verified tactics (`intro`/`intros`, `exact`, `apply`, `rfl`, `rewrite`/`rw [h1, <- h2]`, `simp [lem1, ...]`, `induction`, `cases`, `have`, `assumption`, `constructor`/`split`, `left`/`right`, `exists`).
   - **Sound CIC ↔ Numeric Reflection (`numeric` tactic)**: proves real-analysis / IEEE-754 bounds directly inside CIC theorems via verified interval certificates (`numeric_theorem`), cross-checked by both `verify_cic.py` and `verify_num.py` with zero unverified axioms.
   - Independent stdlib-only Python cross-verifier: `tools/verify_cic.py`.

2. **Verified Numerical & IEEE-754 Prover (`numeric` — BigInt + Interval Arithmetic + Transcendentals)**
   - Pure-Kizu arbitrary-precision `BigInt` & `BigRat` (`src/bigint/bigint.kizu`, base-$10^9$ limbs, exact Knuth division, limb-shifted fixed-point arithmetic, verified `isqrt`, zero `i64` overflow).
   - Verified exact rational interval enclosures for polynomial/rational/sqrt/IEEE-754 (`f32`/`f64`) AND **transcendental functions & constants** (`exp`, `sin`, `cos`, `ln`, `atan`, `pi`, `e`) with proven Lagrange/alternating remainder bounds, forward-mode AD centered-form (MVF), monotonicity endpoint reduction, and univariate 2nd-order Taylor form — proving exact zero-epsilon inequalities (`exp(x) >= 1 + x`, `sin(x) <= x`, `ln(1+x) <= x`, `atan(x) <= x`) in 1 box (~8 MB peak RSS).
   - Independent zero-float stdlib-only Python cross-verifier: `tools/verify_num.py`.

3. **State-Machine Model Checker, Inductive Prover & MBT (`spec` — Quint / TLC replacement)**
   - Explicit-state BFS, hash-consed ADT/Map/Set `ValHeap`, per-instance weak fairness (`fair action`, O(V+E) Tarjan SCC lasso counterexamples), mutation testing (`mutant`), novelty-guided simulator (`koto sim`), deterministic MBT traces (`koto trace` / `koto::sim`), unbounded 1-step inductive prover (`QF_LIA` / `QF_ALIA` McCarthy + Ackermann + Farkas), LCF first-order structural induction kernel (`tools/verify_cert.py`), `std::machine` JSON importer (`koto import-machine`), and zero-dependency interactive HTML reports (`--html`).

## Usage

```sh
kizu check . && kizu lint . && kizu test .
kizu build --target native --opt -o ./koto .

# 1. CIC dependent-type math proofs (Phase 1 & Phase 2 implicits/typeclasses/numeric reflection)
./koto check examples/math_cic.koto --cert cic1_cert.json
python3 tools/verify_cic.py cic1_cert.json
./koto check examples/math_phase2.koto --cert cic2_cert.json
python3 tools/verify_cic.py cic2_cert.json

# 2. Verified IEEE-754, nonlinear, and transcendental numerical proofs
./koto check examples/num_f32_bounds.koto --cert num_f32_cert.json
python3 tools/verify_num.py num_f32_cert.json
./koto check examples/num_transcendental.koto --cert num_trans_cert.json
python3 tools/verify_num.py num_trans_cert.json

# 3. Protocol, concurrency, memory safety & MBT specifications
./koto check examples/kizu_provenance_safety.koto --cert prov_cert.json --html prov_report.html
python3 tools/verify_cert.py prov_cert.json
./koto check examples/core_safety.koto
./koto check examples/ownership_mbt.koto
./koto check examples/h2_connection.koto
./koto check examples/channel_mpmc.koto
./koto check examples/ledger.koto
```
