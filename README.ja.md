# koto

[English](README.md) | [日本語](README.ja.md)

純 Kizu で書かれた依存ゼロの統合形式検証ツールキットです。依存型定理証明器・検証済み数値解析器・高速状態機械モデル検査器を約 3.1 MiB の単一ネイティブバイナリに統合しています（JVM・Lean・Node・Z3・C ランタイム不要）。

## 全体構成

| 機能柱 | 構文 | 対象 | 独立クロス検証器 |
| --- | --- | --- | --- |
| 定理証明器 | `module` | 依存型 CIC カーネル、タクティク、型クラス、標準数学ライブラリ | `tools/verify_cic.py` |
| 数値検証・境界発見 | `numeric` / `discover` | 厳密 `BigInt`/`BigRat` 区間演算、IEEE-754、初等超越関数、自動境界探索 | `tools/verify_num.py` |
| モデル検査器 | `spec` | ビットパック BFS、バイトコード VM、AArch64 JIT、並列 BFS、帰納証明、MBT | `tools/verify_cert.py` |

## 主な機能

### 1. 定理証明器（`module`）
- 信頼核となる Calculus of Inductive Constructions（CIC）カーネル（`src/cic/`）：宇宙階層（`Prop` / `Type u`）、添字付き帰納族、厳格正値性、WHNF、η 同値、証明無関係性。
- 暗黙引数、メタ変数単一化、`structure`/`class`/`instance` 型クラス、`match` 展開、有理数リテラル（`#3`, `#-1/2`, `#0.005`）、カーネル検証済みタクティク（`intro`, `apply`, `rfl`, `rw`, `simp`, `induction`, `cases`, `numeric` 等）。
- CIC ↔ 数値検証の健全なリフレクション（`numeric` タクティク）：検証済み区間証明書を通じて実解析・IEEE-754 不等式を定理内で証明。
- モジュール `import` と検証済み標準数学ライブラリ（`lib/std/`：`std.logic`, `std.nat`, `std.data`, `std.algebra`, `std.real` — カーネル検査済み 155 宣言）。

### 2. 数値検証・自動境界発見エンジン（`numeric` / `discover`）
- 任意精度 `BigInt` / `BigRat`（`src/bigint/`）による多項式・有理式・`sqrt`・IEEE-754（`f32`/`f64`）・超越関数と定数（`exp`, `sin`, `cos`, `ln`, `atan`, `pi`, `e`）の厳密な有理数区間包含。
- 前進自動微分による中心形（MVF）、単調性端点評価、2 次テイラー展開により誤差ゼロ境界を少数分割で証明。
- マルチコア並列証明（`--jobs 1..4`）および証明書付き大域最適化・境界自動発見（`koto discover`）。
- 厳密外向き丸め `f64` 区間線形代数および固有値包含エンジン（`src/linalg/`）。

### 3. モデル検査器・帰納証明器・MBT（`spec`）
- 高速明示状態 BFS：固定幅ビットパック状態、直接オープンアドレス整数ハッシュ表、遅延反例トレース復元、変更変数マスク増分不変条件付きレジスタバイトコード VM、純 Kizu 内蔵 AArch64 Whole-Loop JIT（macOS arm64、非対応環境は自動で VM 実行）、ロックフリー並列シャーディング BFS（`--jobs 1..4`）。
- 弱公平性（`fair action` と Tarjan SCC ラッソ反例）、ミューテーション検査（`mutant`）、誘導シミュレータ（`koto sim`）、決定的 MBT トレース生成（`koto trace`）、HTML / Mermaid レポート出力（`--html`, `--mermaid`）。
- COI スライス付き無界 1 ステップ帰納証明器（`QF_LIA`/`QF_ALIA`）、LCF 構造帰納カーネル、`std::machine` JSON インポータ（`koto import-machine`）、内容ハッシュによる選択的検証キャッシュ（`--no-cache` で無効化）。

## モデル検査ベンチマーク

Apple M4 Max（macOS arm64、`--no-cache`、直列交互実行の中央値）で、到達可能一意状態数と遷移数が 1 対 1 で完全一致する同値 5 モデルを sTLA+ 1.34.0（AArch64 JIT）と比較した実測結果です。

| モデル | 状態数 / 遷移数 | koto 1T | sTLA+ 1T | koto 4T | sTLA+ 4T | 4T Peak RSS (koto / sTLA+) |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| DieHard | 16 / 96 | 4.74 ms | 12.31 ms | 4.41 ms | 13.27 ms | 2.9 / 19.7 MiB |
| TwoPhase (N=6) | 50,816 / 256k | 8.65 ms | 18.87 ms | 6.58 ms | 20.93 ms | 7.6 / 30.0 MiB |
| Bakery (N=4) | 23,734 / 67k | 6.92 ms | 17.87 ms | 6.17 ms | 22.09 ms | 5.4 / 30.9 MiB |
| MESI (N=6) | 77,493 / 1.01M | 18.62 ms | 30.28 ms | 11.00 ms | 28.20 ms | 14.0 / 43.3 MiB |
| MultiCounter (26⁴) | 456,976 / 5.35M | 31.22 ms | 35.46 ms | 15.87 ms | 28.86 ms | 25.4 / 51.0 MiB |

バイナリサイズ：3.12 MiB（`koto`）対 47.25 MiB（`stla-macos-arm64`）。

## ビルドとテスト

[Kizu](https://github.com/kizu-lang/kizu) ツールチェーン（`kizu`）および Python 3（標準ライブラリのみ、クロス検証器用）が必要です。

```sh
kizu check . && kizu lint . && kizu test .
kizu build --target native --opt -o ./koto .
python3 tools/test_verifiers.py
```

## クイックスタート

```sh
# 1. 依存型証明＋独立 CIC 証明書検証
./koto check examples/math_stdlib_demo.koto --cert stdlib_cert.json
python3 tools/verify_cic.py stdlib_cert.json

# 2. 並列数値検証・境界自動発見＋浮動小数点不使用クロス検証
./koto check examples/num_transcendental.koto --jobs 4 --cert num_cert.json
python3 tools/verify_num.py num_cert.json
./koto discover examples/num_discovery.koto --jobs 4 --cert disc_cert.json
python3 tools/verify_num.py disc_cert.json

# 3. 仕様モデル検査＋HTML レポート＋証明書検証
./koto check examples/kizu_provenance_safety.koto --jobs 4 --cert prov_cert.json --html prov_report.html
python3 tools/verify_cert.py prov_cert.json
```

## CLI コマンド一覧

| コマンド | 用途 |
| --- | --- |
| `koto check <file.koto>` | 仕様・定理・数値証明の検査（`--jobs`, `--cert`, `--html`, `--mermaid`, `--no-cache`） |
| `koto prove <file.koto>` | 無界帰納証明・定理証明を実行 |
| `koto discover <file.koto>` | 証明書付き大域最小値・最大値の自動探索（`--jobs`, `--cert`, `--emit-num`） |
| `koto sim <file.koto>` | 誘導／遅延シミュレーション（ITF・JSON トレース出力対応） |
| `koto trace <file.koto>` | 決定的 MBT トレース生成（`--count`, `--steps`, `--itf`） |
| `koto test <file.koto>` | 埋め込みテスト実行（`--filter`） |
| `koto suite <manifest.txt>` | マニフェスト定義の複数検証スイート実行 |
| `koto eval-cic <file.koto> <expr>` | CIC 式を正規形へ評価 |
| `koto smt2 <file.koto>` | 検証条件を SMT-LIB2 形式で出力 |
| `koto export-cert <file.koto>` | 検証証明書 JSON を出力 |
| `koto import-machine <table.json>` | `std::machine` JSON テーブルを `spec` / `cic` 形式の `.koto` へ変換 |

## リポジトリ構成

| パス | 内容 |
| --- | --- |
| `src/cic/` | 依存型 CIC カーネル、エラボレータ、タクティク、モジュールローダ |
| `src/num/`, `src/bigint/`, `src/linalg/` | 厳密有理数区間検証器、任意精度演算、`f64` 固有値包含エンジン |
| `src/eval/` | モデル検査エンジン（ビットパック、ハッシュ表、バイトコード VM、AArch64 JIT、並列 BFS） |
| `src/prover/`, `src/kernel/` | 無界帰納証明器、LCF 構造帰納カーネル |
| `src/sim/`, `src/report/`, `src/cache/` | シミュレータ・MBT トレース生成、HTML/Mermaid 出力、内容ハッシュキャッシュ |
| `lib/std/` | 検証済み標準数学ライブラリ（`std.prelude`, `std.logic`, `std.nat`, `std.data`, `std.algebra`, `std.real`） |
| `examples/` | 数学証明・数値境界・プロトコル／並行仕様のサンプル集 |
| `tools/` | 標準ライブラリのみの独立 Python クロス検証器（`verify_cic.py`, `verify_num.py`, `verify_cert.py`） |
