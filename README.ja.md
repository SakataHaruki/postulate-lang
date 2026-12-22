# postulate-lang

**SMT-LIB2（Z3 / cvc5）および Lean 4 カーネル証明をバックエンドに持つ、LLM 非内蔵・決定論的な型付き IR 論証検証コンパイラ／立場間要請差分ツール（Rust 実装）。**

> English documentation: [README.md](README.md)
> 外部エージェント・フレームワーク連携の契約仕様（終了コード・JSON スキーマ・エラーコード）: [docs/CONTRACT.md](docs/CONTRACT.md)

---

## なぜ `postulate-lang` か？

自然言語の議論では、反証可能な仮定が「定義」に紛れ込んだり、途中の前提が暗黙に飛び越えられたり、2つの立場が**どの前提の違い**によって結論を分岐させているのかが曖昧なまま平行線になりがちです。

`postulate-lang` は、議論を**演繹構造のコンパイラ**として機械検証します：

1. **主張の 4 要素分離と抱き合わせ禁止**:
   - **定義（Definition）**: 真偽を持たない非循環・保守的な記号規約（定義への仮定の密輸を静的に拒否）
   - **要請（Postulate）**: 明示された反証可能な仮定（`fundamental` 基本要請と適用範囲を絞る `auxiliary` 追加要請に分類）
   - **導出（Derivation）**: 中間ステップを明示し、最初の論理的飛躍（Leap）を局所特定
   - **結論（Claim）**: 名前付きの**立場（Stance）**ごとに検証される目標命題
2. **妥当性（Validity）と健全性（Soundness）の厳密分離**:
   - 前提の現実的真偽は審判せず、形式的な演繹関係（$\Delta \cup \Gamma \models \varphi$）のみを客観的に検査します。
3. **LLM 非内蔵（100% 決定論的ツール境界）**:
   - 自然言語から形式表現への翻訳は人間または外部の AI エージェントが担います。本ツールは単一バイナリの決定論的 CLI と構造化 JSON 出力に徹し、エージェントの自己修正ループや再現可能な監査に組み込めます。
4. **二層検証アーキテクチャ**:
   - **SMT-LIB2 層（Z3 / cvc5）**: 無矛盾性検査（空虚な真の防止）、反例モデル生成、ステップ単位の飛躍箇所特定、単一および全列挙 MUS / MSS（`--all-cores`）、立場間要請差分（最小衝突コアと分岐決定要因の抽出）、Z3 ↔ cvc5 交差検証（`--cross-check`）。
   - **Lean 4 カーネル層（`dump-lean` / `prove`）**: Mathlib 非依存・ゼロ `sorry` の独立 Lean 4 証明コードを生成し、極小の信頼基盤（$O(1)$ TCB）で検証。

---

## クイック例（可逆な `.post` 表面構文）

Typed IR v0.2 は JSON（SSOT スキーマ）と、**1 対 1 で損失なく往復変換できる `.post` 構文**（`parse(print(doc)) == doc`）の両方をサポートします：

```text
schema "0.1"
title "Implicit Assumption Leap & Completion (Remote Work Productivity)"

sort Team "An engineering or research team"

symbol remote_work(Team) : Bool "Team operates primarily remotely"
symbol high_coordination_cost(Team) : Bool "Team suffers high synchronous coordination overhead"
symbol deep_focus(Team) : Bool "Team achieves uninterrupted deep focus time"
symbol net_productive(Team) : Bool "Team is net productive overall"
symbol alpha : Team "Concrete team Alpha"

def balanced_remote(t : Team) : Bool :=
  remote_work(t) && !high_coordination_cost(t)
  "A team is balanced_remote iff it works remotely and does not incur high coordination cost."

postulate fundamental p_alpha_remote :=
  remote_work(alpha)
  "Team Alpha operates remotely."
postulate auxiliary("Implicit assumption made explicit") p_alpha_low_coord :=
  !high_coordination_cost(alpha)
  "Team Alpha does not suffer high coordination cost."
postulate auxiliary("Assumes quiet home workspace") p_balanced_implies_focus :=
  forall (t : Team) . balanced_remote(t) => deep_focus(t)
  "Every balanced remote team achieves deep focus."
postulate fundamental p_focus_implies_productive :=
  forall (t : Team) . deep_focus(t) => net_productive(t)
  "Every team with deep focus is net productive."

claim c_alpha_productive :=
  net_productive(alpha)
  "Team Alpha is net productive."

stance stance_incomplete "Incomplete Argument" {
  adopt p_alpha_remote, p_balanced_implies_focus, p_focus_implies_productive
  claim c_alpha_productive
  step step_1 from [p_alpha_remote, p_balanced_implies_focus, balanced_remote] :=
    deep_focus(alpha)
    "Leap: claims deep focus without establishing low coordination cost."
}
```

`stance_incomplete` に `postulate check` を実行すると、`step_1` の論理的飛躍をピンポイントで検出し、反例（`remote_work(alpha) = true`, `high_coordination_cost(alpha) = true`）を提示します。`p_alpha_low_coord` を追加すると演繹が成立し、冗長な要請の切り分けや Lean 4 カーネル検証（`KERNEL VERIFIED`）まで通ります。

---

## インストールと前提環境

- **Rust**（Edition 2024）: `cargo build --release --locked` で `target/release/postulate`（Windows では `target\release\postulate.exe`）を生成します。
- **SMT ソルバー**（`check` / `diff` / `--no-verify` なしの `render` で必要）: `PATH` 上に `z3`（既定）または `cvc5`（`--cross-check` 使用時は両方）。
- **Lean 4**（任意、`prove` 使用時のみ必要）: `PATH` または `~/.elan/bin/lean` 上の `lean`（Mathlib 不要）。

### 動作確認済み環境

- **OS**: Windows 11 (x86_64)
- **Rust / Cargo**: `1.100.1`（Edition 2024・依存バージョンは `Cargo.lock` で固定）
- **SMT ソルバー**: `Z3 4.16.0`
- **Lean 4**（任意）: `4.37.1`

### 最小実行例と期待される出力

```bash
cargo build --release --locked
./target/release/postulate check examples/implicit_assumption_leap.json --stance stance_incomplete --format human
```

期待される出力:

```text
=== Check Report: Implicit Assumption Leap & Completion (Remote Work Productivity) (solver=z3, timeout=5000ms) ===

[Stance: stance_incomplete (Incomplete Argument (Missing Low-Coordination Assumption))]
  Consistency: CONSISTENT
  Claims:
    - c_alpha_productive: INVALID (counterexample found)
        alpha : Team = Team!val!0
        deep_focus : Bool = false
        has_modern_laptops : Bool = false
        high_coordination_cost : Bool = true
        net_productive : Bool = false
        remote_work : Bool = true
  Derivation Steps:
    - step_1: INVALID (deductive leap)
    - step_2: VALID (used: [step_1, p_focus_implies_productive])
  First Invalid Step: step_1
```

---

## CLI コマンド一覧

| コマンド | 用途 |
| :--- | :--- |
| `postulate schema [--out FILE]` | Typed IR v0.2 の JSON Schema（Draft-07）を出力 |
| `postulate validate <FILE>` | 静的型検査・非循環性検査・保守的定義検査（ソルバー不要） |
| `postulate check <FILE> [--stance ID] [--all-cores] [--cross-check]` | 無矛盾性・妥当性・反例・最初の飛躍ステップ・最小十分要請を検証 |
| `postulate diff <FILE> --stance-a A --stance-b B [--all-cores] [--cross-check]` | 2つの立場を比較し、共有／固有要請・結合整合性・最小衝突コア・分岐決定要因を抽出 |
| `postulate prove <FILE> [--stance ID]` | Lean 4 カーネルで独立に演繹証明を検証（ゼロ `sorry`） |
| `postulate render <FILE> [--format text\|mermaid] [--no-verify]` | 論証ツリーまたは Mermaid DAG を描画（単一立場／立場差分） |
| `postulate fmt <FILE> [--out FILE]` | JSON IR または `.post` を正規 `.post` 構文へ整形 |
| `postulate parse <FILE> [--out FILE]` | `.post`（または JSON）を正規 Typed IR JSON へ変換 |
| `postulate dump-smt2 <FILE> --stance ID [--claim ID]` | 生成される SMT-LIB2 スクリプトを監査出力 |
| `postulate dump-lean <FILE> --stance ID [--claim ID]` | 生成される独立 Lean 4 証明コードを監査・拡張用に出力 |

---

## 現行スコープと誠実な限界（v0.2）

- **形式化の忠実性**: 本ツールは入力された形式 IR / `.post` のみを検証します。自然言語から形式表現への翻訳誤差は人間または外部エージェントの責任範囲です。
- **Lean 4 の実数算術**: Mathlib 非依存の Lean 4 コアバックエンドは `Prop`・型付き FOL・`Enum`・`Int` 断片を検証します。`Sort::Real` は不健全な浮動小数点／有理数近似を行わず、正直に `unsupported_fragment` を返します。
- **決定不能断片**: 複雑な量化子や非線形算術ではタイムアウトにより `unknown` を返す場合があります。`unknown` を `valid` や `invalid` に丸め込むことは一切しません。
- **単調論理に特化**: 非単調な敗北規則・確率・選好順序は設計上コアカーネルの対象外です。

---

## サポート範囲と Issue / PR 方針

本リポジトリは個人研究・検証ツールとして公開しており、**As-is / Best-effort** で提供されます（`1.0.0` 以前のバージョンでは応答時間や後方互換性の保証はありません）。

- **Issue**: 最小限の再現入力（`.post` または JSON）とソルバーバージョンを添えたバグ報告を歓迎します。
- **Pull Request**: [docs/CONTRACT.md](docs/CONTRACT.md) に沿った決定論的・LLM 非内蔵のスコープ内の改善を歓迎します。大きな設計変更を伴う場合は事前に Issue でご相談ください。

---

## ライセンス

以下のいずれかのライセンス（デュアルライセンス）の下で利用できます：

- Apache License, Version 2.0（[LICENSE-APACHE](LICENSE-APACHE)）
- MIT License（[LICENSE-MIT](LICENSE-MIT)）
