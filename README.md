# Primula Search

連珠15路盤の VCT（詰み）と VCF（四追い）を探索する [MIT ライセンス](LICENSE)の CLI です。連珠ルールの判定には [Renjudevkits](https://github.com/nachirenju/Renjudevkits) の `renju-core` を同梱しています。

## ビルド

```sh
cargo build --release --locked -p primula-cli
```

実行ファイルは Windows では `target/release/vct.exe`、macOS と Linux では `target/release/vct` です。以下の `vct` は実行ファイルのパスに置き換えられます。

## 使い方

```sh
vct solve --notation h8h9i8g9j8f9k8a1 --time 5
vct vcf --notation h8h9i8g9j8f9k8a1 --nodes 2000000
vct solve --cells position.json --side white --time 5
```

- `solve` は VCT を探索します。`--time` は制限時間（秒）、`--first J12` は初手の指定です。
- `vcf` は四追いを探索します。`--nodes` は探索ノードの上限です。
- `--notation` は黒から交互に打った座標の並びです。`A1` が左下、`A15` が左上です。
- `--cells` は左上から行順に並べた225要素の JSON 配列を読み込みます。空点は `0`、黒は `1`、白は `2` です。`--side black|white` で手番を指定します。攻め側は既定で手番の色になり、`--attacker black|white` で変更できます。

標準出力に JSON を1件返します。探索結果は `status` を参照してください。`solve` で詰みが検証済みなら `proven` と主手順 `line`、`vcf` で四追いが見つかれば `found` と `moves`、`finish` が返ります。終了コードが非ゼロの場合は標準エラーを参照してください。

余詰めと受け探索は同梱エンジンの Rust API で利用できます。余詰めは [`alternatives::find_alternatives` / `along_line`](crates/primula-engine/src/alternatives.rs)、受け探索は [`defence::search`](crates/primula-engine/src/defence.rs) です。CLI のサブコマンドは `solve` と `vcf` の2つです。

## 依存関係と探索コード

- ビルドには Rust と Cargo が必要です。CLI は JSON の入出力に `serde_json` を使います。間接依存も含めて Cargo が取得します。
- VCT は同梱の `primula-engine` で計算します。`vct solve` は [`solve_vct`](crates/primula-engine/src/lib.rs) を呼び、[`dfpn.rs`](crates/primula-engine/src/dfpn.rs) が探索を、[`verify.rs`](crates/primula-engine/src/verify.rs) が証明の検証を担当します。
- 盤面と禁手の判定は、同梱の [`renju-core`](vendor/renju-core) が担当します。
