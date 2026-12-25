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
vct solve --notation h8h9i8g9j8f9k8a1 --time 5 --optimize-defence 20
vct respond --notation h8h9i8g9j8f9k8a1 --solution G8 --history G8
vct play --notation h8h9i8g9j8f9k8a1
vct solve --cells position.json --side white --time 5
```

- `solve` は VCT を探索します。`--time` は制限時間（秒）、`--first J12` は初手の指定です（その手から勝てるかの判定用。`proven` の手順は必ず指定した手から始まり、他の手からの勝ちは使いません）。`not_found` は指定した手からの詰みが見つからなかったという意味で、不詰の証明ではありません。
- `solve --optimize-defence 20` は、勝ちを証明した後に受けを最適化します（VCF に入るまでが長く、攻めを妨げる受けを選び直します）。結果の `defence` に最適化前後の比較が入り、`line` は最適化後の手順です。時間内に終わらなければ元の手順のままです。
- `respond` は応手を返します。`--solution` に解答手順、`--history` に途中手順（攻め側から交互）を渡すと、最後の攻め手に対する受けの手を `reply` に返します。`status` は `five`・`illegal`・`missed_block`・`not_threat`・`book`・`forced`・`winning`・`refuted`・`unknown` のいずれかです。
- `play` は問題として解く対話モードです。攻め側の手を座標で入力するとエンジンが受けます。`undo` で一手戻し、`giveup` で解答表示、`quit` で終了します。`--solution` を省くと先に解いて受けを最適化した手順を使います。
- `vcf` は四追いを探索します。`--nodes` は探索ノードの上限です。
- `--notation` は黒から交互に打った座標の並びです。`A1` が左下、`A15` が左上です。
- `--cells` は左上から行順に並べた225要素の JSON 配列を読み込みます。空点は `0`、黒は `1`、白は `2` です。`--side black|white` で手番を指定します。攻め側は既定で手番の色になり、`--attacker black|white` で変更できます。

標準出力に JSON を1件返します。探索結果は `status` を参照してください。`solve` で詰みが検証済みなら `proven` と主手順 `line`、`vcf` で四追いが見つかれば `found` と `moves`、`finish` が返ります。終了コードが非ゼロの場合は標準エラーを参照してください。

余詰めと受け探索は同梱エンジンの Rust API で利用できます。余詰めは [`alternatives::find_alternatives` / `along_line`](crates/primula-engine/src/alternatives.rs)、受け探索は [`defence::search`](crates/primula-engine/src/defence.rs) です。CLI のサブコマンドは `solve` と `vcf` の2つです。

`solve` と `vcf` の実行記録（入力・結果・探索ログ）は、作業ディレクトリの `data/vct-cli-runs/` に保存されます。同じ局面の前回の記録があれば、時間の差も `comparison.jsonl` に残します。保存先は環境変数 `VCT_LOG_DIR` で変更できます。

## 依存関係と探索コード

- ビルドには Rust と Cargo が必要です。CLI は JSON の入出力に `serde_json` を使います。間接依存も含めて Cargo が取得します。
- VCT は同梱の `primula-engine` で計算します。`vct solve` は [`solve_vct`](crates/primula-engine/src/lib.rs) を呼び、[`dfpn.rs`](crates/primula-engine/src/dfpn.rs) が探索を、[`verify.rs`](crates/primula-engine/src/verify.rs) が証明の検証を担当します。
- 盤面と禁手の判定は、同梱の [`renju-core`](vendor/renju-core) が担当します。
