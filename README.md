# Primula Search

連珠15路盤の VCT・VCF 探索エンジンとコマンドラインクライアントです。Rust アプリにはライブラリとして組み込めます。他の言語からは CLI の JSON 出力を使えます。

## 構成と依存関係

- `crates/primula-engine` は Primula の探索、証明検証、最短化、余詰め、受け探索を収録しています。開発版の探索エンジンをこのフォルダへ複製しています。
- `crates/primula-cli` は文字棋譜または石配置を読み、VCT・VCF の結果を JSON で出力する CLI です。
- `vendor/renju-core` は MIT 版ルールクレートの同梱コピーです。探索中の黒の禁手判定と、証明検証時の合法性・勝敗判定をこのクレートに委ねています。GUI、棋譜形式用の `renju-record`、実棋譜データは配布範囲から外しています。

このフォルダの Primula コードは [MIT](LICENSE) です。ルール依存の扱いと公開前に確認する事項は [公開範囲と依存ライセンス](RELEASE.md) を参照してください。

## ビルド

Rust 1.95.0 で確認しています。MIT 版 `renju-core` は `vendor/renju-core` に同梱されています。依存関係の詳細は [RELEASE.md](RELEASE.md) に記載しています。

```text
cargo build --release --locked -p primula-cli
cargo test --locked -p primula-engine
cargo run --locked -p primula-engine --example search
```

実行ファイルは Windows で `target/release/vct.exe`、macOS / Linux で `target/release/vct` です。

## CLI から呼ぶ

```text
vct solve --notation h8h9i8g9j8f9k8a1 --time 5
vct vcf --notation h8h9i8g9j8f9k8a1 --nodes 2000000
vct solve --cells position.json --side white --attacker white --time 10
```

- `--notation` は黒から交互に並べた座標です。連結、空白、カンマ、セミコロン区切りを受け付けます。座標は `A1` が左下、`A15` が左上です。
- `--cells` は 225 要素の JSON 配列です。左上 `A15` から行順に並べ、`0` は空点、`1` は黒、`2` は白です。この入力では `--side` で手番を指定します。両コマンドとも `--attacker` の既定は手番です。
- `solve` は検証付き VCT です。制限時間は既定30秒で、`--first J12` で初手を限定できます。結果には `status`、`attacker`、`line`、`nodes`、`search_ms`、`verify_ms`、`verification_error` が入ります。主手順の各要素は `at`、`stone`、`threat` です。検証済みの勝ちは `proven`、時間切れは `timeout`、検証失敗は `verify_failed` です。`not_found` は探索条件下で VCT が未検出という意味です。
- `vcf` は四追い専用です。制限は時間でなくノード予算で、既定は200万です。結果は `found`、`not_found`、`unknown` のいずれかです。`moves` は攻め側から交互に打つ途中手順で、決着は `finish` の `kind` と `points` に入ります。`kind` は `five`、`double_four`、`forbidden_stop` のいずれかです。

他言語のアプリからは、引数配列を渡してプロセスを起動し、標準出力の JSON 1件を読みます。探索の成否は JSON の `status` を見ます。終了コードが非ゼロの場合は、引数・入力・実行系のエラーとして標準エラーを読みます。UI を止めないよう、呼び出しはバックグラウンドで実行してください。

```python
import json
import subprocess

completed = subprocess.run(
    ["vct", "solve", "--notation", "h8h9i8g9j8f9k8a1", "--time", "5"],
    capture_output=True, text=True, encoding="utf-8", check=True,
)
result = json.loads(completed.stdout)
if result["status"] == "proven":
    print(result["line"])
```

## Rust アプリに組み込む

```toml
[dependencies]
primula-engine = { path = "../primula-search/crates/primula-engine" }
```

型は `primula_engine::renju_core` から取り込めます。

```rust
use primula_engine::renju_core::{Board, PlayContext, Position, RuleSpec, Stone};
use primula_engine::{solve_vct, SolveOptions, VctStatus};
use std::sync::{atomic::AtomicBool, Arc};
use std::time::Duration;

fn analyse(cells: &[u8], side: Stone) -> Result<(), Box<dyn std::error::Error>> {
    let board = Board::try_from_cells(cells)?;
    let position = Position::new(board, side, RuleSpec::Renju, PlayContext::FreePlay);
    let options = SolveOptions { time_limit: Duration::from_secs(5), ..Default::default() };
    let cancel = Arc::new(AtomicBool::new(false));
    let result = solve_vct(&position, side, &options, cancel);
    if result.status == VctStatus::Proven {
        for (at, stone, _) in result.main_line {
            println!("{stone:?} {}", at.label());
        }
    }
    Ok(())
}
```

実行できる例は [crates/primula-engine/examples/search.rs](crates/primula-engine/examples/search.rs) にあります。GUI では探索をワーカースレッドで実行し、中止する場合は呼び出し前に共有した `AtomicBool` を `true` にします。VCF だけなら `solve_vcf`、受け探索なら手番を受け側にした `defence::search` を使います。

`SolveOptions { prune: true, ..Default::default() }` で攻め候補の枝刈りを有効にできます。候補を省くため、詰みを発見できない場合があります。既定では無効です。通常の `verify: true` では見つかった証明を検証します。
