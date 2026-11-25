# renju-core

盤面、座標、着手、禁手判定、8 対称変換を提供します。

```rust
use renju_core::*;
let position = Position::new(Board::empty(), Stone::Black, RuleSpec::Renju, PlayContext::FreePlay);
let mut game = Game::from_position(position)?;
game.play(Coord::parse_label("H8")?)?;
game.undo();
game.redo();
# Ok::<(), Error>(())
```

座標は左上 (0, 0)、盤面配列は 225 点です。`Game` は通常対局、`BoardEditor` は明示的な研究配置を扱います。黒の禁手と正確な五連は `Position` の規則を利用します。
