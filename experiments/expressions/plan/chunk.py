"""Share the materialize capture command, emitting bounded character lists."""
from pathlib import Path

path = Path("Capture.lean")
old = '    install `Live.letters (mkApp (mkConst ``List [.zero]) (mkConst ``Char)) (toExpr text.toList)'
new = old.replace("toExpr text.toList", "quoteLetters text")
helper = """def quoteLetters (text : String) : Expr :=
  let cs := text.toList
  let parts := (List.range ((cs.length + 127) / 128)).map fun i => (cs.drop (128*i)).take 128
  mkApp2 (mkConst ``List.flatten [.zero]) (mkConst ``Char) (toExpr parts)

"""
marker = "open Lean.Elab Command"
source = path.read_text()
assert source.count(old) == source.count(marker) == 1
path.write_text(source.replace(old,new).replace(marker,helper+marker))
