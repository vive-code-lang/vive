-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Lexer

-- Adding whitespace after an incomplete numeral moves EOF by one column
-- without changing the tokens before it.
private def radixLookahead : Bool := Id.run do
  for (source, tokens) in [
      ("0x", [("0", 1), ("x", 2)]), ("0xa_", [("0xa", 1), ("_", 4)]),
      ("0b2", [("0", 1), ("b2", 2)]), ("0b1_02", [("0b1_0", 1), ("2", 6)])] do
    for text in [source, source ++ " "] do
      let .ok ts := Vive.Surface.lex "digits.vive" text 1 | return false
      if ts.toList.map (fun t => (t.text, t.column)) != tokens ++ [("<eof>", text.length + 1)] then
        return false
  return true

#guard radixLookahead

#guard (Vive.Surface.lex "marks.vive" "\"π//\" # hidden\n/* α */$`x`" 4).toOption.any fun ts =>
  ts.toList.map (fun t => (t.text,t.line,t.column)) ==
    [("\"π//\"",4,1), ("$",5,8), ("`x`",5,9), ("<eof>",5,12)]
