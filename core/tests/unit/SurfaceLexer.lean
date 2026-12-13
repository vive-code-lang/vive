-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Lexer

-- Adding whitespace after an incomplete hex token moves EOF by one column
-- without changing the tokens before it.
private def hexLookahead : Bool := Id.run do
  for (source, tokens) in [("0x", [("0", 1), ("x", 2)]), ("0xa_", [("0xa", 1), ("_", 4)])] do
    for text in [source, source ++ " "] do
      let .ok ts := Vive.Surface.lexFrame "hex.vive" text 1 | return false
      if ts.toList.map (fun t => (t.text, t.column)) != tokens ++ [("<eof>", text.length + 1)] then
        return false
  return true

#guard hexLookahead
