-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std

/-! Tokens of the EBNF notation used to describe Surface productions. -/
namespace ViveProofs.Grammar.Notation

inductive Token where
  | name (word : String)
  | literal (text : String)
  | mark (c : Char)
  deriving Repr, DecidableEq

private inductive Mode where
  | plain (word : String)
  | quoted (text : String)
  | comment

private def flush (word : String) (out : List Token) :=
  if word.isEmpty then out else .name word :: out

private def tokens : List Char → Mode → List Token → Except String (List Token)
  | [], .plain word, out => .ok (flush word out).reverse
  | '(' :: '*' :: rest, .plain word, out => tokens rest .comment (flush word out)
  | '"' :: rest, .plain word, out => tokens rest (.quoted "") (flush word out)
  | c :: rest, .plain word, out =>
    if c.isAlpha || c == '_' || (!word.isEmpty && (c.isDigit || c == '-')) then
      tokens rest (.plain (word.push c)) out
    else if c.isWhitespace then
      tokens rest (.plain "") (flush word out)
    else if "=;,|{}[]()".contains c then
      tokens rest (.plain "") (.mark c :: flush word out)
    else .error s!"unexpected EBNF character '{c}'"
  | [], .comment, _ => .error "unterminated EBNF comment"
  | '*' :: ')' :: rest, .comment, out => tokens rest (.plain "") out
  | _ :: rest, .comment, out => tokens rest .comment out
  | [], .quoted _, _ => .error "unterminated EBNF literal"
  | '"' :: rest, .quoted text, out => tokens rest (.plain "") (.literal text :: out)
  | '\\' :: c :: rest, .quoted text, out =>
    if c == '\\' || c == '"' then tokens rest (.quoted (text.push c)) out
    else .error s!"unknown EBNF escape '\\{c}'"
  | c :: rest, .quoted text, out => tokens rest (.quoted (text.push c)) out

/-- Read production names, quoted terminals and combinators, skipping
    whitespace and comments delimited by parentheses and asterisks. -/
def scan (text : String) : Except String (List Token) :=
  tokens text.toList (.plain "") []

end ViveProofs.Grammar.Notation
