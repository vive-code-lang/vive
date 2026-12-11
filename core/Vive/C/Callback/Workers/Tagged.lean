-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Callback.Workers.Parser

/-! Read a two-arm tagged union containing a word or a single-word record. The two arms use the same C type. Its representation requires two cells, the discriminant and one active payload. Extraction checks that the arm is active even when the emitted trailing case elides a redundant tag test. -/
namespace Vive.C.Callback.Workers.Tagged

open Scalar (Tokens Place)
open Scalar.Header (consume)

private def declaration (text : String) : Option (String × String) := do
  let (pre,last::_) := (text.splitOn "\n").span (!·.startsWith "}") | none
  let tokens ← Scalar.Lexer.tokenize (String.intercalate "\n" (pre ++ [last]))
  let .name item :: rest ← consume "typedef struct { uint8_t tag; union { struct {" tokens | none
  guard (item == "uint64_t" || Scalar.Lexer.identifier item)
  let [.name name,.symbol ";"] ← consume ("f0; }; struct { " ++ item ++ " f1; }; }; }") rest | none
  guard (Scalar.Lexer.identifier name)
  return (name,item)

def layout (ds : List String) : Layout :=
  let marker := "typedef struct { uint8_t tag;"
  let orig := Workers.layout ds
  let unions := ds.flatMap fun d => ((d.splitOn marker).drop 1).filterMap fun part => declaration (marker ++ part)
  {orig with unions := unions.filter (fun (_,x) => x == "uint64_t" || orig.products.lookup x == some 1)}

private def place (ts : Tokens) : Option (Place × Tokens) := do
  let (.outer id,rest) ← Scalar.Parser.object {} ts | none
  return (id,rest)

private def writes (ts : Tokens) : Option (Place × Place × String × Tokens) := do
  let (a,.symbol "=" :: tail) ← place ts | none
  let (b,.symbol ";" :: tail) ← place tail | none
  let (l,tail) ← Scalar.Parser.jump tail
  return (a,b,l,tail)

private def carrier (l : Layout) (frame : Frame) (p : Place) : Option (Object × Shape) := do
  let obj ← object frame p
  let .tagged _ item := obj.shape | none
  return (obj,←l.shape item)

private def arm : String → Option Nat
  | "f0" => some 0
  | "f1" => some 1
  | _ => none

private def inject (l : Layout) (frame : Frame) (ts : Tokens) : Option (Block × Tokens) := do
  let (.field p "tag",.symbol "=" :: .number n :: .symbol ";" :: tail) ← place ts | none
  let (.field q f,src,id,rest) ← writes tail | none
  guard (q == p && arm f == some n)
  let (dst,kind) ← carrier l frame p
  let arg ← object frame src
  guard (dst.mutable_ && arg.shape == kind)
  return (.set [(dst.start,.word n.toUInt64),(dst.start+1,.cell arg.start)] id,rest)

private def test (ts : Tokens) : Option (Place × Nat × String × Tokens) := do
  let .name "if" :: .symbol "(" :: tail := ts | none
  let (e,.symbol ")" :: tail) ← Scalar.Parser.expression {} tail | none
  let .unary .logicalNot (.binary .eq (.load (.outer (.field p "tag"))) (.literal _ (.ofNat n))) := e | none
  let (no,tail) ← Scalar.Parser.jump tail
  return (p,n,no,tail)

private def project (l : Layout) (frame : Frame) (ts : Tokens) : Option (Block × Tokens) := do
  let gated := test ts
  let (p,.field q f,yes,rest) ← writes (gated.map (·.2.2.2) |>.getD ts) | none
  let n ← arm f
  let (src,kind) ← carrier l frame q
  let dst ← object frame p
  guard (dst.mutable_ && dst.shape == kind)
  guard (gated.all (fun (base,k,_,_) => base == q && k == n))
  return (.extract src.start n.toUInt64 dst.start yes (gated.map (·.2.2.1)),rest)

def label (l : Layout) : Parser.Extension := fun _ frame =>
  if frame.any (fun (_,v) => v.shape matches .tagged ..) then
    some (fun ts => inject l frame ts <|> project l frame ts)
  else none

end Vive.C.Callback.Workers.Tagged
