-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Region.Kernel
import Vive.C.Views.Worker.Dispatch

/-!
# Binding both native helpers to their conditional worker entry

A complete worker contains two helpers, its declaration, a guarded
result publication and the ordinary labeled body. The partition
retains every line. The helper prototype binds each formal to a
specific length, view address, scalar or result object of the
enclosing worker. When the shape test declines, the next statement
is the ordinary worker's entry jump.
-/

namespace Vive.C.Views.Region

structure Sections where
  helpers : String
  header : String
  decision : String
  tail : String

def Sections.source (s : Sections) := String.intercalate "\n" [s.helpers,s.header,s.decision,s.tail]
def Sections.ordinary (s : Sections) := s.header ++ "\n" ++ s.tail

namespace Parser
open Floating.Ambient.Reader

private def splitAt (s boundary : String) : Option (String × String) :=
  match s.splitOn boundary with
  | first::next::more => some (first,String.intercalate boundary (next::more))
  | _ => none

def sections (src : String) : Option {s : Sections // s.source = src} := do
  let (funs,worker) ← splitAt src "\nVV_IEEE_NATIVE_END\n"
  let (prologue,body) ← splitAt worker "\n{\n"
  let (test,rest) ← splitAt body "\n}\n}\n"
  let pieces := Sections.mk (funs ++ "\nVV_IEEE_NATIVE_END") prologue ("{\n" ++ test ++ "\n}\n}") rest
  if h : pieces.source = src then return ⟨pieces,h⟩ else none

def signature (text : String) : Option (String × Vars) := do
  let .name "static" :: .name "inline" :: ts ← Packed.tokens text | none
  let (sym,params,.symbol "{" :: tail) ← Views.Parser.declarations.signature ts | none
  let (_,[]) := Views.Parser.declarations.locals tail | none
  return (sym,params)

private def lvalue (v : Variable) := if v.mode.pointer then "(*" ++ v.name ++ ")" else v.name

private def actual (vars : Vars) : Kind × Nat → Option String
  | (kind,i) => do
    let v ← vars[i]?
    let x := lvalue v
    match kind with
    | .length | .data =>
      guard (v.mode.kind == .bytes false)
      return if kind == .length then x ++ ".len" else x ++ ".data"
    | .word =>
      guard (v.mode.kind == .word)
      return x
    | .scalar p =>
      guard (v.mode.kind == .word && v.word32 == (p == .binary32))
      return fromBits p ++ "(" ++ x ++ ")"
    | .output p =>
      guard (v.mode.kind == .word && v.word32 == (p == .binary32) && v.mode.pointer)
      return "&result" ++ toString i

def arguments (vars : Vars) (params : Params) : Read Unit := do
  let some args := params.mapM (actual vars) | failure
  expect ("(" ++ String.intercalate ", " args ++ ")")

private def verifyDispatch (k : Kernel) (vars : Vars) : Read Unit := do
  let i := k.data.output
  let some v := vars[i]? | failure
  let p := if k.data.typed then k.data.p else .binary64
  let result := "result" ++ toString i
  let dest := lvalue v
  expect ("{ " ++ uint p ++ " " ++ result ++ "; if (" ++ k.shape.name)
  arguments vars k.shape.params
  expect (") { if (!" ++ k.data.name)
  arguments vars k.data.params
  expect (") return false; " ++ dest ++ " = " ++ result ++ "; return true; } }")

def routes (k : Kernel) (vars : Vars) (text : String) := complete (verifyDispatch k vars) text

end Parser

structure Binding (src : String) where
  sections : Sections
  kernel : Kernel
  symbol : String
  params : Vars
  exact_ : sections.source = src
  parsed : Parser.parseKernel sections.helpers = some kernel
  header : Parser.signature sections.header = some (symbol,params)
  called : Parser.routes kernel params sections.decision = some ()

def binding (src : String) : Option (Binding src) := do
  let ⟨parts,same_⟩ ← Parser.sections src
  match a : Parser.parseKernel parts.helpers, b : Parser.signature parts.header with
  | some k,some (symbol,params) =>
    if c : Parser.routes k params parts.decision = some () then
      return ⟨parts,k,symbol,params,same_,a,b,c⟩
    none
  | _,_ => none

end Vive.C.Views.Region
