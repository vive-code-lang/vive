-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Callback.Workers.Provider
import Vive.C.Service.Body.Parser.Fork

/-! Read private generated workers together with the pthread launch block and its child trampoline. The existing pthread reader checks creation, captured fields, masking, join and all continuation labels. Resolve captured pointers against the worker frame and check that the two children refer to disjoint cells. -/
namespace Vive.C.Sync.Native

open Callback.Workers (Code Program Mode Actual Arm Fork Layout Block)
open Service.Body.Parser (Trampoline trampolines forkBlock)
open Scalar (Tokens)
open Mapped.Body (Vars)

def vars (fields : List Callback.Formal) : Vars :=
  fields.mapIdx fun i v =>
    let ty := if v.ty.base == "uint64_t" then Mapped.Body.CType.word else .object v.ty.base
    ⟨i,v.name,ty,v.ty.pointer⟩

private def capture (frame : Callback.Workers.Frame) (arg : Service.Body.Actual) : Option Actual := do
  let .reference i := arg | none
  let (_,obj) ← frame[i]?
  guard obj.mutable_
  return ⟨⟨obj.shape,true⟩,obj.start⟩

private def arm (frame : Callback.Workers.Frame) (a : Service.Body.Arm) : Option Arm := do
  guard (a.start == .direct && a.call.rows == .none)
  return ⟨a.call.symbol,←a.call.args.mapM (capture frame)⟩

def fork (ts : List Trampoline) (fields : Vars) (frame : Callback.Workers.Frame) (input : Tokens) :
    Option (Block × Tokens) := do
  let (site,rest) ← forkBlock ts fields input
  let .fork f := site.last | none
  let .conditional declined := f.mode | none
  guard (!f.channel && f.pending == 0)
  let l ← arm frame f.left
  let r ← arm frame f.right
  guard (Callback.Workers.separate (l.args ++ r.args))
  return (.fork ⟨l,r,declined,f.both,f.leftOnly,f.rightOnly,f.neither⟩,rest)

private def parallel (l : Layout) (extend : Callback.Workers.Parser.Extension) (text : String) : Option Code := do
  guard (text.startsWith "typedef struct {")
  let parts ← (text.splitOn "\n\n").mapM Scalar.Lexer.functionTokens
  let tokens := parts.flatten
  let (helpers,body) ← trampolines tokens.length tokens
  Callback.Workers.Parser.fromTokens l body fun vs frame =>
    let launch := fork helpers (vars vs) frame
    some <| match extend vs frame with
      | none => launch
      | some read => fun input => launch input <|> read input

def parseWith (l : Layout) (decls : List String) (extend : Callback.Workers.Parser.Extension) (text : String) :=
  ((Scalar.Lexer.functionTokens text).bind fun ts => Callback.Workers.Parser.fromTokens l ts extend) <|>
    Callback.Workers.parseAdapter decls text <|> parallel l extend text

def parse (l : Layout) (decls : List String) (text : String) := parseWith l decls (fun _ _ => none) text

def program (u : TranslationUnit) : Program :=
  u.definitions.filterMap (parse (Callback.Workers.layout u.declarations) u.declarations)

theorem definition {u : TranslationUnit} (h : Callback.Workers.find (program u) sym = some w) :
    ∃ text ∈ u.definitions, parse (Callback.Workers.layout u.declarations) u.declarations text = some w :=
  List.mem_filterMap.mp (List.mem_of_find?_eq_some h)

end Vive.C.Sync.Native
