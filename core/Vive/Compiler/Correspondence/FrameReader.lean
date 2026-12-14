-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Commands
import Vive.Surface.Frame.Statements

namespace Vive.Compiler.Correspondence.Frame
open Core

/-- Elaborate tokens in the defining lexical environment. No checked body,
    PC, slot index or instruction is an input to the source reader. -/
def Source.elaborate (s : Source) (origin : String) : Result Surface.Frame.State := do
  let frame := s.enclosing.getD (s.declaration,s.signature)
  Surface.Frame.elaborate origin (some origin) (s.types.declaration frame.1) s.body
    s.environment (frame.2.formals.filter (·.brand.isSome)) s.defaults (observe := true)

/-- A labelled procedure can start with a row declaring its local storage. -/
def labelled (d : Vive.Source.Declaration) : Surface.Frame.ObservedBody :=
  match d.body[0]?.map (·.words) with
  | some ("locals" :: locals) => ⟨locals.toArray,d.body.extract 1 d.body.size,{},{},[]⟩
  | _ => ⟨#[],d.body,{},{},[]⟩

def observedBody (s : Source) (parent : Thunk (Result Surface.Frame.State)) : Result Surface.Frame.ObservedBody := do
  if s.slice?.any (·.original?.isNone) then return ⟨#[],#[],{},{},[]⟩
  let st ← parent.get
  let some o := st.observed | throw "missing lexical observations"
  if s.enclosing.isNone then return st.observedBody o
  let name := s.declaration.procedure.get!.name
  if let some inner := o.workers[name]? then return inner
  -- An environment adapter is generated alongside the lifted body.
  -- It moves fields and calls that body, without source expressions.
  let some adapter := st.helpers.find? (fun d => d.procedure.any (·.name == name))
    | throw s!"missing closure worker '{name}'"
  return labelled adapter

def readBody (s : Source) (origin : String) : Result Surface.Frame.ObservedBody :=
  observedBody s (Thunk.mk fun _ => s.elaborate origin)

def observedScript (s : Source) (input : Checked) (name origin : String)
    (scope : LinkedScope input) (observation : Result Surface.Frame.ObservedBody) : Result Script := do
  let body ← observation
  let o := body.expressions
  scriptFrom s input name origin body.locals body.lines {o with counts := ← s.resolveCounts o.counts} body.matchGuards scope

def readScript (s : Source) (input : Checked) (name origin : String)
    (scope : LinkedScope input := ⟨_,rfl⟩) : Result Script :=
  observedScript s input name origin scope (readBody s origin)

end Vive.Compiler.Correspondence.Frame
