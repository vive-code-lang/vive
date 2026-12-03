-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Borrowed.FrameLaw
import Vive.Compiler.Correspondence.Lexical.Frontend
import Vive.Compiler.Correspondence.Lexical.Services.Exits

/-! Read the original checked functions with their named view and value
    formals. The stateful model resolves module calls directly. The
    verifier also accepts an independently retained catalog. -/
namespace Vive.Compiler.Correspondence.Lexical.Borrowed
open Core (Checked CheckedProc Result)
open Core.Reference

private structure Authored where
  types : Surface.TypeEnv
  fn : Surface.CheckedFunction
  resolve : String → Option String

private abbrev Sources := String → Result Authored

private def moduleSource (m : Surface.CheckedModule) : Sources := fun key =>
  match findFunction m key with
  | none => .error s!"missing source procedure '{key}'"
  | some f => .ok ⟨m.types,f,some⟩

private def catalogValue (c : Catalog) (key : String) : Result Expression.Source := do
  let .value s ← c.retained key | throw "expected a retained value procedure"
  if s.adapter?.isSome then throw "generated adapter requires its own interpretation"
  return s

private def catalogSource (c : Catalog) : Sources := fun key => do
  let s ← catalogValue c key
  return ⟨s.types,s.fn,(s.names[·]?)⟩

private def define (s : Authored) := (Declaration.read s.types s.fn).map (fun v => Definition.mk v s.resolve)
private def program (sources : Sources) : Program := {find := fun k => ((sources k).bind define).toOption}

def Program.ofModule (m : Surface.CheckedModule) : Program := program (moduleSource m)

def Program.catalog (c : Catalog) : Program := program (catalogSource c)

theorem Program.ofModule_iff : ofModule m k = some d ↔
    ∃ f decl, findFunction m k = some f ∧ Declaration.read m.types f = .ok decl ∧ d = ⟨decl,some⟩ := by
  cases h : findFunction m k with
  | none => simp [ofModule,program,moduleSource,h,Except.bind,Except.toOption]
  | some f =>
    cases r : Declaration.read m.types f <;>
      simp [ofModule,program,moduleSource,h,define,r,Except.bind,Except.toOption,Except.map,eq_comm]

theorem Program.retained (read : catalog c key = some d) :
    ∃ source, c.retained key = .ok (.value source) ∧ Declaration.read source.types source.fn = .ok d.decl ∧
      d.resolve = (source.names[·]?) := by
  cases orig : c.retained key <;> simp [catalog,program,catalogSource,catalogValue,orig,Except.bind,bind,Except.toOption] at read
  rename_i body
  cases body with
  | framed _ => simp [throw,Except.bind] at read
  | value s =>
    cases a : s.adapter?.isSome <;> simp [a,throw,pure,Except.pure,Except.bind] at read
    cases r : Declaration.read s.types s.fn <;> simp [define,r,Except.map] at read
    cases read
    exact ⟨s,rfl,r,rfl⟩

private def verifier (reader : Sources) (hint : String → Authored → CheckedProc → Result Hints) (size : Nat) :
    Verifier (program reader) where
  read := fun key =>
    match h : reader key with
    | .error e => .error e
    | .ok src =>
      match r : define src with
      | .error why => .error why
      | .ok d => .ok (⟨d,by simp [program,h,r,Except.bind,Except.toOption]⟩,hint key src)
  calls := fun key => (reader key).toOption.elim [] (fun s => Verifier.targets s.fn s.resolve)
  size := size

def frontendVerifier (f : Surface.Frontend) (named : Selection.Names) (targets : Std.HashMap String String := {}) :
    Result (Verifier (Program.ofModule f.checked) × (String → String)) := do
  let (plan,symbol) ← frontendHints f named targets
  return (verifier (moduleSource f.checked) (fun _ s => plan s.fn) f.checked.functions.size,symbol)

def certifyFrontend (f : Surface.Frontend) (graph : Checked) (named : Selection.Names) (name target : String)
    (denials : Denials := []) (nominal := false) : Result (Certificate (Program.ofModule f.checked) graph name target denials false nominal) := do
  let (read,symbol) ← frontendVerifier f named
  verify read graph symbol name target denials false nominal

def plans (catalog : Catalog) : Conventions := fun key =>
  let source := (catalogValue catalog key).toOption
  let layout := source.bind (fun s => s.layouts[s.fn.decl.name.text]?)
  layout.elim {} (fun l => ⟨l.checkedInputs,(Encoding.ofLayout l).toOption.getD .packet⟩)

def catalogVerifier (catalog : Catalog) : Verifier (Program.catalog catalog) :=
  let hint := fun key (_ : Authored) q => do hints (← catalogValue catalog key) q
  let v := verifier (catalogSource catalog) hint catalog.bodies.size
  {v with plans := plans catalog}

def certifyProgram (catalog : Catalog) (graph : Checked) (named : Selection.Names) (root : String)
    (denials : Denials := []) (nominal := false) (encoding := Encoding.packet) :
    Result (Certificate (Program.catalog catalog) graph root root denials false nominal encoding) :=
  verify (catalogVerifier catalog) graph (physical named) root root denials false nominal encoding

def Program.resolved (source : Result Surface.Frontend) : Result Program :=
  source.map (fun front => ofModule front.checked)

def Program.fromText (text : String) := resolved (resolveText text)
def Program.fromFiles (files : Vive.Source.Files) := resolved (resolveFiles files)

end Vive.Compiler.Correspondence.Lexical.Borrowed
