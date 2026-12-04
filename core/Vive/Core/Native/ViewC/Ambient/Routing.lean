-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Ambient.Contract
import Vive.C.Views.Ambient.Program
import Vive.Core.Native.ViewC.Foreign.Routing

/-! Bind the source operation to the handler selected by the C
    worker symbol. Numeric and data providers use the same checked
    transfer and continuation plan as ordinary worker calls. -/
namespace Vive.Core.Native.ViewC.Ambient
open Reference
open FloatingC.Ambient (Leaf)
open ViewC.Foreign (Catalog)
open ViewC.Group (Endpoint Member Bridge)
open C.Views.Call (Site)

open C.Views.Ambient (parameters)
variable {p : Checked} {texts : List String}

structure Adapter (p : Checked) (texts : List String) (q : CheckedProc) (sym : String) where
  leaf : Leaf p texts q.decl.name sym
  same : leaf.proc = q
  arity : q.decl.args.length = (parameters leaf.handler).length

theorem Adapter.selected (a : Adapter p texts q sym) : p.findProc? q.decl.name = some q :=
  a.leaf.selected.trans (congrArg some a.same)

theorem Adapter.native (a : Adapter p texts q sym) : q.decl.nativeLeaf = some (.ambient a.leaf.op) := by
  have ident := a.leaf.declared
  rwa [a.same] at ident

abbrev Adapter.endpoint (a : Adapter p texts q sym) : Endpoint p :=
  ⟨(q.decl.name,sym),q,a.selected,[],parameters a.leaf.handler,[],a.arity⟩

structure Binding (f : Member p texts) (loc : String) (q : CheckedProc) (xs : List Nat) (ws : List CallWindow) (y n : Nat) where
  site : Site
  found : f.worker.fetch loc = some (.call site)
  unresolved : C.Views.Program.resolve texts site.symbol = none
  adapter : Adapter p texts q site.symbol
  plan : Bridge f adapter.endpoint site xs ws y n

inductive Bound (reg : Catalog) (ds : List String) (f : Member p texts) (loc : String)
    (q : CheckedProc) (xs : List Nat) (ws : List CallWindow) (y n : Nat) : Prop where
  | numeric (b : Binding f loc q xs ws y n)
  | data (b : Foreign.Binding reg ds f loc q xs ws y n) (absent : C.Floating.Ambient.resolve texts b.site.symbol = none)

abbrev rule (reg : Catalog) (ds : List String) : Group.ExternalRule p texts := Bound reg ds

private def adapter (t : FloatingC.Ambient.Tables texts) (q : CheckedProc) (found : p.findProc? q.decl.name = some q)
    (sym : String) : Result (Adapter p texts q sym) := do
  let leaf ← t.lookup p q.decl.name sym
  if n : q.decl.args.length = (parameters leaf.handler).length then
    return ⟨leaf,Option.some.inj (leaf.selected.symm.trans found),n⟩
  throw s!"{sym}: numerical handler arity"

private def bindSite (idx : Foreign.Index texts) (t : FloatingC.Ambient.Tables texts) (reg : Catalog) (ds : List String)
    (q : CheckedProc) (selected : p.findProc? q.decl.name = some q) (f : Member p texts) (loc : String)
    (xs : List Nat) (ws : List CallWindow) (y n : Nat) : Result (PLift (Bound reg ds f loc q xs ws y n)) :=
  match found : f.worker.fetch loc with
  | some (.call site) => do
    if missing : (t.resolve site.symbol).isNone then
      let b ← Foreign.binding idx reg ds f loc q selected xs ws y n
      have eq := C.Views.Block.call.inj (Option.some.inj (b.found.symm.trans found))
      have absent : C.Floating.Ambient.resolve texts b.site.symbol = none := by rw [eq,t.spec]; exact Option.isNone_iff_eq_none.mp missing
      return ⟨.data b absent⟩
    if external : (idx.workers.get C.Views.Callable.name site.symbol).isNone then
      let a ← adapter t q selected site.symbol
      let plan ← Group.bridge f a.endpoint site xs ws y n
      return ⟨.numeric ⟨site,found,by simpa [C.Views.Program.resolved] using external,a,plan⟩⟩
    throw s!"{site.symbol}: numerical handler also resolves to a worker"
  | _ => .error s!"{q.decl.name}: missing provider call"

def reader (idx : Foreign.Index texts) (t : FloatingC.Ambient.Tables texts) (reg : Catalog) (ds : List String) :
    Group.ProviderReader (p := p) (texts := texts) (rule reg ds) :=
  fun f loc i => match i with
  | .step (.call name [] xs ws) y n => match hit : p.findProc? name with
    | some q => do
      if ext : q.decl.nativeLeaf.isSome ∧ q.decl.callback.isNone then
        have sel : p.findProc? q.decl.name = some q := by
          have h : p.procs.find? (·.decl.name == name) = some q := by simpa using hit
          have eq : q.decl.name = name := by simpa using List.find?_some h
          rwa [eq]
        let b ← bindSite idx t reg ds q sel f loc xs ws y n
        return some ⟨.call hit ext.1 ext.2 b.down⟩
      return none
    | none => .ok none
  | _ => .ok none

abbrev Image (reg : Catalog) (p : Checked) (name sym : String) (u : C.TranslationUnit) :=
  Group.Image p name sym u .entire (rule reg u.declarations)

def inspect (reg : Catalog) (p : Checked) (name sym : String) (u : C.TranslationUnit) :
    Result (Image reg p name sym u) := do
  let skip := fun key => (p.findProc? key).any (·.decl.nativeLeaf.isSome)
  let idx := C.Views.Program.index u.definitions
  let workers ← Group.members p u.definitions (name,sym) skip idx
  let handlers := C.Scalar.DefinitionIndex.prepare C.Views.Foreign.Parser.read u.definitions
  let numeric := FloatingC.Ambient.Tables.prepare u.definitions
  Group.group .entire sym u workers (reader ⟨idx,handlers⟩ numeric reg u.declarations)

end Vive.Core.Native.ViewC.Ambient
