-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Rule
import Vive.Core.Reference.Library.Call

/-! The client selects the root of its original admitted program.
    Resolve public library entries to the concrete workers in that
    selection, retaining the specialization and method dispatch. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Client
variable {lib : Inventory files}
local instance : DecidableEq ProcInstance := fun a b => decidable_of_iff ((a == b) = true) beq_iff_eq
structure Root (input : Checked) (name : String) where
  graph : Checked
  names : List (ProcInstance × String)
  picked : input.prepareRoots name=.ok (graph,names)
def Root.capture (input : Checked) (name : String) : Result (Root input name) :=
  match h : input.prepareRoots name with
  | .ok (g,table) => .ok ⟨g,table,h⟩
  | .error err => .error err

def Root.table (s : Root input name) :=
  if s.names.isEmpty then s.graph.procs.map (fun q => (ProcInstance.mk q.decl.name [],q.decl.name)) else s.names
def Origin (a b : Proc) := a.sourceName=b.sourceName ∧ a.origin=b.origin
instance (a b : Proc) : Decidable (Origin a b) := by unfold Origin; infer_instance

/-- The named input and selected procedure are both identified by the
    specialization table. With a reusable graph the original names
    appear directly and the type tuples are empty. -/
structure Binding (s : Root input root) where
  inst : ProcInstance
  symbol : String
  recorded : (inst,symbol)∈s.table
  before : CheckedProc
  named : input.findProc? inst.name=some before
  proc : CheckedProc
  found : s.graph.findProc? symbol=some proc
  origin : Origin proc.decl before.decl
def Binding.lookup? (s : Root input root) (name : {k // k∈s.table}) : Option (Binding s) :=
  match h : input.findProc? name.val.1.name,s' : s.graph.findProc? name.val.2 with
  | some x,some y =>
    if o : Origin y.decl x.decl then some ⟨name.val.1,name.val.2,name.property,x,h,y,s',o⟩ else none
  | _,_ => none
def Root.bindings (s : Root input root) := s.table.attach.filterMap (Binding.lookup? s)

def methodName (e : Entry lib) :=
  let d := e.val.proc
  let physical := lib.checked.procs.find? (fun w => w.decl.isMethod && decide (Origin w.decl d))
  (physical.map (·.decl.name)).getD d.name
def request (q : Query lib) := ProcInstance.mk (methodName q.authored) q.types
theorem methodName_origin (e : Entry lib) :
    methodName e = e.val.proc.name ∨ ∃ w∈lib.checked.procs, w.decl.name = methodName e ∧
      w.decl.isMethod = true ∧ Origin w.decl e.val.proc := by
  unfold methodName
  dsimp only
  cases hit : lib.checked.procs.find? (fun w => w.decl.isMethod && decide (Origin w.decl e.val.proc)) with
  | none => exact .inl rfl
  | some w =>
    have prop := List.find?_some hit
    refine .inr ⟨w,List.mem_of_find?_eq_some hit,rfl,?_⟩
    simpa using prop

variable {s : Root lib.checked root}
/-- An ordinary public declaration retains its source origin and type
    arguments through lowering. A method has an explicit dispatch to
    the recorded concrete instance, possibly a private implementation. -/
def Resolves (q : Query lib) (b : Binding s) : Prop :=
  if q.proc.isMethod then (lib.checked.methods.select (request q)).toOption=some b.inst
  else b.inst.types=q.types ∧ Origin b.before.decl q.proc
instance (q : Query lib) (b : Binding s) : Decidable (Resolves q b) := by unfold Resolves; infer_instance
abbrev Installed (s : Root lib.checked root) (q : Query lib) := {b : Binding s // Resolves q b}
def Binding.install? (b : Binding s) (q : Query lib) : Option (Installed s q) :=
  if h : Resolves q b then some ⟨b,h⟩ else none
def Root.lookup? (q : Query lib) (s : Root lib.checked root) :=
  s.bindings.findSome? (fun b => b.install? q)

variable {q : Query lib}
theorem Installed.ordinary (r : Installed s q) (h : q.proc.isMethod=false) :
    r.val.inst.types=q.types ∧ Origin r.val.proc.decl q.proc := by
  have spec := r.property
  simp only [Resolves,h,Bool.false_eq_true,↓reduceIte] at spec
  exact ⟨spec.1,r.val.origin.1.trans spec.2.1,r.val.origin.2.trans spec.2.2⟩
theorem Installed.dispatch (r : Installed s q) (h : q.proc.isMethod=true) :
    lib.checked.methods.select (request q)=.ok r.val.inst := by
  have spec := r.property
  simp only [Resolves,h,↓reduceIte] at spec
  cases sel : lib.checked.methods.select (request q) <;> simp [sel,Except.toOption] at spec; rw [spec]

/-- Identify the target extracted by an instruction reader as the
    implementation of a particular public procedure or method. -/
def Root.link? (q : Query lib) (s : Root lib.checked root) (callee : Reference.Library.Worker s.graph P) :
    Option {i : Installed s q // i.val.proc = callee.proc} := do
  let b ← s.lookup? q
  if eq : b.val.symbol = callee.name then
    return ⟨b,by
      have found := callee.found
      rw [Reference.Machine.findProc,←eq,b.val.found] at found
      exact Except.ok.inj found⟩
  none

/-- Preserve the request before method dispatch, with the enclosing
    caller's type arguments substituted. This includes receiver and
    family bindings whose type tuples depend on the caller. -/
def Binding.calls (b : Binding s) := (b.before.calleesAt b.inst.types).toOption.getD []
theorem Binding.requested (b : Binding s) {req : ProcInstance} (h : req∈b.calls) :
    ∃ xs, b.before.calleesAt b.inst.types=.ok xs ∧ req∈xs := by
  cases found : b.before.calleesAt b.inst.types with
  | ok xs => exact ⟨xs,rfl,by simpa [calls,found,Except.toOption] using h⟩
  | error _ => simp [calls,found,Except.toOption] at h
abbrev Row (s : Root lib.checked root) := Sigma (Installed s)
def explicitTuples (e : Entry lib) := e.val.signature.methodBindings?.getD []
def requestedTuples (calls : List ProcInstance) (e : Entry lib) :=
  let name := methodName e
  (calls.filter (·.name == name)).map (·.types)
def tuples (calls : List ProcInstance) (b : Binding s) (e : Entry lib) :=
  if e.val.proc.isMethod then (requestedTuples calls e ++ explicitTuples e).eraseDups
  else [b.inst.types]
def Binding.project (b : Binding s) (calls : List ProcInstance) (e : Entry lib) : List (Row s) :=
  (tuples calls b e).filterMap fun ts =>
    let q := Query.mk e ts
    (b.install? q).map (Sigma.mk q)
def within (lib : Inventory files) {s : Root lib.checked root} (bindings : List (Binding s)) (calls : List ProcInstance) :=
  let declarations := lib.exports.attach
  bindings.flatMap fun b => declarations.flatMap (b.project calls)
def Root.rows (lib : Inventory files) (s : Root lib.checked root) :=
  let bindings := s.bindings
  within lib bindings (bindings.flatMap Binding.calls)

theorem Installed.reported (r : Installed s q) (available : r.val∈s.bindings)
    (asked : q.types∈tuples (s.bindings.flatMap Binding.calls) r.val q.authored) : ⟨q,r⟩ ∈ Root.rows lib s := by
  refine List.mem_flatMap.mpr ⟨r.val,available,List.mem_flatMap.mpr ⟨q.authored,by simp,?_⟩⟩
  refine List.mem_filterMap.mpr ⟨q.types,asked,?_⟩
  simp [Binding.install?,r.property]
end Client

end ViveProofs.Libraries.Authored
