-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Source
import Vive.Core.KeyLower
import Vive.Core.TypeGrowth.Native

/-! Select a public Core entry directly, or specialize it via an
    ordinary forwarding call with concrete type arguments. The
    compiler checks the whole module with these callers, then its
    regular root reader selects the graph and actual callee. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

variable {files : Files} {lib : Inventory files}
structure Query (lib : Inventory files) where
  authored : Entry lib
  types : List Ty
def Inventory.query (lib : Inventory files) (name : String) (types : List Ty := []) : Result (Query lib) := do
  let entries := lib.exports.attach
  let some d := entries.find? (fun e => e.val.proc.sourceName == name) <|>
      entries.find? (fun e => lib.spelling e.val.proc == name)
    | throw s!"{lib.root}: no public declaration '{name}'"
  return ⟨d,types⟩

def Query.proc (q : Query lib) := q.authored.val.proc
def Query.inst (q : Query lib) : ProcInstance := ⟨q.proc.name,q.types⟩
def Query.direct (q : Query lib) := q.types.isEmpty && !q.proc.isMethod
def Query.root (q : Query lib) := if q.direct then q.proc.name else "library caller " ++ q.inst.spelling

def Query.caller (q : Query lib) : Proc :=
  let p := q.proc
  let args := p.args.map fun a => {a with ty := a.ty.subst (p.params.zip q.types)}
  let invoke : List String := ["call",q.inst.spelling] ++ args.map (·.name) ++ ["->","success","refusal"]
  { name := q.root, params := [], args, locals := [], yes := p.yes, no := p.no,
    labels := [("success",1),("refusal",2)], location := p.location, origin := p.origin, imports := p.imports
    body := #[{location := p.location,content := invoke,resolvedCall := some q.types,tailCall := true},
              {location := p.location,content := ["return","ok"]},{location := p.location,content := ["return","err"]}] }

/-- Append clients to retain the original declaration order used when
    assigning physical symbols to exclusive slice workers. -/
def extended (lib : Inventory files) (qs : List (Query lib)) :=
  let p := lib.declarations.program
  let calls := qs.filterMap (fun q => if q.direct then none else some q.caller)
  {p with procs := p.procs ++ calls}
structure Prepared (lib : Inventory files) where
  queries : List (Query lib)
  program : Checked
  valid : check (extended lib queries)=.ok program
def ordinary (lib : Inventory files) : Prepared lib :=
  ⟨[],lib.checked,by simpa [extended] using lib.accepted⟩
def prepare (lib : Inventory files) (qs : List (Query lib)) : Result (Prepared lib) :=
  match h : check (extended lib qs) with
  | .ok p => .ok ⟨qs,p,h⟩
  | .error cause => .error cause

theorem original (u : Prepared lib) (d : Entry lib) : d.val.proc∈(extended lib u.queries).procs :=
  List.mem_append_left _ d.public_.1

def callTargets (proc : CheckedProc) := proc.code.toList.filterMap fun ins => match ins with
  | .step (.call name ..) .. => some name
  | _ => none

/-- Exclusive slice lowering can replace a caller's logical identifier
    with a physical worker retaining its source name and origin. -/
private def physicalName (p : Checked) (name source origin : String) :=
  if (p.findProc? name).isSome then name else
    let lowered := p.procs.find? (fun x => x.decl.sourceName == source && x.decl.origin == origin)
    (lowered.map (·.decl.name)).getD name

def Query.physical (q : Query lib) (p : Checked) := physicalName p q.root q.root q.proc.origin

def Query.request (q : Query lib) : ProcInstance :=
  ⟨physicalName lib.checked q.proc.name q.proc.sourceName q.proc.origin,q.types⟩

def target (q : Query lib) (actual : String) (g : Checked) : Result CheckedProc := do
  let root ← g.procedure actual
  if q.direct then return root
  let [callee] := callTargets root | throw "selected forwarding client does not contain a single call"
  g.procedure callee

structure Selected (q : Query lib) where
  scope : Prepared lib
  graph : Checked
  names : List (ProcInstance × String)
  picked : scope.program.prepareRoots (q.physical scope.program)=.ok (graph,names)
  proc : CheckedProc
  found : target q (q.physical scope.program) graph=.ok proc
  name : q.proc.isMethod=false → proc.decl.sourceName=q.proc.sourceName
  origin : q.proc.isMethod=false → proc.decl.origin=q.proc.origin

def Prepared.reader (u : Prepared lib) : (q : Query lib) → Result (Selected q) :=
  let reader := u.program.rootReader
  fun q => match a : reader.select (q.physical u.program) with
    | .error reason => .error reason
    | .ok (g,names) => match b : target q (q.physical u.program) g with
      | .error reason => .error reason
      | .ok proc =>
        if c : (q.proc.isMethod=false → proc.decl.sourceName=q.proc.sourceName ∧ proc.decl.origin=q.proc.origin) then
          .ok ⟨u,g,names,a,proc,b,fun h => (c h).1,fun h => (c h).2⟩
        else .error s!"selected {proc.decl.sourceName} from {proc.decl.origin}"

def select (q : Query lib) : Result (Selected q) := do
  let u ← if q.direct then pure (ordinary lib) else prepare lib [q]
  u.reader q

theorem Selected.forwarded (s : Selected q) (h : q.direct=false) :
    ∃ caller name, s.graph.procedure (q.physical s.scope.program)=.ok caller ∧ callTargets caller=[name] ∧
      s.graph.procedure name=.ok s.proc := by
  have found := s.found
  unfold target at found
  obtain ⟨c,k,ok⟩ := Result.bind_ok found
  simp only [h,Bool.false_eq_true,↓reduceIte] at ok
  split at ok
  · exact ⟨c,_,k,by assumption,ok⟩
  · contradiction

theorem Selected.lookup (s : Selected q) : s.graph.findProc? s.proc.decl.name = some s.proc := by
  have hit : ∃ name, s.graph.procedure name = .ok s.proc := by
    cases d : q.direct
    · obtain ⟨_,name,_,_,found⟩ := s.forwarded d
      exact ⟨name,found⟩
    · obtain ⟨_,found,done⟩ := Result.bind_ok s.found
      simp only [d,↓reduceIte,pure,Except.pure,Except.ok.injEq] at done
      exact ⟨_,done ▸ found⟩
  obtain ⟨_,found⟩ := hit
  have raw := TypeGrowth.raw found
  rw [(TypeGrowth.owner raw).2]
  exact raw

end ViveProofs.Libraries.Authored
