-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Iteration.Reader
import Vive.Compiler.Correspondence.Specialization

/-! Substitute every retained definition of a closed instance graph at
    once. Calls and callbacks, including recursive ones, enter the source
    graph on the left and the checked graph on the right. -/
namespace Vive.Compiler.Correspondence.Whole
open Core Reference

/-- The archive defines any worker without Surface syntax. A retained
    body that fails interpretation cannot fall back to archive code. -/
def read (catalog : Catalog) (named : Selection.Names) (n : String) : Result (Option Authored) := do
  let some i := Selection.instanceOf named n | return none
  let some authored ← catalog i.name | return none
  match authored with
  | .framed s => return some (.framed (s.specialize i.types))
  | .value s => return some (.value (s.concrete named))

inductive Basis (context : Selection.Context) (graph : Checked) (chosen actual : CheckedProc) :
    Option Authored → CheckedProc → Prop where
  | original : Basis context graph chosen actual none chosen
  | framed (t : Frame.Translation s context graph actual) :
      Basis context graph chosen actual (some (.framed s)) t.proc
  | value (t : Values.Translation e context graph actual) :
      Basis context graph chosen actual (some (.value e)) t.checked.proc

variable {src : Selection.Inputs} {linked graph : Checked} {named : Selection.Names} {root : String}

structure Member (catalog : Catalog) (v : Selection.Validation src linked graph named root) where
  proc : CheckedProc
  chosen : CheckedProc
  actual : CheckedProc
  authored : Option Authored
  source : read catalog named proc.decl.name = .ok authored
  original : v.meaning.findProc? proc.decl.name = some chosen
  checked : graph.findProc? proc.decl.name = some actual
  basis : Basis v.context graph chosen actual authored proc
  ranges : Iteration.Summary v.context graph actual authored

private def worker (catalog : Catalog) (v : Selection.Validation src linked graph named root)
    (original : Link.Workers v.meaning) (checked : Link.Workers graph)
    (bindings : Thunk (Frame.Bindings linked graph)) (name : String) : Result (Member catalog v) := do
  match original.find name, checked.find name with
  | ⟨some chosen,before⟩,⟨some actual,after⟩ =>
    have sourceName := (v.origin before).1
    have checkedName : actual.decl.name = name := by
      rw [Checked.findProc?_eq] at after
      simpa using List.find?_some after
    match found : read catalog named name with
    | .error why => throw why
    | .ok none =>
      return ⟨chosen,chosen,actual,none,by rwa [sourceName],by rwa [sourceName],by rwa [sourceName],.original,
        .ok ⟨0,rfl⟩⟩
    | .ok (some (.value e)) =>
      let t ← Values.translate e v.context graph actual bindings.get
      have h := t.checked.name.trans checkedName
      return ⟨t.checked.proc,chosen,actual,_,by rwa [h],by rwa [h],by rwa [h],.value t,Iteration.brace t⟩
    | .ok (some (.framed s)) =>
      let t ← Frame.translate s v.context graph actual bindings.get
      have h := t.name.trans checkedName
      return ⟨t.proc,chosen,actual,_,by rwa [h],by rwa [h],by rwa [h],.framed t,Iteration.framed t⟩
  | _,_ => throw s!"missing selected worker '{name}'"

structure Certificate (catalog : Catalog) (v : Selection.Validation src linked graph named root) where
  members : List (Member catalog v)
  meaning : Checked
  table : meaning.procs = members.map (·.proc)
  forward : Alignment.Certificate meaning graph root
  backward : Alignment.Certificate graph meaning root

def certify (catalog : Catalog) (v : Selection.Validation src linked graph named root) :
    Result (Certificate catalog v) := do
  let bindings := deferredIndex fun _ => ({} : Frame.Bindings linked graph)
  let width := graph.procs.length
  let original := Link.workers v.meaning width
  let checked := Link.workers graph width
  let members ← graph.procs.mapM fun q =>
    (worker catalog v original checked bindings q.decl.name).mapError fun e => s!"{q.decl.sourceName}: {e}"
  let meaning := {v.meaning with procs := members.map (·.proc)}
  return ⟨members,meaning,rfl, ←Alignment.certify meaning graph root, ←Alignment.certify graph meaning root⟩

namespace Certificate
variable {catalog : Catalog} {v : Selection.Validation src linked graph named root} (cert : Certificate catalog v)

/-- Every visited member comes from the original typed instance or the
    generated library. The retained source determines its proof obligation. -/
theorem member (in_ : name ∈ cert.forward.names) :
    ∃ r ∈ cert.members, r.proc.decl.name = name ∧ cert.meaning.findProc? name = some r.proc ∧
      Selection.Origin v.context r.chosen ∧ Alignment.Body cert.meaning graph cert.forward.names r.proc r.actual := by
  obtain ⟨a,b,first,last,body⟩ := cert.forward.lookup _ in_
  have found := first
  rw [Checked.findProc?_eq] at found
  have key : a.decl.name = name := by simpa using List.find?_some found
  have inTable := List.mem_of_find?_eq_some found
  rw [cert.table] at inTable
  obtain ⟨r,member,rfl⟩ := List.mem_map.mp inTable
  have actual := r.checked
  rw [key,last] at actual
  cases Option.some.inj actual
  exact ⟨r,member,key,first,(v.origin r.original).2,body⟩

theorem framed (in_ : name ∈ cert.forward.names) (origin : Selection.instanceOf named name = some i)
    (source : catalog i.name = .ok (some (.framed s))) :
    ∃ q, graph.findProc? name = some q ∧
      ∃ t : Frame.Translation (s.specialize i.types) v.context graph q,
        cert.meaning.findProc? name = some t.proc := by
  obtain ⟨r,_,key,hit,_,_⟩ := cert.member in_
  have authored := r.source
  simp only [key,read,origin,source,bind,Except.bind,pure,Except.pure,Except.ok.injEq] at authored
  refine ⟨r.actual,by rw [←key]; exact r.checked,?_⟩
  have basis := r.basis
  rw [←authored] at basis
  generalize procEq : r.proc = proc at basis hit
  cases basis with
  | framed t => exact ⟨t,hit⟩

theorem value (in_ : name ∈ cert.forward.names) (origin : Selection.instanceOf named name = some i)
    (source : catalog i.name = .ok (some (.value s))) :
    ∃ q, graph.findProc? name = some q ∧
      ∃ t : Values.Translation (s.concrete named) v.context graph q,
        cert.meaning.findProc? name = some t.checked.proc := by
  obtain ⟨r,_,key,hit,_,_⟩ := cert.member in_
  have authored := r.source
  simp only [key,read,origin,source,bind,Except.bind,pure,Except.pure,Except.ok.injEq] at authored
  refine ⟨r.actual,by rw [←key]; exact r.checked,?_⟩
  have basis := r.basis
  rw [←authored] at basis
  generalize procEq : r.proc = proc at basis hit
  cases basis with
  | value t => exact ⟨t,hit⟩

open Reference.Machine in
theorem run (before : cert.meaning.findProc? root = some a) (after : graph.findProc? root = some b) :
    (∃ r, Provider.Execution cert.meaning policy oracle (frame a args) [] m start r final host ∧
      Link.outcome r = out) ↔
    (∃ r, Provider.Execution graph policy oracle (frame b args) [] m start r final host ∧
      Link.outcome r = out) := by
  obtain ⟨_,_,a',b',pair⟩ := cert.forward.lookup root cert.forward.rootMem
  cases Option.some.inj (a'.symm.trans before)
  cases Option.some.inj (b'.symm.trans after)
  have local_ := v.local_
  simp only [after,Option.any_some,Option.isNone_iff_eq_none] at local_
  constructor
  · rintro ⟨_,e,same⟩
    obtain ⟨r,other,eq⟩ := cert.forward.run before after (pair.header.2.1.trans local_) e
    exact ⟨r,other,eq.symm.trans same⟩
  · rintro ⟨_,e,same⟩
    obtain ⟨r,other,eq⟩ := cert.backward.run after before local_ e
    exact ⟨r,other,eq.symm.trans same⟩

end Certificate
end Vive.Compiler.Correspondence.Whole
