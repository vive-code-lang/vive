-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Physical.Body
import Vive.Compiler.Correspondence.Iteration.Reader
import Vive.Compiler.Correspondence.Specialization

/-! Substitute every retained definition of a closed instance graph at
    once. Calls and callbacks, including recursive ones, enter the source
    graph on the left and the checked graph on the right. -/
namespace Vive.Compiler.Correspondence.Whole
open Core Reference

/-- A retained Surface body takes precedence. Otherwise the worker
    can have a physical declaration or only a checked definition. -/
def read (catalog : Catalog) (named : Selection.Names) (n : String) : Result (Option Frame.Source) := do
  let some i := Selection.instanceOf named n | return none
  return (← catalog i.name).map (·.specialize i.types)

/-- Reuse only the readings at the original site. Command translation
    still uses the selected types and the bindings of this graph. -/
def reads (catalog : Catalog) (named : Selection.Names) (name origin : String) (s : Frame.Source)
    (found : read catalog named name = .ok (some s)) : Reads s origin :=
  match inst : Selection.instanceOf named name with
  | none => by simp only [read,inst] at found; cases found
  | some i =>
    match hit : catalog.load i.name with
    | .error _ | .ok none => by simp only [read,inst,Catalog.lookup,hit] at found; cases found
    | .ok (some r) =>
      if file : r.origin = origin then
        have same : r.source.specialize i.types = s := by
          simp only [read,inst,Catalog.lookup,hit] at found
          exact Option.some.inj (Except.ok.inj found)
        same ▸ file ▸ r.specialize i.types
      else {}

inductive Basis (catalog : Catalog) (ctx : Selection.Context) (graph : Checked) (chosen actual : CheckedProc) :
    Option Frame.Source → Bool → CheckedProc → Prop where
  | original (missing : Physical.select? catalog ctx actual = none) :
      Basis catalog ctx graph chosen actual none false chosen
  | physical (issued : Physical.select? catalog ctx actual = some (.ok w)) (source : Physical.Interpretation w graph proc) :
      Basis catalog ctx graph chosen actual none true proc
  | framed (t : Frame.Translation s ctx graph actual) :
      Basis catalog ctx graph chosen actual (some s) false t.proc

variable {src : Selection.Inputs} {linked graph : Checked} {named : Selection.Names} {root : String}

structure Member (catalog : Catalog) (v : Selection.Validation src linked graph named root) where
  proc : CheckedProc
  chosen : CheckedProc
  actual : CheckedProc
  authored : Option Frame.Source
  source : read catalog named proc.decl.name = .ok authored
  original : v.meaning.findProc? proc.decl.name = some chosen
  checked : graph.findProc? proc.decl.name = some actual
  retainedCore : Bool
  basis : Basis catalog v.context graph chosen actual authored retainedCore proc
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
      match raw : Physical.select? catalog v.context actual with
      | none =>
        return ⟨chosen,chosen,actual,none,by rwa [sourceName],by rwa [sourceName],by rwa [sourceName],false,
          .original raw,.ok ⟨0,rfl⟩⟩
      | some (.error why) => throw why
      | some (.ok w) =>
        let ⟨proc,typed⟩ ← w.interpret graph (by rwa [checkedName]) bindings
        have h := typed.name.trans checkedName
        return ⟨proc,chosen,actual,none,by rwa [h],by rwa [h],by rwa [h],true,.physical raw typed,.ok ⟨0,rfl⟩⟩
    | .ok (some s) =>
      let body := reads catalog named name actual.decl.origin s found
      let t ← Frame.translate s v.context graph actual bindings.get body.observed
      have h := t.name.trans checkedName
      return ⟨t.proc,chosen,actual,_,by rwa [h],by rwa [h],by rwa [h],false,.framed t,Iteration.framed t⟩
  | _,_ => throw s!"missing selected worker '{name}'"

structure Certificate (catalog : Catalog) (v : Selection.Validation src linked graph named root) where
  members : List (Member catalog v)
  meaning : Checked
  table : meaning.procs = members.map (·.proc)
  forward : Alignment.Certificate meaning graph root
  backward : Alignment.Certificate graph meaning root

def certify (catalog : Catalog) (v : Selection.Validation src linked graph named root)
    (bindings : Thunk (Frame.Bindings linked graph) := Frame.Bindings.prepare linked graph) :
    Result (Certificate catalog v) := do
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
    (source : catalog i.name = .ok (some s)) :
    ∃ q, graph.findProc? name = some q ∧
      ∃ t : Frame.Translation (s.specialize i.types) v.context graph q,
        cert.meaning.findProc? name = some t.proc := by
  obtain ⟨r,_,key,hit,_,_⟩ := cert.member in_
  have authored := r.source
  simp only [key,read,origin,source,bind,Except.bind,pure,Except.pure,Option.map_some,Except.ok.injEq] at authored
  refine ⟨r.actual,by rw [←key]; exact r.checked,?_⟩
  have basis := r.basis
  rw [←authored] at basis
  generalize r.retainedCore = kind at basis
  generalize procEq : r.proc = proc at basis hit
  cases basis with
  | framed t => exact ⟨t,hit⟩

theorem physical (in_ : name ∈ cert.forward.names) (target : graph.findProc? name = some q)
    (unframed : read catalog named name = .ok none) (retained : Physical.select? catalog v.context q = some (.ok w)) :
    ∃ proc, cert.meaning.findProc? name = some proc ∧ Physical.Interpretation w graph proc := by
  obtain ⟨r,_,key,hit,_,_⟩ := cert.member in_
  have lookup := r.checked
  rw [key,target] at lookup
  have authored := r.source
  rw [key,unframed] at authored
  have basis := r.basis
  rw [←Option.some.inj lookup,←Except.ok.inj authored] at basis
  generalize r.retainedCore = kind at basis
  generalize r.proc = proc at basis hit
  cases basis with
  | original missing => simp [missing] at retained
  | physical issued source =>
    rw [retained] at issued
    cases Except.ok.inj (Option.some.inj issued)
    exact ⟨_,hit,source⟩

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
