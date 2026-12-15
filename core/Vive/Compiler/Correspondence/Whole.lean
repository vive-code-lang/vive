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

/-- Capture each lexical reading at the selected site and type arguments. -/
private def capture (catalog : Catalog) (named : Selection.Names) (name file : String) :
    Result {r : Option (Σ s, Reads s file) // read catalog named name = .ok (r.map Sigma.fst)} :=
  match inst : Selection.instanceOf named name with
  | none => .ok ⟨none,by simp only [read,inst]; rfl⟩
  | some i =>
    match hit : catalog.load i.name with
    | .error why => .error why
    | .ok none => .ok ⟨none,by simp only [read,inst,Catalog.lookup,hit]; rfl⟩
    | .ok (some r) =>
      let body := if site : r.origin = file then site ▸ r.specialize i.types else {}
      .ok ⟨some ⟨r.source.specialize i.types,body⟩,by simp only [read,inst,Catalog.lookup,hit]; rfl⟩

inductive Origin (file : String) where
  | checked
  | framed (s : Frame.Source) (body : Reads s file)
  | physical (s : Frame.Source)

def Origin.authored : Origin file → Option Frame.Source
  | .framed s _ => some s
  | _ => none

def Origin.reads (origin : Origin file) (found : origin.authored = some s) : Reads s file :=
  match origin with
  | .framed _ body => Option.some.inj found ▸ body
  | .checked | .physical _ => by cases found

/-- Evidence for the interpretation carried by one worker. -/
def Origin.Valid (catalog : Catalog) (ctx : Selection.Context) (graph : Checked) (chosen actual proc : CheckedProc) :
    Origin actual.decl.origin → Prop
  | .checked => Physical.select? catalog ctx actual = none ∧ proc = chosen
  | .physical s => ∃ w, Physical.select? catalog ctx actual = some (.ok w) ∧
      w.cert.source = s ∧ Physical.Interpretation w graph proc
  | .framed s _ => ∃ t : Frame.Translation s ctx graph actual, t.proc = proc

variable {src : Selection.Inputs} {linked graph : Checked} {named : Selection.Names} {root : String}

structure Member (catalog : Catalog) (v : Selection.Validation src linked graph named root) where
  proc : CheckedProc
  chosen : CheckedProc
  actual : CheckedProc
  origin : Origin actual.decl.origin
  source : read catalog named proc.decl.name = .ok origin.authored
  original : v.meaning.findProc? proc.decl.name = some chosen
  checked : graph.findProc? proc.decl.name = some actual
  ranges : Iteration.Summary v.context graph actual origin.authored
  basis : Origin.Valid catalog v.context graph chosen actual proc origin

abbrev Member.authored {v : Selection.Validation src linked graph named root} (m : Member catalog v) :=
  m.origin.authored

/-- Reuse this worker’s interpreted commands. The two new alignments
    leave all other callees in the selected graph. -/
def Member.direct {v : Selection.Validation src linked graph named root}
    (m : Member catalog v) (hit : m.origin = .physical s)
    (commands : s.declaration.words.head? ≠ some "table") :
    Result (PLift (∃ w : Physical.Instance catalog v.context m.actual, w.cert.source = s ∧
      Nonempty (Frame.Contract (s.specialize w.key.types) m.actual) ∧
      Nonempty (Physical.Body w.cert v.context graph m.actual w.key.types))) := do
  let input := Frame.withEntry graph m.proc
  let forward ← Alignment.certify input graph m.actual.decl.name
  let backward ← Alignment.certify graph input m.actual.decl.name
  return ⟨by
    have basis := m.basis
    rw [hit] at basis
    obtain ⟨w,_,rfl,t⟩ := basis
    dsimp only [input] at forward backward
    generalize m.proc = proc at t forward backward
    cases t with
    | table => contradiction
    | commands header body => exact ⟨w,rfl,⟨header⟩,⟨⟨body,forward,backward⟩⟩⟩⟩

private def worker (catalog : Catalog) (v : Selection.Validation src linked graph named root)
    (original : Link.Workers v.meaning) (checked : Link.Workers graph)
    (bindings : Thunk (Frame.Bindings linked graph)) (name : String) : Result (Member catalog v) := do
  match original.find name, checked.find name with
  | ⟨some chosen,before⟩,⟨some actual,after⟩ =>
    have sourceName := (v.origin before).1
    have checkedName : actual.decl.name = name := by
      rw [Checked.findProc?_eq] at after
      simpa using List.find?_some after
    match ← capture catalog named name actual.decl.origin with
    | ⟨none,found⟩ =>
      match raw : Physical.select? catalog v.context actual with
      | none =>
        return ⟨chosen,chosen,actual,.checked,by rwa [sourceName],by rwa [sourceName],by rwa [sourceName],
          .ok ⟨0,rfl⟩,⟨raw,rfl⟩⟩
      | some (.error why) => throw why
      | some (.ok w) =>
        let ⟨proc,typed⟩ ← w.interpret graph bindings
        have h := typed.name.trans checkedName
        return ⟨proc,chosen,actual,.physical w.cert.source,by rwa [h],by rwa [h],by rwa [h],
          .ok ⟨0,rfl⟩,⟨w,raw,rfl,typed⟩⟩
    | ⟨some ⟨s,body⟩,found⟩ =>
      let t ← Frame.translate s v.context graph actual bindings.get body.observed
      have h := t.name.trans checkedName
      return ⟨t.proc,chosen,actual,.framed s body,by rwa [h],by rwa [h],by rwa [h],Iteration.framed t,⟨t,rfl⟩⟩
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
  generalize r.origin = kind at basis authored
  cases kind <;> try contradiction
  cases Option.some.inj authored
  obtain ⟨t,eq⟩ := basis
  exact ⟨t,by rwa [eq]⟩

theorem physical (in_ : name ∈ cert.forward.names) (target : graph.findProc? name = some q)
    (unframed : read catalog named name = .ok none) (retained : Physical.select? catalog v.context q = some (.ok w)) :
    ∃ proc, cert.meaning.findProc? name = some proc ∧ Physical.Interpretation w graph proc := by
  obtain ⟨r,_,key,hit,_,_⟩ := cert.member in_
  have lookup := r.checked
  rw [key,target] at lookup
  have authored := r.source
  rw [key,unframed] at authored
  have basis := r.basis
  cases Option.some.inj lookup
  generalize r.origin = kind at basis authored
  cases kind with
  | framed => simp [Origin.authored] at authored
  | checked => simp [basis.1] at retained
  | physical =>
    obtain ⟨w',issued,_,source⟩ := basis
    rw [retained] at issued
    cases Except.ok.inj (Option.some.inj issued)
    exact ⟨_,hit,source⟩

theorem run (before : cert.meaning.findProc? root = some a) (after : graph.findProc? root = some b) :
    Link.SameRuns cert.meaning graph a b policy oracle args m start final host out :=
  cert.forward.sameRuns cert.backward before after v.local_

end Certificate
end Vive.Compiler.Correspondence.Whole
