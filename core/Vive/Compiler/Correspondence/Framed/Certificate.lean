-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Publications
import Vive.Compiler.Correspondence.Whole

/-! Replace every retained framed definition by its interpretation
    from lexical tokens. Brace expressions, original Core bodies and
    generated workers keep their meanings from the mixed-program proof. -/
namespace Vive.Compiler.Correspondence.Framed

open Core (Checked CheckedProc Result)
variable {src : Selection.Inputs} {linked graph : Checked} {named : Selection.Names}
  {root : String} {catalog : Catalog} {v : Selection.Validation src linked graph named root}

/-- The catalog stores operation declarations and synthetic slice
    wrappers in the same carrier as regular frame blocks. Each has its
    own interpretation. A projection of a lexical frame uses that frame. -/
def retained : Option Authored → Option Frame.Source
  | some (.framed s) => if s.operation?.isSome || s.slice?.any (·.original?.isNone) then none else some s
  | _ => none

theorem retained_iff (s : Frame.Source) :
    retained (some (.framed s)) = some s ↔ s.operation? = none ∧ ∀ b, s.slice? = some b → b.original? ≠ none := by
  cases op : s.operation? <;> cases h : s.slice? <;> simp [retained,op,h]

inductive Reading (m : Whole.Member catalog v) : CheckedProc → Prop
  | original (h : retained m.authored = none) : Reading m m.proc
  | authored (h : retained m.authored = some s) (body : Body s v.context graph m.actual)
      (checked : body.Properties) : Reading m body.proc

structure Worker (catalog : Catalog) (v : Selection.Validation src linked graph named root) where
  original : Whole.Member catalog v
  proc : CheckedProc
  reading : Reading original proc

def worker (m : Whole.Member catalog v) (bindings : Thunk (Frame.Bindings linked graph)) :
    Result (Worker catalog v) := do
  match h : retained m.authored with
  | none => return ⟨m, m.proc, .original h⟩
  | some s =>
    let q := m.actual
    let b ← (Body.certify s v.context graph q bindings.get).mapError (fun reason => s!"{q.decl.sourceName}: {reason}")
    return ⟨m, b.val.proc, .authored h b.val b.property⟩

theorem Reading.name {m : Whole.Member catalog v} (r : Reading m q) : q.decl.name = m.proc.decl.name := by
  cases r with
  | original => rfl
  | authored h body _ =>
    rw [body.name]
    have found := m.checked
    rw [Checked.findProc?_eq] at found
    simpa using List.find?_some found

private def workers (bindings : Thunk (Frame.Bindings linked graph)) : (ms : List (Whole.Member catalog v)) →
    Result {ws : List (Worker catalog v) // ws.map Worker.original = ms}
  | [] => .ok ⟨[], rfl⟩
  | m :: ms => do
    match made : worker m bindings with
    | .error reason => throw reason
    | .ok w =>
      have eq : w.original = m := by
        unfold worker at made
        split at made
        · cases made; rfl
        · obtain ⟨_, _, tail⟩ := Result.bind_ok made
          cases tail
          rfl
      let rest ← workers bindings ms
      return ⟨w :: rest.val, by simp [eq, rest.property]⟩

def interpreted (c : Whole.Certificate catalog v) (ws : List (Worker catalog v)) : Checked :=
  {c.meaning with procs := ws.map Worker.proc}

structure Certificate (c : Whole.Certificate catalog v) where
  members : List (Worker catalog v)
  all : members.map Worker.original = c.members
  forward : Alignment.Certificate (interpreted c members) graph root
  backward : Alignment.Certificate graph (interpreted c members) root

def certify (c : Whole.Certificate catalog v) : Result (Certificate c) := do
  let bindings := Core.deferredIndex fun _ => ({} : Frame.Bindings linked graph)
  let ws ← workers bindings c.members
  let p := interpreted c ws.val
  return ⟨ws.val, ws.property, ← Alignment.certify p graph root, ← Alignment.certify graph p root⟩

namespace Certificate
variable {c : Whole.Certificate catalog v}

abbrev meaning (cert : Certificate c) := interpreted c cert.members

/-- Every interpreted name denotes its original source member. In
    particular no unsupported framed body becomes a Core definition. -/
theorem member (cert : Certificate c) (hit : cert.meaning.findProc? n = some q) :
    ∃ m ∈ c.members, m.proc.decl.name = n ∧ graph.findProc? n = some m.actual ∧ Reading m q := by
  rw [Checked.findProc?_eq] at hit
  have eq : q.decl.name = n := by simpa using List.find?_some hit
  obtain ⟨w, mem, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hit)
  have same := w.reading.name.symm.trans eq
  exact ⟨w.original, cert.all ▸ List.mem_map_of_mem mem, same, same ▸ w.original.checked, w.reading⟩

theorem properties (cert : Certificate c) (hit : cert.meaning.findProc? n = some q)
    (selected : (Whole.read catalog named n).map retained = .ok (some s)) :
    ∃ actual, graph.findProc? n = some actual ∧ ∃ b : Body s v.context graph actual, q = b.proc ∧ b.Properties := by
  obtain ⟨m, _, key, found, source⟩ := cert.member hit
  rw [←key, m.source] at selected
  have read := Except.ok.inj selected
  cases source with
  | original h => rw [h] at read; cases read
  | authored h body proof =>
    cases Option.some.inj (h.symm.trans read)
    exact ⟨m.actual, found, body, rfl, proof⟩

theorem traversals (cert : Certificate c) (hit : cert.meaning.findProc? n = some q)
    (selected : (Whole.read catalog named n).map retained = .ok (some s)) :
    ∃ actual, graph.findProc? n = some actual ∧ ∃ b : Body s v.context graph actual, q = b.proc ∧ Body.Traversals b := by
  obtain ⟨a,ha,b,eq,checked⟩ := cert.properties hit selected
  exact ⟨a,ha,b,eq,checked.ranges⟩

theorem framed (cert : Certificate c) (hit : cert.meaning.findProc? n = some q)
    (selected : (Whole.read catalog named n).map retained = .ok (some s)) :
    ∃ actual, graph.findProc? n = some actual ∧ ∃ b : Body s v.context graph actual, q = b.proc := by
  obtain ⟨a, ha, b, eq, _⟩ := cert.traversals hit selected
  exact ⟨a, ha, b, eq⟩

/-- Every retained framed worker has a checked lexical interpretation.
    This also applies to recursive helpers and closed generic instances. -/
theorem replaces (cert : Certificate c) (member : m ∈ c.members) (source : retained m.authored = some s) :
    ∃ t : Body s v.context graph m.actual, t.proc ∈ cert.meaning.procs := by
  rw [←cert.all] at member
  obtain ⟨w, mem, rfl⟩ := List.mem_map.mp member
  have in_ : w.proc ∈ cert.meaning.procs := List.mem_map_of_mem mem
  generalize hp : w.proc = p at in_
  have reading := w.reading
  rw [hp] at reading
  cases reading with
  | original none => rw [source] at none; cases none
  | authored h t _ =>
    cases Option.some.inj (h.symm.trans source)
    exact ⟨t, in_⟩

open Core.Reference Core.Reference.Machine in
/-- The original frames, both outcomes and all provider observations
    are preserved for the independent interpretation. Unconditional
    transfer counts and fault locations are abstracted by alignment. -/
theorem run (cert : Certificate c) (source : cert.meaning.findProc? root = some a)
    (target : graph.findProc? root = some b) :
    (∃ r, Provider.Execution cert.meaning policy oracle (frame a args) [] m start r final host ∧
      Link.outcome r = out) ↔
    (∃ r, Provider.Execution graph policy oracle (frame b args) [] m start r final host ∧
      Link.outcome r = out) := by
  obtain ⟨_, _, h, h', pair⟩ := cert.forward.lookup _ cert.forward.rootMem
  cases Option.some.inj (h.symm.trans source)
  cases Option.some.inj (h'.symm.trans target)
  have local_ := v.local_
  simp only [target, Option.any_some, Option.isNone_iff_eq_none] at local_
  constructor
  · rintro ⟨_, ran, eq⟩
    obtain ⟨answer, same, output⟩ := cert.forward.run source target (pair.header.2.1.trans local_) ran
    exact ⟨answer, same, output.symm.trans eq⟩
  · rintro ⟨_, ran, eq⟩
    obtain ⟨answer, same, output⟩ := cert.backward.run target source local_ ran
    exact ⟨answer, same, output.symm.trans eq⟩

end Certificate
end Vive.Compiler.Correspondence.Framed
