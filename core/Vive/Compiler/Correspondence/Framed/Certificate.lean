-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Flow
import Vive.Compiler.Correspondence.Whole

/-! Replace every retained framed definition by its interpretation
    from lexical tokens. Brace expressions, original Core bodies and
    generated workers keep their meanings from the mixed-program proof. -/
namespace Vive.Compiler.Correspondence.Framed

open Core (Checked CheckedProc Result)
variable {src : Selection.Inputs} {linked graph : Checked} {named : Selection.Names}
  {root : String} {catalog : Catalog} {v : Selection.Validation src linked graph named root}

abbrev Body (s : Frame.Source) (ctx : Selection.Context) (graph : Checked) (q : CheckedProc) :=
  Frame.Expansion (script s ctx.linked q.decl.name q.decl.origin) ctx graph q

/-- The expected operations come from the entire retained token stream,
    including each statement delimiter. Structured control and lexical
    operands are interpreted before the Core operand resolver runs. -/
theorem Body.source {s : Frame.Source} {ctx : Selection.Context} {q : CheckedProc}
    (body : Body s ctx graph q) :
    ∃ rows flow p, (∃ start : Mark "{", ∃ stop : Mark "}", ∃ eof : Mark "<eof>",
      s.body.tokens.toList = start.val :: spell rows ++ [stop.val, eof.val]) ∧
      shape rows = .ok flow ∧ meaning s q.decl.origin flow = .ok p ∧
      p.script s ctx.linked q.decl.name q.decl.origin = .ok body.script := by
  have h := body.parsed
  unfold script at h
  obtain ⟨flow, read, h⟩ := Result.bind_ok h
  obtain ⟨p, plan, done⟩ := Result.bind_ok h
  unfold readFlow at read
  split at read
  · rename_i rows scanned
    exact ⟨rows, flow, p, block_tokens scanned, read, plan, done⟩
  · contradiction

/-- A synthesized slice wrapper without a source definition has the
    generated-worker proof. All other framed bodies require a reading. -/
def retained : Option Authored → Option Frame.Source
  | some (.framed s) => if s.slice?.any (·.original?.isNone) then none else some s
  | _ => none

inductive Reading (m : Whole.Member catalog v) : CheckedProc → Prop
  | original (h : retained m.authored = none) : Reading m m.proc
  | authored (h : retained m.authored = some s) (body : Body s v.context graph m.actual) :
      Reading m body.proc

structure Worker (catalog : Catalog) (v : Selection.Validation src linked graph named root) where
  original : Whole.Member catalog v
  proc : CheckedProc
  reading : Reading original proc

def worker (m : Whole.Member catalog v) : Result (Worker catalog v) := do
  match h : retained m.authored with
  | none => return ⟨m, m.proc, .original h⟩
  | some s =>
    let q := m.actual
    let commands := script s linked q.decl.name q.decl.origin
    let body ← (Frame.certifyCommands v.context graph q commands).mapError
      (fun reason => s!"{q.decl.sourceName}: {reason}")
    return ⟨m, body.proc, .authored h body⟩

theorem Reading.name {m : Whole.Member catalog v} (r : Reading m q) : q.decl.name = m.proc.decl.name := by
  cases r with
  | original => rfl
  | authored h body =>
    rw [body.name]
    have found := m.checked
    rw [Checked.findProc?_eq] at found
    simpa using List.find?_some found

private def workers : (ms : List (Whole.Member catalog v)) →
    Result {ws : List (Worker catalog v) // ws.map Worker.original = ms}
  | [] => .ok ⟨[], rfl⟩
  | m :: ms => do
    match made : worker m with
    | .error reason => throw reason
    | .ok w =>
      have eq : w.original = m := by
        unfold worker at made
        split at made
        · cases made; rfl
        · obtain ⟨_, _, tail⟩ := Result.bind_ok made
          cases tail
          rfl
      let rest ← workers ms
      return ⟨w :: rest.val, by simp [eq, rest.property]⟩

def interpreted (c : Whole.Certificate catalog v) (ws : List (Worker catalog v)) : Checked :=
  {c.meaning with procs := ws.map Worker.proc}

structure Certificate (c : Whole.Certificate catalog v) where
  members : List (Worker catalog v)
  all : members.map Worker.original = c.members
  forward : Alignment.Certificate (interpreted c members) graph root
  backward : Alignment.Certificate graph (interpreted c members) root

def certify (c : Whole.Certificate catalog v) : Result (Certificate c) := do
  let ws ← workers c.members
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

theorem framed (cert : Certificate c) (hit : cert.meaning.findProc? n = some q)
    (selected : (Whole.read catalog named n).map retained = .ok (some s)) :
    ∃ actual, graph.findProc? n = some actual ∧ ∃ b : Body s v.context graph actual, q = b.proc := by
  obtain ⟨m, _, key, found, source⟩ := cert.member hit
  rw [←key, m.source] at selected
  have read := Except.ok.inj selected
  cases source with
  | original h => rw [h] at read; cases read
  | authored h body =>
    cases Option.some.inj (h.symm.trans read)
    exact ⟨m.actual, found, body, rfl⟩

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
  | authored h t =>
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
