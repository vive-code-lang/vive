-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage
import Vive.Core.Check.Names

/-! Read the entry identities from the JSON values used by both public
    coverage reports. Each output names its requested procedure and its
    retained source name and location in exactly the request order. -/
namespace Vive.Compiler.Coverage
open Core JsonOutput

structure Label where
  procedure : String
  sourceName : String
  location : String

def Label.ofProc (q : CheckedProc) : Label := ⟨q.decl.name,q.decl.sourceName,q.decl.location⟩

def Label.read? (row : Value) : Option Label := do
  let .object fields := row | none
  let some (.string procedure) := fields.lookup "procedure" | none
  let some (.string sourceName) := fields.lookup "sourceName" | none
  let some (.string location) := fields.lookup "location" | none
  return ⟨procedure,sourceName,location⟩

def labels? (report : Value) : Option (List Label) := do
  let .object fields := report | none
  let some (.array rows) := fields.lookup "exports" | none
  rows.mapM Label.read?

private theorem projected {f : α → Result β} {read : β → Option γ} {want : α → γ} {xs : List α}
    (run : xs.mapM f = .ok ys) (each : ∀ x, Result.Ensures (fun v => read v = some (want x)) (f x)) :
    ys.mapM read = some (xs.map want) := by
  unfold Result.Ensures at each
  induction xs generalizing ys with
  | nil => cases run; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at run
    obtain ⟨v,one,run⟩ := Result.bind_ok run
    obtain ⟨rest,others,run⟩ := Result.bind_ok run
    cases Except.ok.inj run
    simp [List.mapM_cons,each x v one,ih others]

private theorem envelope (rows : List Value) :
    labels? (object [("exports",encode rows)]) = rows.mapM Label.read? := by
  change (rows.map id).mapM Label.read? = _
  simp

private theorem fields (q : CheckedProc) (rest : List (String × Value)) :
    Label.read? (object ([("procedure",encode q.decl.name),("sourceName",encode q.decl.sourceName),
      ("location",encode q.decl.location)] ++ rest)) = some (Label.ofProc q) := rfl

private theorem ensures_if {c : Prop} [Decidable c] {x y : Result α} :
    Result.Ensures f (if c then x else y) ↔ (c → Result.Ensures f x) ∧ (¬c → Result.Ensures f y) := by
  split <;> simp_all

theorem entries_labels (ok : entries p roots evidence brief = .ok output) :
    labels? output = some (roots.map Label.ofProc) := by
  obtain ⟨rows,run,ok⟩ := Result.bind_ok ok
  cases Except.ok.inj ok
  rw [envelope]
  refine projected run ?_
  intro q
  simp only [ensures_if,Result.ensures_bind,Result.ensures_pure,Prod.forall,fields,
    implies_true,and_true]

def procedures? (output : Value) : Option (List String) :=
  (labels? output).map (List.map Label.procedure)

theorem entries_names (ok : entries p roots evidence brief = .ok output) :
    procedures? output = some (roots.map (·.decl.name)) := by
  rw [procedures?,entries_labels ok]
  change some ((roots.map Label.ofProc).map Label.procedure) = _
  rw [List.map_map]
  rfl

theorem report_public (ok : report p none source evidence = .ok output) :
    labels? output = some ((p.procs.filter fun q => !q.decl.isPrivate && source.all (· == q.decl.origin)).map Label.ofProc) :=
  entries_labels ok

theorem report_named (ok : report p (some n) source evidence = .ok output) :
    procedures? output = some [n] := by
  simp only [report,pure_bind] at ok
  obtain ⟨q,find,ok⟩ := Result.bind_ok ok
  have same : q.decl.name = n := by
    unfold Checked.procedure at find
    cases h : p.findProc? n <;> rw [h] at find
    · cases find
    · cases find
      exact (findDecl?_member h).2
  simpa [same] using entries_names ok

theorem inventory_names (ok : inventory p owned evidence = .ok output) :
    procedures? output = some ((inventoryEntries p owned).map (·.decl.name)) :=
  entries_names ok

end Vive.Compiler.Coverage
