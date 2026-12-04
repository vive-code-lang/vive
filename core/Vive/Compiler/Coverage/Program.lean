-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage.Inventory

/-! Each claim in a full or compact coverage report is issued for a
    particular selected graph. The source-program verdict is the result
    of its whole-program translation check. -/
namespace Vive.Compiler.Coverage
open Core JsonOutput ProofReport

private def rowClaim? (row : Value) (key : String) : Option Value := do
  field? (← field? row "proofs") key

def claimAt? (output : Value) (i : Nat) (key : String) : Option Value := do
  let .array entries ← field? output "exports" | none
  rowClaim? (← entries[i]?) key

def verdictAt? (output : Value) (i : Nat) (key : String) : Option Value :=
  (claimAt? output i key).bind (field? · "status")

def programVerdict? (output : Value) (i : Nat) :=
  verdictAt? output i "sourceProgram"

private theorem filter_lookup (rows : List (String × Value)) (key : String) :
    (rows.filter (fun (k,_) => recorded k)).lookup key = if recorded key then rows.lookup key else none := by
  induction rows with
  | nil => simp
  | cons head rest ih =>
    obtain ⟨name,v⟩ := head
    by_cases eq : key = name
    · subst name
      cases h : recorded key <;> simp [h,List.lookup,ih]
    · cases h : recorded name <;> simp [h,List.lookup,beq_eq_false_iff_ne.mpr eq,ih]

theorem compact_field (v : Value) (key : String) :
    field? (compact v) key = if recorded key then field? v key else none := by
  cases v <;> simp only [compact,field?,object,ite_self]
  exact filter_lookup _ key

private theorem compact_lookup (rows : List (String × Value)) (key : String) :
    (rows.map fun (k,v) => (k,compact v)).lookup key = (rows.lookup key).map compact := by
  induction rows with
  | nil => rfl
  | cons head rest ih =>
    obtain ⟨k,v⟩ := head
    cases h : key == k <;> simp [List.lookup,h,ih]

/-- The exact first field at the queried ordinal. Both modes use the same
    named claims and selection. The compact mode filters fields of each claim. -/
structure IssuedClaims (p : Checked) (e : Evidence) (d : Proc) (brief : Bool) (output : Value) (i : Nat) where
  graph : Checked
  named : Correspondence.Selection.Names
  target : CheckedProc
  rows : List (String × Value)
  selected : entryGraph p p.rootReader d = .ok (graph,named)
  found : graph.procedure d.name = .ok target
  read : proofRows p graph (e.reader p) d named target = .ok rows
  claim : ∀ key, claimAt? output i key = if brief then (rows.lookup key).map compact else rows.lookup key

theorem IssuedClaims.field (h : IssuedClaims p e d brief output i) (key f : String) :
    (claimAt? output i key).bind (field? · f) =
      if brief && !recorded f then none else (h.rows.lookup key).bind (field? · f) := by
  rw [h.claim]
  cases brief <;> cases r : recorded f <;> cases h.rows.lookup key <;> simp [compact_field,r]

theorem IssuedClaims.verdict (h : IssuedClaims p e d brief output i) (key : String) :
    verdictAt? output i key = verdict? key h.rows := by
  simpa [verdictAt?,verdict?,recorded] using h.field key "status"

theorem IssuedClaims.concrete (h : IssuedClaims p e d brief output i) (known : (d.params.isEmpty && !d.isMethod) = true) :
    p.rootReader.select d.name = .ok (h.graph,h.named) := by
  simpa only [entryGraph,known,↓reduceIte] using h.selected

private theorem mapM_at {f : α → Result β} {xs : List α} {n : Nat}
    (run : xs.mapM f = .ok ys) (requested : xs[n]? = some x) :
    ∃ y, ys[n]? = some y ∧ f x = .ok y := by
  induction xs generalizing ys n with
  | nil => simp at requested
  | cons a as_ ih =>
    rw [List.mapM_cons] at run
    obtain ⟨b,first,run⟩ := Result.bind_ok run
    obtain ⟨bs,rest,run⟩ := Result.bind_ok run
    cases Except.ok.inj run
    cases n with
    | zero => cases Option.some.inj requested; exact ⟨b,rfl,first⟩
    | succ n => exact ih (ys := bs) (n := n) rest requested

private theorem exported (rows : List Value) (i : Nat) (mem : rows[i]? = some row) (key : String) :
    claimAt? (object [("exports",encode rows)]) i key = rowClaim? row key := by
  change ((rows.map id)[i]?).bind (fun r => rowClaim? r key) = _
  simp [mem]

theorem entries_issued (done : entries p roots evidence brief = .ok output) (requested : roots[i]? = some q) :
    Nonempty (IssuedClaims p evidence q.decl brief output i) := by
  obtain ⟨rows,run,done⟩ := Result.bind_ok done
  cases Except.ok.inj done
  obtain ⟨row,mem,produced⟩ := mapM_at run requested
  obtain ⟨⟨g,named⟩,selected,produced⟩ := Result.bind_ok produced
  obtain ⟨target,found,produced⟩ := Result.bind_ok produced
  obtain ⟨claims,read,produced⟩ := Result.bind_ok produced
  refine ⟨⟨g,named,target,claims,selected,found,read,?_⟩⟩
  intro key
  rw [exported _ _ mem key]
  cases brief
  · simp only [Bool.false_eq_true,↓reduceIte,pure_bind] at produced
    obtain ⟨_,_,produce⟩ := Result.bind_ok produced
    cases Except.ok.inj produce
    rfl
  · cases Except.ok.inj produced
    exact compact_lookup claims key

/-- Named queries select the same graph as the corresponding batch row. -/
theorem report_issued (done : report p (some name) origin evidence = .ok output) :
    ∃ q, p.procedure name = .ok q ∧ Nonempty (IssuedClaims p evidence q.decl false output 0) := by
  unfold report at done
  simp only [bind_assoc,pure_bind] at done
  obtain ⟨q,hit,done⟩ := Result.bind_ok done
  exact ⟨q,hit,entries_issued (roots := [q]) done rfl⟩

theorem report_all_issued (done : report p none origin evidence = .ok output)
    (hit : (p.procs.filter fun q => !q.decl.isPrivate && origin.all (· == q.decl.origin))[i]? = some q) :
    Nonempty (IssuedClaims p evidence q.decl false output i) :=
  entries_issued done hit

theorem inventory_issued (done : inventory p owner evidence = .ok output)
    (hit : (inventoryEntries p owner)[i]? = some q) :
    Nonempty (IssuedClaims p evidence q.decl true output i) :=
  entries_issued done hit

private theorem IssuedClaims.same_rows (a : IssuedClaims p e d b o i) (b' : IssuedClaims p e d c o' j) : a.rows = b'.rows := by
  obtain ⟨graph,named⟩ := Prod.mk.inj (Except.ok.inj (a.selected.symm.trans b'.selected))
  have found := a.found
  rw [graph,b'.found] at found
  have target := Except.ok.inj found
  have read := a.read
  rw [graph,named,←target,b'.read] at read
  exact (Except.ok.inj read).symm

/-- A compact claim is exactly the documented projection of its full claim.
    This holds for every key, including an absent claim. -/
theorem IssuedClaims.compacted (full : IssuedClaims p e d false a i) (brief : IssuedClaims p e d true b j) (key : String) :
    claimAt? b j key = (claimAt? a i key).map compact := by
  rw [full.claim,brief.claim,full.same_rows brief]
  rfl

theorem IssuedClaims.agree (a : IssuedClaims p e d u lhs i) (b : IssuedClaims p e d v rhs j) (key field : String)
    (keep : recorded field) :
    (claimAt? lhs i key).bind (field? · field) = (claimAt? rhs j key).bind (field? · field) := by
  rw [a.field,b.field,a.same_rows b]
  simp [keep]

private theorem skipped (head tail : List (String × Value)) (h : head.lookup "sourceProgram" = none) :
    verdict? "sourceProgram" (head ++ tail) = verdict? "sourceProgram" tail := by
  simp [verdict?,List.lookup_append,h]

private theorem missing_pairs (rows : List Value) (k : String) (different : "sourceProgram" ≠ k) :
    (rows.map (k,·)).lookup "sourceProgram" = none :=
  missing_map rows k id different

private theorem publicReports_no_sourceProgram (p g q types units) :
    (publicReports p g q types units).lookup "sourceProgram" = none := by
  unfold publicReports
  split
  · rfl
  exact missing_pairs _ _ (by decide)

private theorem skipped_cons (k : String) (v : Value) (rest : List (String × Value))
    (different : "sourceProgram" ≠ k) :
    verdict? "sourceProgram" ((k,v)::rest) = verdict? "sourceProgram" rest := by
  simp [verdict?,List.lookup,beq_eq_false_iff_ne.mpr different]

private theorem ensured {p : Prop} {r : Result (List (String × Value))} (run : r = .ok rows)
    (valid : Result.Ensures (fun x => verdict? "sourceProgram" x = some (.string "proved") ↔ p) r) :
    verdict? "sourceProgram" rows = some (.string "proved") ↔ p := by
  unfold Result.Ensures at valid
  exact valid rows run

theorem entries_sourceProgram (done : entries p roots evidence brief = .ok output)
    (requested : roots[i]? = some q) (concrete : (q.decl.params.isEmpty && !q.decl.isMethod) = true) :
    ∃ g named target, p.rootReader.select q.decl.name = .ok (g,named) ∧
      g.procedure q.decl.name = .ok target ∧
      (programVerdict? output i = some (.string "proved") ↔ (evidence.reader p).ProgramValidated g named target) := by
  obtain ⟨h⟩ := entries_issued done requested
  refine ⟨h.graph,h.named,h.target,h.concrete concrete,h.found,?_⟩
  rw [programVerdict?,h.verdict]
  apply ensured h.read
  simp only [proofRows,concrete,↓reduceIte,ensures_if,Result.ensures_bind,Result.ensures_pure]
  simp +decide only [List.append_assoc,List.cons_append,List.nil_append,skipped,skipped_cons,List.lookup,List.lookup_append,missing_pairs,
    resourceReports_no_sourceProgram,publicReports_no_sourceProgram,nativeReports_no_sourceProgram,executionReports_no_sourceProgram,
    Correspondence.Reader.program_verdict,iff_self,implies_true,and_true]

end Vive.Compiler.Coverage

