-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage.Inventory

/-! The sourceProgram verdict in both public coverage reports is the
    result of the selection and whole-program translation checks. -/
namespace Vive.Compiler.Coverage
open Core JsonOutput ProofReport

private def rowVerdict? (row : Value) : Option Value := do
  let claims ← field? row "proofs"
  let program ← field? claims "sourceProgram"
  field? program "status"

def programVerdict? (output : Value) (i : Nat) : Option Value := do
  let .array entries ← field? output "exports" | none
  rowVerdict? (← entries[i]?)

private theorem filter_lookup {accept : String × Value → Bool} {k : String}
    (keep : ∀ v, accept (k,v) = true) (rows : List (String × Value)) :
    (rows.filter accept).lookup k = rows.lookup k := by
  induction rows with
  | nil => rfl
  | cons head rest ih =>
    obtain ⟨name,v⟩ := head
    by_cases eq : k = name
    · subst name
      simp [keep,List.lookup]
    · cases h : accept (name,v) <;> simp [h,List.lookup,beq_eq_false_iff_ne.mpr eq,ih]

private theorem compact_status (v : Value) : field? (compact v) "status" = field? v "status" := by
  cases v <;> try rfl
  apply filter_lookup
  intro x
  rfl

private theorem compact_verdict (rows : List (String × Value)) (name : String) :
    verdict? name (rows.map fun (k,v) => (k,compact v)) = verdict? name rows := by
  induction rows with
  | nil => rfl
  | cons head rest ih =>
    obtain ⟨k,v⟩ := head
    cases h : name == k <;> simp [verdict?,List.lookup,h,compact_status] at *
    exact ih

private theorem brief_fields (q : CheckedProc) (n : Nat) (rows : List (String × Value)) :
    rowVerdict? (object ([("procedure",encode q.decl.name),("sourceName",encode q.decl.sourceName),
      ("location",encode q.decl.location)] ++ [("workers",encode n),
        ("proofs",object (rows.map fun (k,v) => (k,compact v)))])) =
      verdict? "sourceProgram" rows :=
  compact_verdict rows "sourceProgram"

private theorem full_fields (q : CheckedProc) (graph bodies checked trusted : Value)
    (rows : List (String × Value)) :
    rowVerdict? (object ([("procedure",encode q.decl.name),("sourceName",encode q.decl.sourceName),
      ("location",encode q.decl.location)] ++ [("graph", graph), ("bodies", bodies), ("checked", checked),
        ("proofs",object rows), ("nativeTrust",trusted)])) = verdict? "sourceProgram" rows := rfl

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

private theorem exported (rows : List Value) (i : Nat) (mem : rows[i]? = some row) :
    programVerdict? (object [("exports",encode rows)]) i = rowVerdict? row := by
  change ((rows.map id)[i]?).bind rowVerdict? = _
  simp [mem]

private theorem skipped (head tail : List (String × Value)) (h : head.lookup "sourceProgram" = none) :
    verdict? "sourceProgram" (head ++ tail) = verdict? "sourceProgram" tail := by
  simp [verdict?,List.lookup_append,h]

private theorem missing_pairs (rows : List Value) (k : String) (different : "sourceProgram" ≠ k) :
    (rows.map (k,·)).lookup "sourceProgram" = none :=
  missing_map rows k id different

private theorem skipped_cons (k : String) (v : Value) (rest : List (String × Value))
    (different : "sourceProgram" ≠ k) :
    verdict? "sourceProgram" ((k,v)::rest) = verdict? "sourceProgram" rest := by
  simp [verdict?,List.lookup,beq_eq_false_iff_ne.mpr different]

private theorem ensured {p : Prop} {r : Result Value} (run : r = .ok row)
    (valid : Result.Ensures (fun x => rowVerdict? x = some (.string "proved") ↔ p) r) :
    rowVerdict? row = some (.string "proved") ↔ p := by
  unfold Result.Ensures at valid
  exact valid row run

theorem entries_sourceProgram (done : entries p roots evidence brief = .ok output)
    (requested : roots[i]? = some q) (concrete : (q.decl.params.isEmpty && !q.decl.isMethod) = true) :
    ∃ g named target, p.rootReader.select q.decl.name = .ok (g,named) ∧
      g.procedure q.decl.name = .ok target ∧
      (programVerdict? output i = some (.string "proved") ↔ (evidence.reader p).ProgramValidated g named target) := by
  obtain ⟨rows,run,done⟩ := Result.bind_ok done
  cases Except.ok.inj done
  obtain ⟨row,mem,produced⟩ := mapM_at run requested
  rw [exported _ _ mem]
  simp only [concrete,↓reduceIte] at produced
  obtain ⟨⟨g,named⟩,selected,produced⟩ := Result.bind_ok produced
  obtain ⟨target,found,produced⟩ := Result.bind_ok produced
  refine ⟨g,named,target,selected,found,?_⟩
  apply ensured produced
  simp only [ensures_if,Result.ensures_bind,Result.ensures_pure,brief_fields,full_fields]
  simp +decide only [List.append_assoc,List.cons_append,List.nil_append,skipped,skipped_cons,List.lookup,List.lookup_append,missing_pairs,
    nativeReports_no_sourceProgram,executionReports_no_sourceProgram,
    Correspondence.Reader.program_verdict,iff_self,implies_true,and_true]

end Vive.Compiler.Coverage

