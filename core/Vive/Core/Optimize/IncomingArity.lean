-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ReferenceHistory

namespace Vive.Core.Reference

/-- All direct calls to a name must agree on arity. An absent key has
    no calls, and a stored `none` denotes conflicting arities. -/
private abbrev Arities := Std.HashMap String (Option Nat)

private def recordArity (sizes : Arities) (name : String) (n : Nat) :=
  match sizes[name]? with
  | none => sizes.insert name (some n)
  | some (some m) => if m == n then sizes else sizes.insert name none
  | some none => sizes

private def agrees (sizes : Arities) (q : CheckedProc) :=
  match sizes[q.decl.name]? with
  | none => true
  | some value => value == some q.decl.args.length

private theorem agrees_record (sizes : Arities) (name : String) (n : Nat) :
    agrees (recordArity sizes name n) q =
      (agrees sizes q && (name != q.decl.name || n == q.decl.args.length)) := by
  by_cases same : name = q.decl.name
  · subst name
    cases hit : sizes[q.decl.name]? with
    | none => simp [recordArity,agrees,hit]
    | some size =>
      cases size with
      | none => simp [recordArity,agrees,hit]
      | some m =>
        by_cases hn : m = n
        · simp [recordArity,agrees,hit,hn]
        · by_cases hm : m = q.decl.args.length
          · have ne : n ≠ q.decl.args.length := by omega
            simp [recordArity,agrees,hit,hn,ne]
          · simp [recordArity,agrees,hit,hn,hm]
  · have other (v : Option Nat) : agrees (sizes.insert name v) q = agrees sizes q := by
      simp [agrees,Std.HashMap.getElem?_insert,same]
    unfold recordArity
    split <;> simp [same,other]
    split <;> simp [same,other]

private def collect (sizes : Arities) : Instr → Arities
  | .step (.call name _ args _) .. => recordArity sizes name args.length
  | _ => sizes

private def accepts (q : CheckedProc) : Instr → Bool
  | .step (.call name _ args _) .. => name != q.decl.name || args.length == q.decl.args.length
  | _ => true

private theorem agrees_collect (sizes : Arities) (ins : Instr) :
    agrees (collect sizes ins) q = (agrees sizes q && accepts q ins) := by
  unfold collect accepts
  split <;> simp [agrees_record]

private theorem agrees_fold {α : Type} (xs : List α) (step : Arities → α → Arities) (ok : α → Bool)
    (ih : ∀ sizes x, agrees (step sizes x) q = (agrees sizes q && ok x)) (sizes : Arities) :
    agrees (xs.foldl step sizes) q = (agrees sizes q && xs.all ok) := by
  induction xs generalizing sizes with
  | nil => simp
  | cons h t next => simp [next,ih,Bool.and_assoc]

private def scanArity (sizes : Arities) (proc : CheckedProc) :=
  proc.code.foldl collect sizes

private theorem agrees_scan (sizes : Arities) (proc : CheckedProc) :
    agrees (scanArity sizes proc) q = (agrees sizes q && proc.code.all (accepts q)) := by
  unfold scanArity
  simpa using agrees_fold proc.code.toList collect (accepts q) agrees_collect sizes

/-- Share the check across workers, and scan only when some worker needs it. -/
abbrev ArityIndex := Thunk Arities

def incomingArities (graph : Checked) : ArityIndex :=
  Thunk.mk fun _ => graph.procs.foldl scanArity {}

def ArityIndex.agrees (index : ArityIndex) (q : CheckedProc) : Bool :=
  Reference.agrees index.get q

@[simp] theorem incomingArities_eq (graph : Checked) (q : CheckedProc) :
    (incomingArities graph).agrees q = incomingArity graph q := by
  change agrees (graph.procs.foldl scanArity {}) q = _
  rw [agrees_fold graph.procs scanArity (fun p => p.code.all (accepts q)) agrees_scan]
  simp [agrees,incomingArity,accepts]
  congr 1

end Vive.Core.Reference
