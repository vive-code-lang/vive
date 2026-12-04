-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Foreign.Handler

/-! Each parsed write targets a pointer formal and reads a stage
    whose address was actually passed to the provider. The two
    branches have independent lists of distinct destinations. -/
namespace ViveProofs.Renderer.Shared.External
open Vive.C.Scalar
open Vive.C.Scalar.Foreign (Handler Copies)
variable {params locals : List Variable} {args : List Actual}

structure Shape (h : Handler) : Prop where
  distinct : ∀ ok, ((h.writes ok).map Prod.fst).Nodup
  destination : ∀ ok pair, pair ∈ h.writes ok → (h.params[pair.1]?).any Variable.pointer
  source : ∀ ok pair, pair ∈ h.writes ok → h.operands[pair.2]? = some none

private def Routed (params : List Variable) (args : List Actual) (p : Nat × Nat) :=
  (params[p.1]?).any Variable.pointer ∧ (args[p.2]?).any Actual.pointer

private theorem found {xs : List α} (ptr eq : α → Bool) (read : xs.findIdx? (fun x => ptr x && eq x) = some i) :
    (xs[i]?).any ptr := by
  obtain ⟨pos,both,_⟩ := List.findIdx?_eq_some_iff_getElem.mp read
  simp only [Bool.and_eq_true] at both
  simpa [pos] using both.1

private theorem copy (read : Foreign.Parser.copy params args ts = some (pair,tail)) : Routed params args pair := by
  unfold Foreign.Parser.copy at read
  obtain ⟨_,_,read⟩ := Option.bind_eq_some.mp read
  split at read <;> try contradiction
  obtain ⟨_,_,read⟩ := Option.bind_eq_some.mp read
  split at read <;> try contradiction
  obtain ⟨_,dst,read⟩ := Option.bind_eq_some.mp read
  obtain ⟨_,src,read⟩ := Option.bind_eq_some.mp read
  cases read
  exact ⟨found Variable.pointer _ dst,found Actual.pointer _ src⟩

private theorem branch (read : Foreign.Parser.branch params args n ts = some (ops,tail)) :
    ∀ p ∈ ops, Routed params args p := by
  induction n generalizing ts ops tail with
  | zero =>
    unfold Foreign.Parser.branch at read
    split at read <;> try contradiction
    cases read; simp
  | succ n ih =>
    unfold Foreign.Parser.branch at read
    split at read <;> try contradiction
    · cases read; simp
    · obtain ⟨⟨pair,next⟩,hit,read⟩ := Option.bind_eq_some.mp read
      obtain ⟨⟨more,last⟩,rest,read⟩ := Option.bind_eq_some.mp read
      cases read
      exact List.forall_mem_cons.mpr ⟨copy hit,ih (ts := next) (tail := tail) (by simp_all)⟩

private theorem copies (read : Foreign.Parser.copies params args ts = some (ops,tail)) :
    (ops.map Prod.fst).Nodup ∧ ∀ p ∈ ops, Routed params args p := by
  unfold Foreign.Parser.copies at read
  split at read <;> try contradiction
  obtain ⟨⟨ps,ts⟩,hit,read⟩ := Option.bind_eq_some.mp read
  obtain ⟨_,unique,read⟩ := Option.bind_eq_some.mp read
  cases read
  exact ⟨by simpa [guard] using unique,branch hit⟩

private theorem stage {i : Nat} (read : args.mapM (Foreign.Parser.operand params locals) = some ops)
    (ptr : (args[i]?).any Actual.pointer) : ops[i]? = some none := by
  induction args generalizing i ops with
  | nil => simp at ptr
  | cons arg tail ih =>
    rw [List.mapM_cons] at read
    obtain ⟨x,head,read⟩ := Option.bind_eq_some.mp read
    obtain ⟨xs,more,read⟩ := Option.bind_eq_some.mp read
    cases read
    cases i with
    | zero =>
      change arg.pointer = true at ptr
      simp [Foreign.Parser.operand,ptr] at head
      obtain ⟨_,_,head⟩ := Option.bind_eq_some.mp head
      cases head; rfl
    | succ j => exact ih (i := j) (ops := xs) more ptr

private theorem together (ports : args.mapM (Foreign.Parser.operand params locals) = some ops)
    (good : Foreign.Parser.copies params args ts = some (yes,tail))
    (bad : Foreign.Parser.copies params args rest = some (no,other)) :
    Shape ⟨name,params,symbol,ops,yes,no⟩ := by
  obtain ⟨yes,first⟩ := copies good
  obtain ⟨no,last⟩ := copies bad
  constructor
  · intro ok; cases ok <;> assumption
  · intro ok p member
    cases ok
    · exact (last _ member).1
    · exact (first _ member).1
  · intro ok p member
    cases ok
    · exact stage ports (last _ member).2
    · exact stage ports (first _ member).2

theorem parsedWith (read : Foreign.Parser.readWith head decode text = some (params,h)) : Shape h := by
  unfold Foreign.Parser.readWith at read
  obtain ⟨_,_,read⟩ := Option.bind_eq_some.mp read
  split at read <;> try contradiction
  obtain ⟨_,_,read⟩ := Option.bind_eq_some.mp read
  split at read <;> try contradiction
  split at read <;> try contradiction
  split at read <;> try contradiction
  obtain ⟨_,_,read⟩ := Option.bind_eq_some.mp read
  split at read <;> try contradiction
  obtain ⟨_,_,read⟩ := Option.bind_eq_some.mp read
  obtain ⟨_,_,read⟩ := Option.bind_eq_some.mp read
  obtain ⟨_,_,read⟩ := Option.bind_eq_some.mp read
  obtain ⟨_,_,read⟩ := Option.bind_eq_some.mp read
  obtain ⟨_,ports,read⟩ := Option.bind_eq_some.mp read
  split at read <;> try contradiction
  obtain ⟨_,good,read⟩ := Option.bind_eq_some.mp read
  split at read <;> try contradiction
  obtain ⟨_,bad,read⟩ := Option.bind_eq_some.mp read
  split at read <;> try contradiction
  obtain ⟨_,_,read⟩ := Option.bind_eq_some.mp read
  cases read
  exact together ports good bad

theorem parsed (read : Foreign.Parser.read text = some h) : Shape h := by
  obtain ⟨⟨params,body⟩,parsed,rfl⟩ := Option.map_eq_some'.mp read
  exact parsedWith parsed

theorem resolved (read : Foreign.resolve texts name = some h) : Shape h := by
  obtain ⟨_,_,read⟩ := List.exists_of_findSome?_eq_some read
  exact parsed (Option.filter_eq_some.mp read).1

end ViveProofs.Renderer.Shared.External
