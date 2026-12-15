-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Foreign.Handler

/-! Each parsed write targets a pointer formal and reads a stage
    whose address was actually passed to the provider. The two
    branches have independent lists of distinct destinations. -/
namespace ViveProofs.Renderer.Shared.External
open Vive.C.Scalar
open Vive.C.Scalar.Foreign (Handler Copies)
variable {inputs staged : Std.HashMap Place Nat} {params : List Variable} {args : List Actual}

structure Shape (h : Handler) : Prop where
  distinct : ∀ ok, ((h.writes ok).map Prod.fst).Nodup
  destination : ∀ ok pair, pair ∈ h.writes ok → (h.params[pair.1]?).any Variable.pointer
  source : ∀ ok pair, pair ∈ h.writes ok → h.operands[pair.2]? = some none

private def Routed (params : List Variable) (args : List Actual) (p : Nat × Nat) :=
  (params[p.1]?).any Variable.pointer ∧ (args[p.2]?).any Actual.pointer

private abbrev loc := Foreign.Parser.locations

private theorem found {xs : List α} (ptr : α → Bool) (place : α → Place) (p : Place)
    (read : (Vive.Analysis.Indexed.firstPositions xs fun x => (ptr x,place x))[(true,p)]? = some i) :
    (xs[i]?).any ptr := by
  rw [Vive.Analysis.Indexed.firstPositions_eq] at read
  obtain ⟨pos,both,_⟩ := List.findIdx?_eq_some_iff_getElem.mp read
  simpa [pos] using (Prod.mk.inj (eq_of_beq both)).1

private theorem copy (read : Foreign.Parser.copy (loc params args) ts = some (pair,tail)) : Routed params args pair := by
  unfold Foreign.Parser.copy at read
  obtain ⟨_,_,read⟩ := Option.bind_eq_some.mp read
  split at read <;> try contradiction
  obtain ⟨_,_,read⟩ := Option.bind_eq_some.mp read
  split at read <;> try contradiction
  obtain ⟨_,dst,read⟩ := Option.bind_eq_some.mp read
  obtain ⟨_,src,read⟩ := Option.bind_eq_some.mp read
  cases read
  exact ⟨found Variable.pointer Variable.place _ dst,found Actual.pointer Actual.place _ src⟩

private theorem collected (fuel : Vive.C.Fuel) (ts : Tokens) :
    ∀ p ∈ (TokenReader.collect (Foreign.Parser.copy (loc params args)) fuel ts).1, Routed params args p := by
  induction fuel generalizing ts with
  | done => simp [TokenReader.collect,TokenReader.collect.go]
  | more next ih =>
    cases hit : Foreign.Parser.copy (loc params args) ts with
    | none => simp [TokenReader.collect_more,hit]
    | some item =>
      simp only [TokenReader.collect_more,hit,List.forall_mem_cons]
      exact ⟨copy hit,ih _ _⟩

private theorem copies (read : Foreign.Parser.copies (loc params args) ts = some ops) :
    (ops.map Prod.fst).Nodup ∧ ∀ p ∈ ops, Routed params args p := by
  unfold Foreign.Parser.copies at read
  obtain ⟨_,valid,read⟩ := Option.bind_eq_some.mp read
  cases read
  simp [guard] at valid
  exact ⟨valid.2,collected _ _⟩

private theorem stage {i : Nat} (read : args.mapM (Foreign.Parser.operand inputs staged) = some ops)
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

private theorem together (ports : args.mapM (Foreign.Parser.operand inputs staged) = some ops)
    (good : Foreign.Parser.copies (loc params args) ts = some yes)
    (bad : Foreign.Parser.copies (loc params args) rest = some no) :
    Shape ⟨name,params,symbol,ops,yes,no,saved⟩ := by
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

theorem parsedWith (read : Foreign.Parser.readWith head decode ts mixed = some (params,h)) : Shape h := by
  unfold Foreign.Parser.readWith at read
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,_,read⟩ := Option.bind_eq_some.mp read
  obtain ⟨⟨_,_⟩,_,read⟩ := Option.bind_eq_some.mp read
  obtain ⟨_,_,read⟩ := Option.bind_eq_some.mp read
  obtain ⟨_,_,read⟩ := Option.bind_eq_some.mp read
  obtain ⟨_,_,read⟩ := Option.bind_eq_some.mp read
  obtain ⟨_,ports,read⟩ := Option.bind_eq_some.mp read
  obtain ⟨⟨_,_⟩,seen_,eq⟩ := Option.bind_eq_some.mp read
  cases eq
  unfold Foreign.Parser.exits at seen_
  obtain ⟨⟨_,_⟩,_,seen_⟩ := Option.bind_eq_some.mp seen_
  obtain ⟨_,good,seen_⟩ := Option.bind_eq_some.mp seen_
  obtain ⟨_,bad,seen_⟩ := Option.bind_eq_some.mp seen_
  cases seen_
  exact together ports good bad

theorem parsed (read : Foreign.Parser.reader mixed text = some h) : Shape h := by
  obtain ⟨_,_,read⟩ := Option.bind_eq_some.mp read
  obtain ⟨⟨params,body⟩,parsed,rfl⟩ := Option.map_eq_some'.mp read
  exact parsedWith parsed

theorem resolved (read : Foreign.resolveIn mixed texts name = some h) : Shape h := by
  obtain ⟨_,_,read⟩ := List.exists_of_findSome?_eq_some read
  exact parsed (Option.filter_eq_some.mp read).1

end ViveProofs.Renderer.Shared.External
