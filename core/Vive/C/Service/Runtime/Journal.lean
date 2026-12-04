-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Runtime.Parser.Source

/-!
# Receipt storage for an observed FIFO

Parse the reallocating append in the supplied channel header. The
LP64 size check precedes the geometric expansion. An exhausted
allocator exits the process before publication.
-/
namespace Vive.C.Service.Runtime

inductive Fault where
  | undefined
  | exit (code : Nat)
  deriving DecidableEq, Repr

abbrev Result := Except Fault

structure Growth where
  divisor : Nat
  factor : Nat
  initial : Nat
  overflow : Nat
  oom : Nat
  deriving DecidableEq, Repr

def Growth.standard : Growth := ⟨2,2,8,70,70⟩

namespace Parser
open Scalar.Header

def growth (ls : List String) : Option Growth := do
  let ts ← definition ls "static void vive_channel_record" "uint64_t value"
  let ts ← consume "if (vive_queue.count == vive_queue.capacity) {" ts
  let .number divisor :: ts ← consume "if (vive_queue.capacity > SIZE_MAX / sizeof *vive_queue.sent /" ts | none
  let .number overflow :: ts ← consume ") _Exit(" ts | none
  let .number factor :: ts ← consume "); size_t capacity = vive_queue.capacity ?" ts | none
  let .number initial :: ts ← consume "* vive_queue.capacity :" ts | none
  let ts ← consume "; uint64_t *sent = realloc(vive_queue.sent, capacity * sizeof *sent);" ts
  let .number oom :: ts ← consume "if (!sent) _Exit(" ts | none
  complete "); vive_queue.sent = sent; vive_queue.capacity = capacity; } vive_queue.sent[vive_queue.count++] = value; }" ts
  return ⟨divisor,factor,initial,overflow,oom⟩

end Parser

structure Journal where
  sent : List UInt64 := []
  capacity : Nat := 0
  deriving DecidableEq, Repr

def Journal.limit := (2^64-1)/8

def Journal.Valid (j : Journal) := j.sent.length ≤ j.capacity ∧ j.capacity ≤ limit

def Growth.next (g : Growth) (n : Nat) := if n = 0 then g.initial else g.factor*n

def Journal.record (j : Journal) (alloc : Bool) (v : UInt64) (g : Growth := .standard) : Result Journal :=
  if j.sent.length < j.capacity then .ok {j with sent := j.sent ++ [v]}
  else if j.sent.length > j.capacity then .error .undefined
  else if j.capacity > limit/g.divisor then .error (.exit g.overflow)
  else if !alloc then .error (.exit g.oom)
  else .ok ⟨j.sent ++ [v],g.next j.capacity⟩

def Journal.room (j : Journal) (allow : Bool) :=
  j.sent.length < j.capacity ∨ (j.capacity ≤ limit/2 ∧ allow)

theorem Journal.appended (hit : Journal.record j alloc v g = .ok k) : k.sent = j.sent ++ [v] := by
  unfold record at hit
  split at hit
  · cases hit; rfl
  repeat' first | (split at hit <;> try contradiction)
  cases hit
  rfl

theorem Journal.push (ok : Journal.Valid j) (can : j.room alloc) (v : UInt64) :
    ∃ k, j.record alloc v = .ok k ∧ k.Valid ∧ k.sent = j.sent ++ [v] := by
  rcases ok with ⟨bound,wide⟩
  by_cases free : j.sent.length < j.capacity
  · simp only [record,free,if_true]
    refine ⟨_,rfl,⟨?_,wide⟩,rfl⟩
    simp only [List.length_append,List.length_singleton]
    omega
  obtain ⟨size,allowed⟩ := can.resolve_left free
  simp only [record,free,if_false,show ¬j.sent.length > j.capacity by omega,Growth.standard,
    show ¬j.capacity > limit/2 by omega,allowed,Bool.not_true,Bool.false_eq_true]
  refine ⟨_,rfl,?_,rfl⟩
  simp only [Valid,List.length_append,List.length_singleton,Growth.next]
  have enough : 8 ≤ limit := by decide
  split <;> omega

theorem Journal.exhausted (ok : Journal.Valid j) (cant : ¬j.room alloc) (v : UInt64) :
    j.record alloc v = .error (.exit 70) := by
  have bound := ok.1
  have full : ¬j.sent.length < j.capacity := fun h => cant (.inl h)
  simp only [record,full,if_false,show ¬j.sent.length > j.capacity by omega,Growth.standard]
  split
  · rfl
  · have no : alloc = false := by
      cases alloc
      · rfl
      · exact (cant (.inr ⟨by omega,rfl⟩)).elim
    simp [no]

theorem Journal.valid_record (ok : Journal.Valid j) (hit : j.record alloc v = .ok z) : z.Valid := by
  by_cases space : j.room alloc
  · obtain ⟨_,run,valid,_⟩ := Journal.push ok space v
    cases Except.ok.inj (run.symm.trans hit)
    exact valid
  · rw [Journal.exhausted ok space] at hit
    cases hit

end Vive.C.Service.Runtime
