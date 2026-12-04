-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Carried.Invocation

/-! Classify a method from its actual arguments, live provider metadata, backing store and hook decisions. The result supplies a complete physical scenario, including the correct current element and guard pointer. For try-lock and close both permitted outcomes are covered. Blocking lock uses the final successful acquisition after earlier errors. -/
namespace Vive.C.Sync.Carried

open Callback.Workers (Program Shape Mode Cell Slots Return Term)
open Lock (Buf Heap Choices)
open Native (Question)
open Lock (Buffer Request Reply Event)
open Core.Reference.Library.SharedCell (Operation)
open Callback.Workers (Map Algebra Preserves)
variable {α β W X : Type}
open Lock (IssuedAt Served)
variable {p : Program} {ty : TypeInfo} {r : Role} {d : Decision} {x : Input α} {h last : Heap α}
variable {e : Choices} {s : Scenario} {old : Buf} {bytes : UInt64}
open Core.Reference (Value Memory)
open Core.Reference.Library.SharedCell (full handle guardValue)
variable {view : α → Value}
open Typed (Host Options Permit)
open Core.Reference.Scheduler (World)
open Core.Reference.Interleaving.Segments (Clock)
variable {q : Core.CheckedProc} {src : Core.Checked} {state : Host} {w : World}
variable {call_ : Invocation α} {v : α}

private theorem create (alloc : admissible h e (.create v)) : Classified h e (.create v) := by
  cases pick : e.data with
  | none => exact ⟨.noBuffer,⟨0,0,v⟩,Lock.vacant,rfl,⟨trivial,trivial,pick⟩,fun h => by cases h⟩
  | some ptr =>
    obtain ⟨nonzero,None_,ok⟩ := alloc _ pick
    cases has : e.source.key with
    | none => exact ⟨.noCell,⟨ptr,0,v⟩,Lock.vacant,rfl,⟨has,trivial,pick,nonzero,None_⟩,fun h => by cases h⟩
    | some k =>
      rw [has] at ok
      cases ok with
      | fresh space pos =>
        cases made : e.source.initialized
        · exact ⟨.uninitialized,⟨ptr,k,v⟩,Lock.vacant,rfl,⟨⟨has,pos,made⟩,space,pick,nonzero,None_⟩,fun h => by cases h⟩
        · exact ⟨.created,⟨ptr,k,v⟩,Lock.vacant,rfl,⟨⟨has,pos,made⟩,space,pick,nonzero,None_⟩,fun h => by cases h⟩

private theorem locking (inv : Packed h) (ok : admissible h e (.lock k wait)) : Classified h e (.lock k wait) := by
  obtain ⟨ready,required⟩ := ok
  cases ready with
  | @lock _ c _ _ _ got pos =>
    obtain ⟨x,key,ptr,val⟩ := inv.loaded got
    subst k
    by_cases grant : e.source.denied = false ∧ c.owner = none
    · have place : h.shared x.handle = some ⟨c.count,none,x.values.full⟩ := by rw [←grant.2,←ptr]; exact got
      exact ⟨.locked wait c.count,x,c.payload,rfl,⟨⟨pos,grant.1⟩,place,val⟩,fun h => by cases h⟩
    · have off : wait = false := by
        cases wait
        · rfl
        · exact (grant ⟨(required rfl).1,(required rfl).2 _ got⟩).elim
      have busy : e.source.denied ∨ c.owner ≠ none := by
        cases d : e.source.denied <;> simp_all
      subst wait
      exact ⟨.declined c.count c.owner,x,c.payload,rfl,⟨⟨pos,busy⟩,got,trivial⟩,fun h => by cases h⟩

private theorem closing (inv : Packed h) (live : Shared.Live h.shared) (ok : admissible h e (.close k)) : Classified h e (.close k) := by
  cases ok with
  | @close _ c _ got coherent =>
    obtain ⟨x,key,ptr,val⟩ := inv.loaded got
    subst k
    by_cases read_ : e.source.observed.getD c.count = 0
    · have z := coherent read_
      have idle := live.safe _ _ got z
      have at_ : h.shared x.handle = some ⟨0,none,x.values.full⟩ := by rw [←z,←idle,←ptr]; exact got
      rw [z] at read_
      exact ⟨.closed,x,c.payload,rfl,⟨read_,at_,val⟩,fun h => by cases h⟩
    · exact ⟨.busy c.count c.owner,x,c.payload,rfl,⟨read_,got,trivial⟩,fun h => by cases h⟩

theorem classify (inv : Packed h) (live : Shared.Live h.shared) (ok : admissible h e call_) : Classified h e call_ := by
  cases call_
  case create => exact create ok
  case lock => exact locking inv ok
  case close => exact closing inv live ok
  case clone k =>
    cases ok with
    | @retain _ c got fits =>
      obtain ⟨x,rfl,_,_⟩ := inv.loaded got
      exact ⟨.cloned c.count c.owner,x,c.payload,rfl,⟨fits,got,trivial⟩,fun h => by cases h⟩
  case release k =>
    cases ok with
    | @release _ c got pos owner =>
      obtain ⟨x,rfl,_,_⟩ := inv.loaded got
      exact ⟨.released c.count c.owner,x,c.payload,rfl,⟨⟨pos,owner⟩,got,trivial⟩,fun h => by cases h⟩
  case unlock k ptr value =>
    obtain ⟨ready,bk⟩ := ok
    cases ready with
    | @unlock _ c _ _ got owns =>
      have pos := inv.live k _ bk
      obtain ⟨v,stored_⟩ := pos.2.2
      have same : c.payload = Lock.full ptr := by simpa [backing,got] using bk
      have at_ : h.shared k = some ⟨c.count,some e.source.actor,Lock.full ptr⟩ := by rw [←owns,←same]; exact got
      exact ⟨.unlocked c.count,⟨ptr,k,value⟩,Lock.full ptr,rfl,⟨trivial,at_,pos.2.1,some v,stored_⟩,fun _ => rfl⟩

end Vive.C.Sync.Carried
