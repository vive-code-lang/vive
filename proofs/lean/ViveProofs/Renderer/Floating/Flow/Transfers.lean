-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Floating.Flow.Frame
import ViveProofs.Renderer.Floating.Flow.Objects
import Vive.Core.Reference.Typing.Simple

/-!
# Retirement and transfer of scalar objects

The source slot becomes vacant upon retirement or movement. Its C
object stays allocated and may retain stale bits. For every live
source slot, the typing and layout proofs recover a word or raw IEEE
value, whose drop preserves the heap. Movement copies that value
before the destination becomes live.
-/

namespace ViveProofs.Renderer.Floating.Flow

open Vive.Core Native Reference Reference.Machine
open Arithmetic (AtPhysicalFrame AtFrame)
open Typed
open Native.FloatingC.Workers (storage)
open Native.FloatingC.Flow (Signature Places locations homes)
open Vive.C.Floating (Worker Fragment)
open Vive.C.Scalar (Variable Address Store CType Number)
open FrameOccupancy.Composition (Shaped)

variable {vs : Places} {q : CheckedProc} {pc : Nat} {slots : Slots} {w : Worker} {i j : Nat} {x y : Variable}

theorem storageAt (sig : Signature q w) (inside : i < q.decl.slots.length) :
    ∃ ty, storage ((Typing.env p q.decl plan).ty i) = some ty := by
  have kinds : ∀ slot ∈ q.decl.slots, (storage slot.ty).isSome := by
    intro slot h
    rcases List.mem_append.mp h with par | loc
    · obtain ⟨j,hit⟩ := List.mem_iff_getElem?.mp par
      have pos := getElem?_pos w.params j ((arity sig) ▸ (List.getElem?_eq_some_iff.mp hit).1)
      rw [param_type sig pos hit]; rfl
    · exact sig.2 _ loc
  have got := getElem?_pos q.decl.slots i inside
  obtain ⟨ty,h⟩ := Option.isSome_iff_exists.mp (kinds _ (List.mem_of_getElem? got))
  exact ⟨ty,by simpa [Typing.Env.ty,Typing.Env.slot,Typing.env,got] using h⟩

theorem releases [Resources] (kind : storage ty = some carrier)
    (shape : Shaped rs (FrameOccupancy.Composition.layout rs ty) v) :
    release v m = m ∧ ∃ n, representation v = some n ∧ n.ty = carrier := by
  cases ty <;> try contradiction
  all_goals cases kind; cases shape; exact ⟨by rw [release],_,rfl,rfl⟩

theorem clearing (typed : Typing.WellTyped p root notes) (here : AtPhysicalFrame p root notes ⟨q,pc,slots⟩)
    (hit : q.code[pc]? = some (.step (.clear i) yes no)) :
    advance p policy ⟨q,pc,slots⟩ [] mem = .ok (.next ⟨q,yes,slots.set! i none⟩ [] mem) ∧
    AtPhysicalFrame p root notes ⟨q,yes,slots.set! i none⟩ := by
  obtain ⟨_, st, types, reads, flow⟩ := AtFrame.instruction typed here hit Realizes.weaken
  have ran : runOp policy slots mem (.clear i) = .ok ⟨true,slots.set! i none,mem⟩ := rfl
  refine ⟨by simp [advance,hit,ran,bind,Except.bind,pure,Except.pure], flow .success ?_⟩
  exact (st.retire _).simple types.1 reads ran rfl rfl (by simp [Fresh,Operation.lend?])

theorem dropping (typed : Typing.WellTyped p root notes) (here : AtPhysicalFrame p root notes ⟨q,pc,slots⟩)
    (sig : Signature q w) (hit : q.code[pc]? = some (.step (.drop i) yes no)) :
    advance p policy ⟨q,pc,slots⟩ [] mem = .ok (.next ⟨q,yes,slots.set! i none⟩ [] mem) ∧
    AtPhysicalFrame p root notes ⟨q,yes,slots.set! i none⟩ := by
  obtain ⟨_, st, types, reads, flow⟩ := AtFrame.instruction typed here hit Realizes.weaken
  have state := st.retire (.drop i)
  obtain ⟨v,got,shape⟩ := state.read ((reads.2.1 (.take,i) List.mem_cons_self).1.1)
  have lt := (Array.getElem?_eq_some_iff.mp (Renderer.Workers.live_cell got)).1
  obtain ⟨_,kind⟩ := storageAt sig ((width here) ▸ lt)
  obtain ⟨free,_⟩ := releases (m := mem) kind shape
  have ran : runOp policy slots mem (.drop i) = .ok ⟨true,slots.set! i none,mem⟩ := by
    simp [runOp,got,bind,Except.bind,pure,Except.pure,free]
  refine ⟨by simp [advance,hit,ran,bind,Except.bind,pure,Except.pure], flow .success ?_⟩
  exact state.simple types.1 reads ran rfl rfl (by simp [Fresh,Operation.lend?])

abbrev previous (s : Slots) (take : Bool) (i : Nat) := if take then s.set! i none else s
abbrev passed (s : Slots) (take : Bool) (i j : Nat) (v : Value) := (previous s take i).set! j (some v)

open Native.FloatingC.Flow (transfer)

theorem passing (typed : Typing.WellTyped p root notes) (here : AtPhysicalFrame p root notes ⟨q,pc,slots⟩)
    (sig : Signature q w) (hit : q.code[pc]? = some (.step (transfer take i j) yes no)) :
    ∃ v n, slots[i]? = some (some v) ∧ representation v = some n ∧
      advance p policy ⟨q,pc,slots⟩ [] mem = .ok (.next ⟨q,yes,passed slots take i j v⟩ [] mem) ∧
      AtPhysicalFrame p root notes ⟨q,yes,passed slots take i j v⟩ := by
  obtain ⟨_, st, types, reads, flow⟩ := AtFrame.instruction typed here hit Realizes.weaken
  let op := transfer take i j
  have state := st.retire op
  obtain ⟨v,got,shape⟩ := state.read (i := i) (by
    cases take
    · exact (reads.2.1 (.read,i) List.mem_cons_self).1
    · exact (reads.2.1 (.take,i) (List.mem_cons_of_mem _ List.mem_cons_self)).1.1)
  have lt := (Array.getElem?_eq_some_iff.mp (Renderer.Workers.live_cell got)).1
  obtain ⟨_,kind⟩ := storageAt sig ((width here) ▸ lt)
  obtain ⟨_,n,rep,_⟩ := releases (m := mem) kind shape
  have ran : runOp policy slots mem (transfer take i j) = .ok ⟨true,passed slots take i j v,mem⟩ := by
    cases take <;> simp [transfer,runOp,scalarResult,got,bind,Except.bind,pure,Except.pure,passed,previous]
  refine ⟨v,n,?_,rep,?_,flow .success ?_⟩
  · apply Option.join_eq_some.mp
    rw [← CallInventory.value_eq_join]
    exact FrameOccupancy.Composition.source_slot got
  · cases take <;> simp only [transfer, Bool.false_eq_true, ↓reduceIte] at hit ran <;>
      simp [advance,hit,ran,bind,Except.bind,pure,Except.pure]
  · cases take
    · exact state.scalar types reads ran
    · exact state.simple types.1 reads ran rfl rfl (by simp [Fresh,Operation.lend?,transfer])

theorem copied (take : Bool) {addr : Address} {store : Store} (obj : Space vs addr store slots) (sep : Separate (homes vs) addr j)
    (src : vs i = some x) (dst : vs j = some y) (kind : y.ty = x.ty)
    (read : slots[i]? = some (some v)) (rep : representation v = some n)
    (hit : w.fetch pc_ = some (FloatingC.Flow.assignment y (.load (.outer x.place)) next)) :
    ∃ after, w.step host addr ⟨pc_,store⟩ = .running ⟨Vive.C.label next,after⟩ ∧
      Space vs addr after (passed slots take i j v) := by
  obtain ⟨ty_,eval⟩ := obj.load src read rep
  have to_ := kind.trans ty_
  obtain ⟨cell,found,ty,writable⟩ := obj.allocated dst
  let f : Fragment := ⟨none,y.place,.integer (.load (.outer x.place)),Vive.C.label next⟩
  have perform : Performs host (lookup addr store) f.rhs f.branch "" n.ty (some v) := .assign rfl eval rep
  have ran := Performs.exec perform found (ty.trans to_) writable
  have keep : Space vs addr store (previous slots take i) := by
    cases take
    · exact obj
    · exact obj.vacate i
  refine ⟨install addr store y.place (some v), ?_, keep.install sep dst to_ rep⟩
  change w.fetch pc_ = some (.transfer f) at hit
  simp only [Worker.step, hit, ran]
  rfl

end ViveProofs.Renderer.Floating.Flow
