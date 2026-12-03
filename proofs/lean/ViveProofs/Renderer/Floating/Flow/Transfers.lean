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
open Native.FloatingC.Workers (storage Signature)
open Vive.C.Floating (Worker Fragment)
open Vive.C.Scalar (Variable Address Store CType Number)
open FrameOccupancy.Composition (Shaped)

variable {q : CheckedProc} {pc : Nat} {slots : Slots} {w : Worker} {i j : Nat} {x y : Variable}

theorem storageAt (sig : Signature q w) (place : w.vars[i]? = some x) :
    storage ((Typing.env p q.decl plan).ty i) = some x.ty := by
  have eq : q.decl.slots.map (storage ·.ty) = w.vars.map (some ·.ty) := by
    simp only [Proc.slots,Vive.C.Scalar.Worker.vars,List.map_append,sig.1,sig.2]
  have loc := congrArg (fun ts : List (Option CType) => ts[i]?) eq
  simp only [List.getElem?_map,place,Option.map_some] at loc
  cases slot : q.decl.slots[i]? <;> simp [slot] at loc
  simpa [Typing.Env.ty,Typing.Env.slot,Typing.env,slot] using loc

theorem releases [Resources] (kind : storage ty = some carrier)
    (shape : Shaped rs (FrameOccupancy.Composition.layout rs ty) v) :
    release v m = m ∧ ∃ n, representation v = some n ∧ n.ty = carrier := by
  cases ty <;> try contradiction
  all_goals cases kind; cases shape; exact ⟨by rw [release],_,rfl,rfl⟩

theorem vacate (o : Objects w addr store slots) (i : Nat) : Objects w addr store (slots.set! i none) := by
  refine ⟨o.separate,o.allocated,?_⟩
  intro k v n live rep
  have old : slots[k]? = some (some v) := by
    obtain ⟨lt,got⟩ := Array.getElem?_eq_some_iff.mp live
    simp only [Array.set!_eq_setIfInBounds,Array.size_setIfInBounds] at lt
    by_cases same : i = k
    · subst k
      simp [Array.set!_eq_setIfInBounds,lt] at got
    · simpa [Array.set!_eq_setIfInBounds,same,Ne.symm same] using live
  exact o.values _ _ _ old rep

theorem clearing (typed : Typing.WellTyped p root notes) (here : AtPhysicalFrame p root notes ⟨q,pc,slots⟩)
    (hit : q.code[pc]? = some (.step (.clear i) yes no)) :
    advance p policy ⟨q,pc,slots⟩ [] mem = .ok (.next ⟨q,yes,slots.set! i none⟩ [] mem) ∧
    AtPhysicalFrame p root notes ⟨q,yes,slots.set! i none⟩ := by
  obtain ⟨_, st, types, reads, flow⟩ := AtFrame.instruction typed here hit Realizes.weaken
  have ran : runOp policy slots mem (.clear i) = .ok ⟨true,slots.set! i none,mem⟩ := rfl
  refine ⟨by simp [advance,hit,ran,bind,Except.bind,pure,Except.pure], flow .success ?_⟩
  exact (st.retire _).simple types.1 reads ran rfl rfl (by simp [Fresh])

theorem dropping (typed : Typing.WellTyped p root notes) (here : AtPhysicalFrame p root notes ⟨q,pc,slots⟩)
    (sig : Signature q w) (place : w.vars[i]? = some x) (hit : q.code[pc]? = some (.step (.drop i) yes no)) :
    advance p policy ⟨q,pc,slots⟩ [] mem = .ok (.next ⟨q,yes,slots.set! i none⟩ [] mem) ∧
    AtPhysicalFrame p root notes ⟨q,yes,slots.set! i none⟩ := by
  obtain ⟨_, st, types, reads, flow⟩ := AtFrame.instruction typed here hit Realizes.weaken
  have state := st.retire (.drop i)
  obtain ⟨v,got,shape⟩ := state.read ((reads.2.1 (.take,i) List.mem_cons_self).1.1)
  obtain ⟨free,_⟩ := releases (m := mem) (storageAt sig place) shape
  have ran : runOp policy slots mem (.drop i) = .ok ⟨true,slots.set! i none,mem⟩ := by
    simp [runOp,got,bind,Except.bind,pure,Except.pure,free]
  refine ⟨by simp [advance,hit,ran,bind,Except.bind,pure,Except.pure], flow .success ?_⟩
  exact state.simple types.1 reads ran rfl rfl (by simp [Fresh])

abbrev previous (s : Slots) (take : Bool) (i : Nat) := if take then s.set! i none else s
abbrev passed (s : Slots) (take : Bool) (i j : Nat) (v : Value) := (previous s take i).set! j (some v)

open Native.FloatingC.Flow (transfer)

theorem passing (typed : Typing.WellTyped p root notes) (here : AtPhysicalFrame p root notes ⟨q,pc,slots⟩)
    (sig : Signature q w) (place : w.vars[i]? = some x) (hit : q.code[pc]? = some (.step (transfer take i j) yes no)) :
    ∃ v n, slots[i]? = some (some v) ∧ representation v = some n ∧ n.ty = x.ty ∧
      advance p policy ⟨q,pc,slots⟩ [] mem = .ok (.next ⟨q,yes,passed slots take i j v⟩ [] mem) ∧
      AtPhysicalFrame p root notes ⟨q,yes,passed slots take i j v⟩ := by
  obtain ⟨_, st, types, reads, flow⟩ := AtFrame.instruction typed here hit Realizes.weaken
  let op := transfer take i j
  have state := st.retire op
  obtain ⟨v,got,shape⟩ := state.read (i := i) (by
    cases take
    · exact (reads.2.1 (.read,i) List.mem_cons_self).1
    · exact (reads.2.1 (.take,i) (List.mem_cons_of_mem _ List.mem_cons_self)).1.1)
  obtain ⟨_,n,rep,kind⟩ := releases (m := mem) (storageAt sig place) shape
  have ran : runOp policy slots mem (transfer take i j) = .ok ⟨true,passed slots take i j v,mem⟩ := by
    cases take <;> simp [transfer,runOp,scalarResult,got,bind,Except.bind,pure,Except.pure,passed,previous]
  refine ⟨v,n,?_,rep,kind,?_,flow .success ?_⟩
  · apply Option.join_eq_some.mp
    rw [← CallInventory.value_eq_join]
    exact FrameOccupancy.Composition.source_slot got
  · cases take <;> simp only [transfer, Bool.false_eq_true, ↓reduceIte] at hit ran <;>
      simp [advance,hit,ran,bind,Except.bind,pure,Except.pure]
  · cases take
    · exact state.scalar types reads ran
    · exact state.simple types.1 reads ran rfl rfl (by simp [Fresh,transfer])

theorem copied (take : Bool) {addr : Address} {store : Store} (obj : Objects w addr store slots) (inside : j < slots.size)
    (src : w.vars[i]? = some x) (dst : w.vars[j]? = some y) (kind : y.ty = n.ty)
    (read : slots[i]? = some (some v)) (rep : representation v = some n)
    (hit : w.fetch pc_ = some (FloatingC.Flow.assignment y (.load (.outer x.place)) next)) :
    ∃ after, w.step host addr ⟨pc_,store⟩ = .running ⟨Vive.C.label next,after⟩ ∧
      Objects w addr after (passed slots take i j v) := by
  obtain ⟨_,loc,eval⟩ := obj.values.load read rep
  cases Option.some.inj ((home src).symm.trans loc)
  obtain ⟨cell,found,ty,writable⟩ := obj.allocated _ _ dst
  let f : Fragment := ⟨none,y.place,.integer (.load (.outer x.place)),Vive.C.label next⟩
  have perform : Performs host (lookup addr store) f.rhs f.branch "" n.ty (some v) := .assign rfl eval rep
  have ran := Performs.exec perform found (ty.trans kind) writable
  have width : j < (previous slots take i).size := by
    cases take <;> simpa [previous, Array.set!_eq_setIfInBounds] using inside
  have keep : Objects w addr store (previous slots take i) := by
    cases take
    · exact obj
    · exact vacate obj i
  refine ⟨install addr store y.place (some v), ?_, keep.install dst width kind rep⟩
  change w.fetch pc_ = some (.transfer f) at hit
  simp only [Worker.step, hit, ran]
  rfl

end ViveProofs.Renderer.Floating.Flow
