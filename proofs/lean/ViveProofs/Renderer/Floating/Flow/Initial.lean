-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Floating.Flow.Space

/-!
# Entry, parameter observation and dense storage

The layout associates each surviving object with a position in the
parsed declaration row. The first positions are parameters at the
same index in both frames, so their incoming bits agree. The local
objects receive fresh storage. If every slot has a declaration, the
sparse relation recovers the full positional relation.
-/

namespace ViveProofs.Renderer.Floating.Flow

open Vive.Core Native Reference
open Vive.C.Scalar (Variable Address Store CType)
open Vive.C.Floating (Worker)
open Native.FloatingC.Flow (locations Signature parameter storage)

variable {q : CheckedProc} {w : Worker} {i : Nat} {v : Variable} {args s : Slots} {store : Store}

theorem position (idx : Indexed w) (hit : locations q w i = some v) :
    w.vars[w.address v.place]? = some v ∧
      (i < w.params.length → w.address v.place = i) ∧
      (w.address v.place < w.params.length → w.address v.place = i) := by
  unfold locations at hit
  split at hit
  · rw [idx _ _ hit]
    exact ⟨hit,fun _ => rfl,fun _ => rfl⟩
  dsimp at hit
  split at hit <;> try contradiction
  exact Renderer.Workers.Indexed.bound_location idx hit

theorem arity (sig : Signature q w) : q.decl.args.length = w.params.length := by
  simpa using congrArg List.length sig.1

theorem param_type (sig : Signature q w) (hit : w.params[i]? = some v) (slot : q.decl.args[i]? = some a) :
    storage a.ty = some v.ty := by
  have eq := congrArg (fun ts : List (Option Vive.C.Scalar.CType) => ts[i]?) sig.1
  simpa [List.getElem?_map,hit,slot] using eq

theorem unsigned (eq : storage ty = some t) : t ≠ Vive.C.Scalar.CType.i64 := by
  cases ty <;> try contradiction
  · cases eq; decide
  · cases eq; decide
  · cases ‹Vive.IEEE.Precision› <;> cases eq <;> decide

theorem numeric (eq : FloatingC.Workers.storage ty = some t) : storage ty = some t ∧ t ≠ CType.boolean := by
  cases ty <;> try contradiction
  · cases eq; exact ⟨rfl,by decide⟩
  · cases ‹Vive.IEEE.Precision› <;> cases eq <;> exact ⟨rfl,by decide⟩

private theorem carrier_at {slots : List Slot} {vars : List Variable} {f : Ty → Option CType}
    (eq : slots.map (f ·.ty) = vars.map (some ·.ty)) (hit : vars[i]? = some v) :
    ∃ t, f t = some v.ty := by
  have mem : some v.ty ∈ vars.map (some ·.ty) := List.mem_map.mpr ⟨v,List.mem_of_getElem? hit,rfl⟩
  rw [←eq] at mem
  obtain ⟨_,_,known⟩ := List.mem_map.mp mem
  exact ⟨_,known⟩

theorem Space.parameter (o : Space (locations q w) w.address store s) (idx : Indexed w) (sig : Signature q w)
    (hit : w.params[i]? = some v) : Carries v.ty s[i]? (store i) := by
  obtain ⟨_,kind⟩ := carrier_at sig.1 hit
  have at_ := (o i v (FloatingC.Flow.parameter sig hit)).exact_ (unsigned kind)
  simpa only [Renderer.Workers.Indexed.parameter idx hit] using at_

/-- The physical input contract represents a Boolean as a word.
    At a C boundary that word has to denote one of the two truth values. -/
structure Inputs [Resources] (rs : List Record) (d : Proc) (s : Slots) : Prop
    extends FrameOccupancy.Composition.Inputs rs d s where
  truth : ∀ (i : Nat) slot n, d.args[i]? = some slot → slot.ty = .boolean →
    s[i]? = some (some (.word n)) → CType.boolean.Fits n.toNat

theorem Space.enter (idx : Indexed w) (sig : Signature q w) (inputs : Inputs rs q.decl args) :
    ExactSpace (locations q w) w.address (initial w args) (entrySlots q args) := by
  intro i v hit
  obtain ⟨phys,same,_⟩ := position idx hit
  refine ⟨(args[w.address v.place]?.join.bind representation).map (·.val),by rw [initial,phys]; rfl,?_⟩
  intro val n live repr
  have arg := supplied live repr
  have inside := (Array.getElem?_eq_some_iff.mp arg).1
  rw [inputs.arity] at inside
  have slot := getElem?_pos q.decl.args i inside
  have lit : q.decl.args[i].live := by simpa [arg] using (inputs.present _ _ slot).symm
  obtain ⟨_,found,shape⟩ := inputs.stored _ _ slot lit
  rw [CallInventory.value_eq_join,arg] at found
  cases Option.some.inj found
  have within := (arity sig) ▸ inside
  have decl : w.params[i]? = some v := by
    rw [same within,Vive.C.Scalar.Worker.vars,List.getElem?_append_left within] at phys
    exact phys
  refine ⟨?_,by simp [same within,arg,repr]⟩
  have known := param_type sig decl slot
  by_cases flag : q.decl.args[i].ty = .boolean
  · rw [flag] at shape known
    cases shape
    cases repr
    have fit := inputs.truth _ _ _ slot flag arg
    have eq : v.ty = .boolean := Option.some.inj known.symm
    simp [nativeType,eq]
    rw [if_pos fit]
  have k : FloatingC.Workers.storage q.decl.args[i].ty = some v.ty := by simpa [storage,flag] using known
  simpa [nativeType,(numeric k).2] using carrier_type k shape repr

theorem Space.dense (o : Space (locations q w) w.address store s) (idx : Indexed w)
    (sig : FloatingC.Workers.Signature q w) (width : s.size = q.decl.slots.length) : Objects w w.address store s := by
  rw [FloatingC.Flow.dense sig] at o
  rw [FloatingC.Flow.size sig] at width
  refine ⟨idx.separate,fun _ _ hit => o.allocated hit,?_⟩
  intro i v n slot enc
  have hit := getElem?_pos w.vars i (width ▸ (Array.getElem?_eq_some_iff.mp slot).1)
  have row : q.decl.slots.map (FloatingC.Workers.storage ·.ty) = w.vars.map (some ·.ty) := by
    simp [Vive.C.Scalar.Worker.vars,Proc.slots,sig.1,sig.2]
  obtain ⟨_,known⟩ := carrier_at row hit
  obtain ⟨typed,plain⟩ := numeric known
  obtain ⟨_,cell,spec⟩ := (o _ _ hit).exact_ (unsigned typed)
  obtain ⟨kind,repr⟩ := spec v n slot enc
  simp only [nativeType,plain,false_and,and_false,↓reduceIte] at kind
  exact ⟨_,_,Floating.home hit,cell,kind,repr⟩

end ViveProofs.Renderer.Floating.Flow
