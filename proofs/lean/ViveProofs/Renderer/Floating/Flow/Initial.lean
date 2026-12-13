-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Floating.Flow.Space
import ViveProofs.Renderer.Floating.Flow.Frame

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
open Vive.C.Scalar (Variable Address Store CType Number)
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

theorem Space.parameter (o : Space (locations q w) w.address store s) (idx : Indexed w) (sig : Signature q w)
    (hit : w.params[i]? = some v) : Carries v.ty s[i]? (store i) := by
  simpa only [Renderer.Workers.Indexed.parameter idx hit] using o i v (FloatingC.Flow.parameter sig hit)

/-- Physical Booleans denote zero or one. Integer words carry the
    sign- or zero-extended value of their declared C representation. -/
def Canonical (ty : Ty) (n : UInt64) : Prop :=
  match ty with
  | .boolean => CType.boolean.Fits n.toNat
  | .integer d => intWord (d.storage.rep.decode n) = n
  | _ => True

theorem number_canonical (kind : FloatingC.Workers.storage ty = some t) : Canonical ty n := by
  cases ty <;> try contradiction
  all_goals trivial

structure Inputs [Resources] (rs : List Record) (d : Proc) (s : Slots) : Prop
    extends FrameOccupancy.Composition.Inputs rs d s where
  canonical : ∀ (i : Nat) slot n, d.args[i]? = some slot →
    s[i]? = some (some (.word n)) → Canonical slot.ty n

open FrameOccupancy.Composition (Shaped Layout layout)

theorem encodable [Resources] {v : Value} (shape : Shaped rs (layout rs ty) v)
    (kind : storage ty = some c) :
    ∃ n, representation v = some n ∧ ((∀ u, v = .word u → Canonical ty u) → (physical c v n).ty = c) := by
  cases ty <;> try contradiction
  case word | octet | fp => cases kind; cases shape; exact ⟨_,rfl,fun _ => rfl⟩
  case boolean =>
    cases kind
    cases shape
    exact ⟨_,rfl,fun canonical => congrArg Number.ty (physical_bool _ (canonical _ rfl))⟩
  case integer d =>
    cases kind
    change Shaped rs (Layout.integer d.storage) v at shape
    unfold Layout.integer at shape
    split at shape
    · rename_i oct
      rw [beq_iff_eq.mp oct]
      cases shape
      exact ⟨_,rfl,fun _ => rfl⟩
    · cases shape
      rename_i u
      refine ⟨_,rfl,fun canonical => congrArg Number.ty (physical_input _ ?_)⟩
      change intWord (Arithmetic.represent d.storage.rep _) = u
      rw [←Arithmetic.decode_encode,intWord_nat]
      exact canonical _ rfl

theorem Space.enter (idx : Indexed w) (sig : Signature q w) (inputs : Inputs rs q.decl args) :
    Space (locations q w) w.address (initial w args) (entrySlots q args) := by
  intro i v hit
  obtain ⟨phys,same,_⟩ := position idx hit
  refine ⟨args[w.address v.place]?.join.bind (input v.ty),by rw [initial,phys]; rfl,?_⟩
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
  refine ⟨?_,by simp [same within,arg,input,repr]⟩
  obtain ⟨_,enc,kind⟩ := encodable shape (param_type sig decl slot)
  cases Option.some.inj (repr.symm.trans enc)
  exact (kind (fun _ val => inputs.canonical _ _ _ slot (val ▸ arg))).symm

theorem shapedAt (here : Arithmetic.AtPhysicalFrame p root notes ⟨q,pc,s⟩)
    (decl : q.decl.slots[i]? = some slot) (actual : s[i]? = some (some value)) :
    Shaped p.records (layout p.records slot.ty) value := by
  obtain ⟨_,_,_,state⟩ := here
  obtain ⟨lt,got⟩ := Array.getElem?_eq_some_iff.mp actual
  have stored := (state.slot i).typed value (by rwa [getElem!_pos s i lt])
  simpa [Typing.Env.ty,Typing.Env.slot,Typing.env,decl] using stored

theorem Space.dense (o : Space (locations q w) w.address store s) (idx : Indexed w)
    (sig : FloatingC.Workers.Signature q w) (here : Arithmetic.AtPhysicalFrame p root notes ⟨q,pc,s⟩) :
    Objects w w.address store s := by
  have len := width here
  rw [FloatingC.Flow.dense sig] at o
  rw [FloatingC.Flow.size sig] at len
  refine ⟨idx.separate,fun _ _ hit => o.allocated hit,?_⟩
  intro i v n slot enc
  have hit := getElem?_pos w.vars i (len ▸ (Array.getElem?_eq_some_iff.mp slot).1)
  have row : q.decl.slots.map (FloatingC.Workers.storage ·.ty) = w.vars.map (some ·.ty) := by
    simp [Vive.C.Scalar.Worker.vars,Proc.slots,sig.1,sig.2]
  have inside : i < q.decl.slots.length := (width here) ▸ (Array.getElem?_eq_some_iff.mp slot).1
  have decl := getElem?_pos q.decl.slots i inside
  have carrier := congrArg (fun l : List (Option CType) => l[i]?) row
  simp [List.getElem?_map,hit,decl] at carrier
  have kind := carrier_type carrier (shapedAt here decl slot) enc
  obtain ⟨_,cell,spec⟩ := o _ _ hit
  obtain ⟨_,repr⟩ := spec v n slot enc
  rw [kind,physical_self] at repr
  exact ⟨_,_,Floating.home hit,cell,kind,repr⟩

end ViveProofs.Renderer.Floating.Flow
