-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Traversal.Stores.Windows

/-! Locate the first turn of each requested range. A witness need
    only cover the prefix through the last arrival. It applies to
    every continuation of that prefix. -/
namespace ViveProofs.Traversal.Stores
open Vive.Core Reference Interleaving
open ViveProofs.Concurrency.Routing
open Scheduler (Task World)
open Vive.Runtime.Service (RunOptions)

private instance : DecidableEq ByteView := fun a b => by
  cases a; cases b
  simp only [ByteView.mk.injEq]
  infer_instance

private def same [DecidableEq α] (take : Result α) (v : α) : Option (PLift (take = .ok v)) :=
  match take with
  | .ok x => if h : x = v then some ⟨congrArg Except.ok h⟩ else none
  | _ => none

private def operands? (loop : Loop q hd) (slots : Slots) (v : ByteView) (b : UInt8) (i n : Nat) :
    Option (PLift (Operands loop v b (i+n) i slots)) := do
  let src ← same (readByteView slots loop.dst) v
  let val ← same (readArg slots loop.value) b.toUInt64
  let bound ← same (readArg slots loop.bound) (i+n).toUInt64
  let pos ← same (readArg slots (.reg loop.cursor)) i.toUInt64
  if size : v.length < UInt64.size ∧ i+n ≤ v.length ∧ v.external ∧ loop.binding.item < slots.size then
    return ⟨src.down,val.down,bound.down,pos.down,size.1,size.2.1,Nat.le_add_right i n,size.2.2.1,size.2.2.2⟩
  none

private theorem Arrived.place (h : Arrived v b i n child)
    (loc : ∀ path, subtree (side::path) t = subtree path child) : Arrived v b i n t := by
  obtain ⟨q,hd,loop,path,a,here,point⟩ := h
  exact ⟨q,hd,loop,side::path,a,by rw [loc,here],point⟩

def arrived? (v : ByteView) (b : UInt8) (i n : Nat) : (t : Task) → Option (PLift (Arrived v b i n t))
  | .returned .. => none
  | .active a => do
    let loop ← find? a.frame.proc a.frame.pc
    let slots ← operands? loop a.frame.slots v b i n
    return ⟨_,_,loop,[],a,rfl,.check ⟨rfl,rfl⟩ slots.down⟩
  | .joining _ _ _ l r =>
    match arrived? v b i n l with
    | some ok => some ⟨ok.down.place (side := false) (fun _ => rfl)⟩
    | none => (arrived? v b i n r).map fun ok => ⟨ok.down.place (side := true) (fun _ => rfl)⟩

private theorem earlier (took : Scheduler.step p cfg policy tick w t = .ok (u,z))
    (seen : (Windows.part v b i n).started p cfg policy u z ticks) :
    (Windows.part v b i n).started p cfg policy t w (tick::ticks) := by
  obtain ⟨start,tail,s,m,split,entered,arrival⟩ := seen
  refine ⟨tick::start,tail,s,m,congrArg (tick :: ·) split,?_,arrival⟩
  rw [Schedule.run,took]
  exact entered

private def locate? (v : ByteView) (b : UInt8) (i n : Nat) (p : Checked) (cfg : RunOptions) (policy : RunPolicy)
    (t : Task) (w : World) (ticks : List Nat) : Option (PLift ((Windows.part v b i n).started p cfg policy t w ticks)) :=
  match arrived? v b i n t with
  | some h => some ⟨[],ticks,t,w,rfl,rfl,h.down⟩
  | none =>
    match ticks with
    | [] => none
    | tick::tail =>
      match ran : Scheduler.step p cfg policy tick w t with
      | .error _ => none
      | .ok (u,z) => (locate? v b i n p cfg policy u z tail).map fun h => ⟨earlier ran h.down⟩

def Windows.locate? (p : Checked) (cfg : RunOptions) (policy : RunPolicy) (t : Task) (w : World)
    (ticks : List Nat) : (windows : Windows) → Option (PLift (windows.started p cfg policy t w ticks))
  | .part v b i n => Stores.locate? v b i n p cfg policy t w ticks
  | .split l r => do
    let left ← l.locate? p cfg policy t w ticks
    let right ← r.locate? p cfg policy t w ticks
    return ⟨left.down,right.down⟩

theorem Windows.extend {windows : Windows} (seen : windows.started p cfg policy t w ticks) :
    windows.started p cfg policy t w (ticks++more) := by
  induction windows with
  | part =>
    obtain ⟨start,tail,u,z,split,entered,here⟩ := seen
    exact ⟨start,tail++more,u,z,by rw [split,List.append_assoc],entered,here⟩
  | split _ _ il ir => exact ⟨il seen.1,ir seen.2⟩

end ViveProofs.Traversal.Stores
