-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Mapped.Vectors.Contraction

/-! The shrink target is clamped to the available prefix. A successful
resize releases the old credit only after the new budget is granted.
An empty target calls free and consumes no allocation attempt. -/
namespace ViveProofs.ABI.Mapped.Vectors

open Vive.Core Reference Reference.Machine
open Native.MappedC.Bodies (Context Inventory Key Row emit erase hasWord)
open Native.MappedC.Vectors (Rule gives closes pushes takes)
open Native.MappedC.Owners.Groups (Group)
open Vive.C.Mapped.Body (Cells Space Point Block put)
open Vive.C.Mapped.Owners (Ledger Allocator)
open Vive.C.Mapped.Vectors (Dense Library provider account)
open Vive.C.Resources (Storage)
open Vive.C.Resources.Growth (plan vacant)
open ViveProofs.ABI.Mapped.Owners (Paired Needed step atLabel transport)
open ViveProofs.ABI.Mapped.Owners.Groups (Current Progress kept advance)
open Bodies (Rep Holds)

variable {u : Inventory} {key : Key} {g : Group u key} {w : Context}
variable {space : Space} {policy : RunPolicy} {alloc : Allocator} {pc : Nat}
variable {slots : Slots} {mem : Memory} {cells : Cells} {l : Ledger}
variable {ks : List Continuation} {cs : List Vive.C.Mapped.Body.Saved}


open Reference.Library.WordVector (Buffer)
open Vive.C.Resources (freeStorage)
open Vive.C.Resources.Contraction (target)
open Vive.C.Mapped.Vectors (credit)
open Contraction (resize returned)

private theorem source (input : Received cells slots d b) (arg : readArg slots x = .ok n) :
    let amount := target b.storage n
    let (ok,after_) := Reference.request policy mem amount
    runOp policy slots mem (.shrinkTo d x) =
      if b.storage.capacity ≤ amount then .ok ⟨true,slots,mem⟩
      else if ok then .ok ⟨true,slots.set! d (some (.buffer amount (b.values.map Value.word))),returned after_ b.storage.capacity⟩
      else .ok ⟨false,slots,after_⟩ := by
  simp only [runOp,input.read,arg,target,input.valid.count,Array.size_map,bind,Except.bind,pure,Except.pure]
  by_cases hold : b.storage.capacity ≤ max b.values.size n.toNat
  · simp [hold]
  · cases Reference.request policy mem (max b.values.size n.toNat) with
    | mk ok after_ => cases ok <;> simp [hold,returned]

private theorem runs (input : Received cells slots d b) (arg : Vive.C.Mapped.Body.word cells x = some n) :
    let quantity := target b.storage n
    let a := resize alloc l b.storage quantity
    let book := account l quantity a
    let pub (s) := Point.mk y (put cells d (.vector {b with storage := s}))
    (Vive.C.Mapped.Vectors.Operation.shrink d x y no).execute .specified alloc l cells =
      if b.storage.capacity ≤ quantity then some (⟨y,cells⟩,l)
      else if quantity = 0 then some (pub b.storage.cleared,freeStorage l b.storage.allocation)
      else match a.published with
        | some s => some (pub s,credit book b.storage.capacity)
        | none => some (⟨no,cells⟩,book) := by
  have valid : b.storage.capacity < 2^64 ∧ b.storage.len ≤ b.storage.capacity := ⟨input.valid.bound,input.valid.capacity⟩
  simp only [Vive.C.Mapped.Vectors.Operation.execute,Vive.C.Mapped.Vectors.shrink,input.found,arg,Library.specified,
    if_pos valid,Vive.C.Resources.Contraction.plan,Option.bind_eq_bind,Option.bind]
  by_cases hold : b.storage.capacity ≤ target b.storage n
  · simp only [if_pos hold]; rfl
  simp only [if_neg hold]
  by_cases empty : target b.storage n = 0
  · simp only [if_pos empty]; rfl
  simp only [if_neg empty]
  unfold resize
  cases (Vive.C.Resources.Growth.call _ _ _ _).published <;> rfl

variable (c : Current g space policy w pc slots ks mem cells cs l)
include c

theorem shrink (site : w.proc.code[pc]? = some (.step (.shrinkTo d x) y n))
    (read : At w pc (.shrink d x (Vive.C.label y) (Vive.C.label n)))
    (live : (d,.vector) ∈ w.row pc) (arg : hasWord (w.row pc) x)
    (dest : gives w pc d y .vector) (fail : w.next n (w.row pc))
    (sync : Needed policy alloc l cells (w.worker.fetch (Vive.C.label pc))) : Progresses c alloc := by
  obtain ⟨b,src⟩ := receive c live
  obtain ⟨floor,expr,got⟩ := Holds.wordAt c.held arg
  let quantity := target b.storage floor
  let a := resize alloc l b.storage quantity
  let book := account l quantity a
  let after_ := (Reference.request policy mem quantity).2
  have inside : d < slots.size := c.size ▸ dest.1.1
  have min_ : b.storage.len ≤ quantity := Nat.le_max_left ..
  have logical_ := source (mem := mem) (policy := policy) src got
  have physical := runs (alloc := alloc) (l := l) (y := Vive.C.label y) (no := Vive.C.label n) src expr
  dsimp only at physical logical_
  by_cases enough : b.storage.capacity ≤ target b.storage floor
  · simp only [if_pos enough] at physical logical_
    exact next (dst := y) c read site logical_ rfl physical dest.2 rfl (Vive.C.Mapped.Body.Same.refl w.worker cells)
      (Holds.restrict c.held (keep live)) rfl c.paired
  simp only [if_neg enough] at physical logical_
  have less : quantity < b.storage.capacity := Nat.lt_of_not_ge enough
  by_cases empty : target b.storage floor = 0
  · simp only [empty,Reference.request,beq_self_eq_true,↓reduceIte] at physical logical_
    have valid := Contraction.valid_empty src.valid (show b.storage.len = 0 by unfold quantity at min_; omega)
    have provided : Holds _ _ _ _ _ _ := Holds.overwrite c.held inside (represented valid)
    have pair_ : Paired (freeStorage l b.storage.allocation) (returned mem b.storage.capacity) :=
      ⟨c.paired.attempts,c.paired.owners,c.paired.released,congrArg (·-b.storage.capacity) c.paired.held⟩
    exact next (dst := y) c read site logical_ rfl physical dest.2 (by simp) (kept read) provided rfl pair_
  rw [read] at sync
  simp only [if_neg empty] at physical
  have allowed : a.published.isSome = (Reference.request policy mem quantity).1 :=
    Contraction.permits c.paired empty less src.valid (sync b floor src.found expr less)
  have acct : Paired book after_ := records c.paired allowed
  have eq : Reference.request policy mem (target b.storage floor) = (a.published.isSome,after_) := by rw [allowed]
  have same : after_.regions = mem.regions := regions policy mem _
  cases h : a.published with
  | none =>
    simp only [eq,h,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at logical_
    simp only [show (resize alloc l b.storage (target b.storage floor)).published = none from h] at physical
    exact next (dst := n) c read site logical_ rfl physical fail rfl (Vive.C.Mapped.Body.Same.refl w.worker cells)
      c.held same acct
  | some s =>
    obtain ⟨valid,capacity_⟩ := Contraction.valid_resize src.valid min_ less h
    simp only [eq,h,Option.isSome_some,↓reduceIte] at logical_
    rw [show target b.storage floor = s.capacity from capacity_.symm] at logical_
    simp only [show (resize alloc l b.storage (target b.storage floor)).published = some s from h] at physical
    have supplied : Holds _ _ _ _ _ _ := Holds.overwrite c.held inside (represented valid)
    exact next (dst := y) c read site logical_ rfl physical dest.2 (by simp) (kept read) supplied same (Contraction.credited acct)

end ViveProofs.ABI.Mapped.Vectors
