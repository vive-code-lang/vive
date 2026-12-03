-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Aggregate.Remove
import Vive.Core.Reference.Library.Adapter.Structure

/-! Classify the branch being checked by the loop phase.
    Arithmetic expressions retain their source operands,
    including the one-based weight and signal penalty. -/
namespace Vive.Core.Reference.Library.TaskGroup.Aggregate

open Adapter (Reader Comparison Calculation)
variable {c : Config}

private theorem more (s : State c) (h : s.i < c.size) : IR.Cmp.lt.eval s.i.toUInt64 c.count := by
  apply decide_eq_true
  rw [UInt64.lt_iff_toNat_lt,s.le h]
  exact h

private theorem ended (s : State c) (h : s.i = c.size) : IR.Cmp.lt.eval s.i.toUInt64 c.count = false := by
  rw [h,show c.size.toUInt64 = c.count from UInt64.ofNat_toNat]
  simp [IR.Cmp.eval]

private def bound (phase : Phase) : Option (Comparison (env c phase) .lt (.ref .index) (.lit c.count)) :=
  match phase with
  | .building .. => some ⟨true,fun s => more _ s.property.1⟩
  | .read _ => some ⟨true,fun s => more _ s.property.1⟩
  | .built _ => some ⟨false,fun s => ended _ s.property.1⟩
  | .completed => some ⟨false,fun s => ended _ s.property⟩
  | _ => none

private def compare (phase : Phase) (f : IR.Cmp) (a b : Num) : Option (Comparison (env c phase) f a b) :=
  match phase,f,a,b with
  | ph,.lt,.ref .index,.lit t => if h : c.count = t then h ▸ bound ph else none
  | .building sel trigger,.eq,.ref .index,.lit t => if h : t = c.position then
      some ⟨trigger,fun s => by rw [h]; exact s.property.2.2⟩ else none
  | .building sel _,.eq,.ref .reject,.lit t => if h : t = c.selector then
      some ⟨sel,fun s => by rw [h]; exact s.property.2.1⟩ else none
  | .built pause,.eq,.ref .reject,.lit t => if h : t = c.stop then
      some ⟨pause,fun s => by rw [h]; exact s.property.2⟩ else none
  | _,_,_,_ => none

private def calculate (phase : Phase) (f : IR.Bin) (a b : Num) : Option (Calculation (env c phase) f a b) :=
  match phase,f,a,b with
  | _,.add,.ref .index,.lit t =>
    if h : t = 1 then some ⟨.ref .next,fun s => by rw [h]; exact (UInt64.ofNat_add _ _).symm⟩ else none
  | .take,.add,.ref .prev,.lit t =>
    if h : t = 1 then some ⟨.ref .index,fun s => by
      rw [h]
      change (s.val.i-1).toUInt64+1 = s.val.i.toUInt64
      rw [show (s.val.i-1).toUInt64+1 = (s.val.i-1+1).toUInt64 from (UInt64.ofNat_add _ _).symm]
      rw [Nat.sub_add_cancel (show 1 ≤ s.val.i from s.property)]⟩ else none
  | _,.mul,.ref .val,.ref .next => some ⟨.ref .weighted,fun _ => rfl⟩
  | .take,.mul,.ref .last,.ref .index => some ⟨.ref .back,fun s => by
      change s.val.x.val (s.val.i-1) * s.val.i.toUInt64 = s.val.x.val (s.val.i-1) * (s.val.i-1+1).toUInt64
      rw [Nat.sub_add_cancel (show 1 ≤ s.val.i from s.property)]⟩
  | _,.add,.ref .acc,.ref .weighted => some ⟨.ref .plus,fun _ => rfl⟩
  | _,.add,.ref .acc,.ref .back => some ⟨.ref .more,fun _ => rfl⟩
  | _,.mul,.lit t,.ref .flag =>
    if h : t = c.penalty then some ⟨.ref .bonus,fun s => by rw [h]; rfl⟩ else none
  | _,.add,.ref .acc,.ref .bonus => some ⟨.ref .raised,fun _ => rfl⟩
  | _,_,_,_ => none

private def effects (phase : Phase) (op : Op) (a : Cells) (k : Nat) : Option (Adapter.Effect (env c phase) op a k) :=
  match phase,op,k with
  | .allocate b,.init _ arg,0 => if h : a.number? arg = some (.lit c.count) then some (allocate b h) else none
  | .building spec test,.put i j,0 =>
    if h : a.object? i = some (.atom .jobs) ∧ a.object? j = some (fresh c spec test) then some (put h.1 h.2) else none
  | .read ok,.stake i ix _,0 =>
    if h : a.object? i = some (.atom .rows) ∧ a.number? ix = some (.ref .index) then some (collect ok h.1 h.2) else none
  | .take,.take i _,0 => if h : a.object? i = some (.atom .jobs) then some (pop h) else none
  | .empty,.take i _,0 => if h : a.object? i = some (.atom .jobs) then some (empty h) else none
  | .empty,.releaseEmpty i,0 => if h : a.object? i = some (.atom .jobs) then some (releaseJobs h) else none
  | .completed,.releaseEmpty i,0 => if h : a.object? i = some (.atom .rows) then some (releaseRows h) else none
  | _,.len _ i,0 =>
    if h : a.object? i = some (.atom .rest) then some (measure h .kept (·.kept) (fun _ => rfl) (fun _ => rfl))
    else if h : a.object? i = some (.atom .popped) then some (measure h .prev (·.i-1) (fun _ => rfl) (fun _ => rfl)) else none
  | _,_,_ => none

def reader (p : Checked) (c : Config) (phase : Phase) : Reader (env c phase) p where
  compare := compare phase
  calculate := calculate phase
  primitive := fun op s k => effects phase op s k <|> Adapter.structured? (fun x : Sample c phase => x.val.env) op s k

end Vive.Core.Reference.Library.TaskGroup.Aggregate
