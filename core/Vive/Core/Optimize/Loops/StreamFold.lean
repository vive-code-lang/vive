-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Info
import Vive.Core.Optimize.Loops.Lanes.Body

/-! A group of independent folds. The sample coordinate advances once per
    backedge. Each vector lane keeps one stream's carried scalar for the
    entire loop, in source arithmetic order. -/
namespace Vive.Core.Loops.StreamFold
open Lanes

structure Stream where
  state : Nat
  result : Nat
  span : Lanes.Span
  deriving Inhabited, Repr

/-- The carried home consumes one sample directly on the right of the
    original binary operation. Its result flows back to the same home. -/
def Stream.follows (s : Stream) (lap : Lap) (p : IEEE.Precision) (op : IEEE.Binary) : Prop :=
  lap.frame[s.state]?.join = some (.term s.result) ∧ ∃ sample,
    lap.body.terms[s.result]? = some (.scalar (.binary p op (.input s.state) (.term sample))) ∧
    lap.body.terms[sample]? = some (.read s.span)

/-- Every complete sample group is inside each fitted input view. -/
theorem group_fits {first count stop bytes size : Nat} (size_pos : 0 < size)
    (fits : stop ≤ bytes / size) (group : first + count ≤ stop) :
    first * size + count * size ≤ bytes := by
  rw [← Nat.add_mul]
  exact (Nat.le_div_iff_mul_le size_pos).mp (Nat.le_trans group fits)

/-- Projecting a vector fold gives the original sequence of binary updates
    in one carried slot. No algebraic law on the operator is required. -/
theorem lane_order {α β : Type} (update : α → β → α) (columns : List (Nat → β)) (seed : Nat → α) (i : Nat) :
    (columns.foldl (fun acc col j => update (acc j) (col j)) seed) i =
      columns.foldl (fun acc col => update acc (col i)) (seed i) := by
  induction columns generalizing seed with
  | nil => rfl
  | cons col tail ih => exact ih (fun j => update (seed j) (col j))

private theorem sameOp {a b : IEEE.Binary} (h : a.symbol = b.symbol) : a = b := by
  cases a <;> cases b <;> simp [IEEE.Binary.symbol] at *

private def stream? (lap : Lap) (p : IEEE.Precision) (op : IEEE.Binary) (slot : Nat) :
    Option {s : Stream // s.follows lap p op} := do
  match home : lap.frame[slot]?.join with
  | some (.term result) =>
    match calcAt : lap.body.terms[result]? with
    | some (.scalar (.binary q fn (.input current) (.term sample))) =>
      if eq : p = q ∧ op.symbol = fn.symbol ∧ slot = current then
        match readAt : lap.body.terms[sample]? with
        | some (.read span) =>
          let layout := if p == .binary32 then ByteLayout.u32le else .u64le
          guard (span.layout == layout && span.contiguous && span.offset == 0 && span.base.isNone)
          have operation := sameOp eq.2.1
          return ⟨⟨slot,result,span⟩,home,sample,by rw [eq.1, operation, eq.2.2]; exact calcAt,readAt⟩
        | _ => none
      else none
    | _ => none
  | _ => none

private def mayUpdate : Op → Bool
  | .scalar _ (.binary ..) | .call .. => true
  | _ => false

private def trace? (effects : EffectPlan) (proc : CheckedProc) (region : Region)
    (first index : Nat) (limit : Arg) : Option (Lap × Lap) := do
  let header := region.header
  let slots := proc.decl.slots.toArray
  let start := Lap.enter proc header slots #[index] [] region.size
  let (lap,decision,choices) ← start.run? effects proc (fun i => slots[i]!.ty)
    region.contains region.size header first none
  guard (decision.isNone && choices.choices.isEmpty && !choices.fitsPresence)
  let body := lap.body
  guard (body.stores.isEmpty && body.windows.isEmpty && !body.ambient)
  let bounds := Thunk.mk fun _ => body.upperBounds body.fittedSpans
  guard (body.tests.all (·.fittedMap body bounds.get))
  guard (body.reads.all (·.cursor == index))
  guard (body.terms.all fun t => t matches .read _ | .scalar (.binary ..) | .binary ..)
  let .term inc ← lap.frame[index]! | none
  let .binary .add (.input prev) (.literal 1) ← body.terms[inc]? | none
  guard (prev == index)
  if let .reg i := limit then guard (start.frame[i]! == lap.frame[i]!)
  return (start,lap)

structure Plan (effects : EffectPlan) (proc : CheckedProc) (region : Region) where
  index : Nat
  limit : Arg
  first : Nat
  finish : Nat
  headerAt : proc.code[region.header]? = some (.step (.cmp .lt (.reg index) limit) first finish)
  precision : IEEE.Precision
  op : IEEE.Binary
  streams : Array Stream
  source : ∃ start lap, trace? effects proc region first index limit = some (start,lap) ∧
    ∀ s ∈ streams, s.follows lap precision op

private def collects? (proc : CheckedProc) (index : Nat) (start lap : Lap)
    (p : IEEE.Precision) (op : IEEE.Binary) :
    Option {ss : Array Stream // ∀ s ∈ ss, s.follows lap p op} := do
  let slots := proc.decl.slots.toArray
  let body := lap.body
  let mut bindings := #[]
  for slot in [:slots.size] do
    if start.frame[slot]!.isNone || slot == index || start.frame[slot]! == lap.frame[slot]! then continue
    guard (slots[slot]!.ty == .fp p)
    bindings := bindings.push (← stream? lap p op slot)
  let found := bindings
  let streams := found.map Subtype.val
  guard (streams.size >= 2)
  -- Each stream reads whole cells at the shared index. Index them
  -- once to account for every checked read and arithmetic effect.
  let mut sources : Std.HashMap Nat Lanes.Span := {}
  let mut results : Std.HashSet Nat := {}
  for s in streams do
    sources := sources.insert s.span.view s.span
    results := results.insert s.result
  guard (body.reads.all fun r => sources[r.view]? == some r)
  for i in [:body.terms.size] do
    if body.terms[i]!.changesFPStatus then guard (results.contains i)
  return ⟨streams,by
    intro s member
    obtain ⟨v,_,rfl⟩ := Array.mem_map.mp member
    exact v.property⟩

/-- Reuse the lane interpreter to follow an entire counted lap. Its byte
    bounds must imply every checked exit. Apart from the index, each live
    modification is one update with a direct sample operand. -/
def select? (effects : EffectPlan) (proc : CheckedProc) (region : Region) : Option (Plan effects proc region) := do
  let header := region.header
  guard (region.children.isEmpty)
  match atHead : proc.code[header]? with
  | some (.step (.cmp .lt (.reg index) limit) first finish) =>
    guard (region.contains first && !region.contains finish)
    guard (region.members.any fun pc => match proc.code[pc]! with
      | .step op .. => mayUpdate op
      | _ => false)
    match traced : trace? effects proc region first index limit with
    | none => none
    | some (start,lap) =>
      let (precision,op) ← lap.body.terms.findSome? fun
        | .scalar (.binary p fn ..) => some (p,fn)
        | _ => none
      let found ← collects? proc index start lap precision op
      return ⟨index,limit,first,finish,atHead,precision,op,found.val,⟨start,lap,traced,found.property⟩⟩
  | _ => none

end Vive.Core.Loops.StreamFold
