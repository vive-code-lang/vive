-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Provider.Frame
import Vive.ScopedTraversal

/-! An ordinary window call lends a descriptor into the caller's
    original region. The return replaces the child descriptor with its
    parent while passing along the worker's current memory. -/

namespace Vive.Core.Reference

def windowArgs (s : Slots) (args : List Nat) (position : Nat) (child : ByteView) : Slots :=
  (args.map (fun i => s[i]!)).toArray.set! position (some (.byteView child))

theorem prepare_single (view : readByteView s args[w.position]! = .ok parent)
    (start : readArg s w.start = .ok first) (count : readArg s w.count = .ok width) :
    prepareCall s args [w] = .ok ((parent.window first.toNat width.toNat).map fun child =>
      (windowArgs s args w.position child,[(w.position,parent)])) := by
  change (do
    let v ← readByteView s args[w.position]!
    let a ← readArg s w.start
    let n ← readArg s w.count
    let some child := v.window a.toNat n.toNat | return none
    return some (windowArgs s args w.position child,[(w.position,v)])) = _
  simp only [view,start,count,bind,Except.bind]
  cases parent.window first.toNat width.toNat <;> rfl

theorem windowArgs_child {args : List Nat} (inside : position < args.length) :
    (entrySlots p (windowArgs s args position child))[position]? = some (some (.byteView child)) := by
  have valid : position < (windowArgs s args position child).size := by simp [windowArgs,inside]
  rw [entrySlots,Array.getElem?_append_left valid]
  simp [windowArgs,inside]

theorem windowArgs_other {args : List Nat} (source : args[i]? = some j) (other : position ≠ i) :
    (entrySlots p (windowArgs s args position child))[i]? = some s[j]! := by
  have valid : i < (windowArgs s args position child).size := by
    simpa [windowArgs] using (List.getElem?_eq_some_iff.mp source).1
  rw [entrySlots,Array.getElem?_append_left valid]
  simp [windowArgs,other,List.getElem?_map,source]

def ByteView.cell (parent : ByteView) (i : Nat) : ByteView := ⟨parent.region,parent.start+i,1⟩

theorem ByteView.window_one (parent : ByteView) (i : Nat) :
    parent.window i 1 = if i < parent.length then some (parent.cell i) else none := by
  by_cases inside : i < parent.length
  · simp [window,cell,inside,(show ¬ i+1 > parent.length by omega)]
  · simp [window,inside,(show i+1 > parent.length by omega)]

def ByteView.span (v : ByteView) : Vive.Memory.Span ByteRegion := ⟨v.region,v.start,v.length⟩

/-- The descriptor actually passed by a successful single-byte window
    has precisely the allocation and offset of the scoped plan's loan. -/
theorem ByteView.element (plan : ScopedTraversal.Plan) (parent : ByteView) (i : Nat) :
    (parent.cell i).span = (plan.element parent.span i).span := rfl

theorem ByteView.loan (plan : ScopedTraversal.Plan) (parent : ByteView) (inside : i < parent.length) :
    (⟨(parent.cell i).span,.write⟩ : Vive.Memory.Loan ByteRegion).reborrow ⟨parent.span,plan.input⟩ :=
  plan.element_reborrow parent.span inside

/-- On either exit every window position in the result is overwritten
    with its saved parent, independent of the worker's final descriptor. -/
theorem restore_window (prep : prepareCall s args windows = .ok (some (values,parents)))
    (window : w ∈ windows) (arg : args[w.position]? = some i) (inside : w.position < returned.size) :
    (restoreParents parents returned)[w.position]! = s[i]! := by
  obtain ⟨_,_,_,saved⟩ := prepare_views prep
  obtain ⟨_,same⟩ := prepare_projection prep (List.mem_zipIdx_iff_getElem?.mpr arg)
  apply Provider.restored _ _ _ inside _ same
  right
  have present : w.position ∈ parents.map Prod.fst := by
    rw [saved,List.mem_reverse]
    exact List.mem_map_of_mem window
  obtain ⟨⟨j,v⟩,found,rfl⟩ := List.mem_map.mp present
  exact ⟨v,found⟩

theorem restored_slot {s returned : Slots} (arg : args[j]? = some i) (last : i ∉ args.drop (j+1))
    (inside : i < s.size) (same : returned[j]! = s[i]!) :
    (restoreArgs (moveArgs s args) args returned)[i]? = s[i]? := by
  obtain ⟨fits,name⟩ := List.getElem?_eq_some_iff.mp arg
  have split : args.take j ++ i :: args.drop (j+1) = args := by
    rw [←name,←List.drop_eq_getElem_cons fits,List.take_append_drop]
  have eq := Range.restore_last_actual (moveArgs s args) returned (args.take j) (args.drop (j+1)) i
    (by rwa [moveArgs_size]) last
  rw [split,List.length_take,Nat.min_eq_left (Nat.le_of_lt fits),same] at eq
  simpa [inside,getElem!_pos] using eq

namespace Machine

def windowReturn (caller : Frame) (args : List Nat) (position : Nat) (parent : ByteView) (yes no : Nat) : Continuation :=
  ⟨{caller with slots := moveArgs caller.slots args},args,[(position,parent)],yes,no⟩

/-- The parent and every other operand come from the pre-call frame.
    A rejected projection takes the negative edge in that same frame. -/
theorem enter_window (call : f.proc.code[f.pc]? = some (.step (.call name ts args [w]) yes no))
    (target : graph.findProc? name = some callee) (ordinary : callee.decl.nativeLeaf = none)
    (view : readByteView f.slots args[w.position]! = .ok parent)
    (start : readArg f.slots w.start = .ok first) (count : readArg f.slots w.count = .ok width) :
    advance graph policy f stack m = .ok (match parent.window first.toNat width.toNat with
      | none => .next {f with pc := no} stack m
      | some child => .next (frame callee (windowArgs f.slots args w.position child))
          (windowReturn f args w.position parent yes no :: stack) m) := by
  rw [Checked.findProc?_eq] at target
  cases slice : parent.window first.toNat width.toNat <;>
    simp [advance,call,prepare_single view start count,slice,findProc,target,ordinary,
      windowReturn,bind,Except.bind,pure,Except.pure]

/-- On either return, the resumed caller has its original parent view
    at the declared position. It sees the worker's final memory, including
    any bytes written before refusal. -/
theorem leave_window (site : f.proc.code[f.pc]? = some (.ret ok))
    (arg : args[position]? = some i) (noAlias : i ∉ args.drop (position+1))
    (callerSlot : i < before.slots.size) (workerSlot : position < f.slots.size)
    (parentRead : readByteView before.slots i = .ok parent) :
    ∃ next : Frame, advance graph policy f (windowReturn before args position parent yes no :: stack) m =
      .ok (.next next stack m) ∧ next.proc = before.proc ∧ next.pc = (if ok then yes else no) ∧
      next.slots[i]? = before.slots[i]? := by
  simp only [advance,site,windowReturn,pure,Except.pure]
  refine ⟨_,rfl,rfl,rfl,restored_slot arg noAlias callerSlot ?_⟩
  rw [readByteView_iff.mp parentRead]
  simp [restoreParents,workerSlot,getElem!_pos]

end Machine

end Vive.Core.Reference
