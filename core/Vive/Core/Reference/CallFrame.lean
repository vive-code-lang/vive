-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program
import Vive.Core.Reference.Operands
import Vive.Core.CallSlots

/-! Arguments, window preflight, local initialization and caller restoration. -/
namespace Vive.Core.Reference

/-- A call moves its arguments out of the caller, then restores exactly those
    slots on either ordinary return. The callee can change every passed slot. -/
def moveArgs (slots : Slots) (args : List Nat) : Slots :=
  args.foldl (fun s i => s.set! i none) slots

/-- The reference scheduler transfers physical values and their associated
    bank histories using the same ordered list of actual arguments. -/
def gatherArgs [Inhabited α] (slots : Array α) (args : List Nat) : Array α :=
  (args.map (fun i => slots[i]!)).toArray

@[csimp] private theorem gatherArgs_eq_direct : @gatherArgs = @CallSlots.gather := by
  funext α inst slots args
  exact CallSlots.gather_eq slots args

@[simp] theorem gatherArgs_size [Inhabited α] (slots : Array α) (args : List Nat) :
    (gatherArgs slots args).size = args.length := by simp [gatherArgs]

/-- A gathered formal reads its corresponding caller slot. -/
theorem gatherArgs_slot [Inhabited α] {s : Array α} {ids : List Nat} {i j : Nat}
    (pos : ids[j]? = some i) : (gatherArgs s ids)[j]? = some s[i]! := by
  simp [gatherArgs,pos]

theorem gatherArgs_value [Inhabited α] {i j : Nat} (s : Array α) (ids : List Nat) (pos : ids[j]? = some i) :
    (gatherArgs s ids)[j]! = s[i]! := by
  rw [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,gatherArgs_slot pos]
  rfl

def restoreArgs [Inhabited α] (saved : Array α) (args : List Nat) (returned : Array α) : Array α :=
  args.zipIdx.foldl (fun (s : Array α) (i,j) => s.set! i returned[j]!) saved

@[csimp] private theorem restoreArgs_eq_direct : @restoreArgs = @CallSlots.restore := by
  funext α inst saved args returned
  exact CallSlots.restore_eq saved args returned

theorem moveArgs_size (s : Slots) (args : List Nat) : (moveArgs s args).size = s.size :=
  args.foldlRecOn (motive := fun t : Slots => t.size = s.size) _ rfl fun _ size _ _ => by
    simpa [Array.set!_eq_setIfInBounds] using size

/-- Suspending a frame clears exactly the slots passed to the worker. -/
theorem moveArgs_slot (s : Slots) (args : List Nat) (i : Nat) :
    (moveArgs s args)[i]? = s[i]?.map (fun v => if i ∈ args then none else v) := by
  induction args generalizing s with
  | nil => simp [moveArgs]
  | cons j rest ih =>
    change (moveArgs (s.set! j none) rest)[i]? = _
    rw [ih]
    by_cases same : j = i
    · subst j
      by_cases inside : i < s.size
      · simp [Array.set!_eq_setIfInBounds,inside]
      · rw [Array.getElem?_eq_none (by simpa using Nat.le_of_not_gt inside),Array.getElem?_eq_none (Nat.le_of_not_gt inside)]
        rfl
    · simp [Array.set!_eq_setIfInBounds,same,Ne.symm same]

theorem moveArgs_value (s : Slots) (args : List Nat) (i : Nat) :
    (moveArgs s args)[i]! = if i ∈ args then none else s[i]! := by
  simp only [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,moveArgs_slot]
  cases s[i]? <;> simp [show (default : Option Value) = none from rfl]

theorem moveArgs_join (s : Slots) (args : List Nat) (i : Nat) :
    (moveArgs s args)[i]?.join = if i ∈ args then none else s[i]?.join := by
  rw [moveArgs_slot]
  cases s[i]? <;> simp

theorem restoreArgs_size [Inhabited α] (s : Array α) (args : List Nat) (returned : Array α) :
    (restoreArgs s args returned).size = s.size :=
  args.zipIdx.foldlRecOn (motive := fun t : Array α => t.size = s.size) _ rfl fun _ size pair _ => by
    cases pair
    simpa [Array.set!_eq_setIfInBounds] using size

def prepareWindows (slots : Slots) (args : List Nat) :
    List CallWindow → Slots → List (Nat × ByteView) → Result (Option (Slots × List (Nat × ByteView)))
  | [], values, parents => pure (some (values,parents))
  | w :: ws, values, parents => do
    let parent ← readByteView slots args[w.position]!
    let start := (← readArg slots w.start).toNat
    let count := (← readArg slots w.count).toNat
    let some child := parent.window start count w.stride | return none
    prepareWindows slots args ws (values.set! w.position (some (.byteView child))) ((w.position,parent)::parents)

/-- Evaluate windows against the untouched caller and retain every parent
    descriptor for restoration on either ordinary callee return. -/
def prepareCall (slots : Slots) (args : List Nat) (windows : List CallWindow) :=
  prepareWindows slots args windows (gatherArgs slots args) []

theorem prepare_empty (s : Slots) (args : List Nat) :
    prepareCall s args [] = .ok (some (gatherArgs s args,[])) := rfl

def WindowSlice (s : Slots) (w : CallWindow) (parent child : ByteView) : Prop :=
  ∃ i n, readArg s w.start = .ok i ∧ readArg s w.count = .ok n ∧ parent.window i.toNat n.toNat w.stride = some child

/-- Each successful step reads the original caller, then replaces one formal
    and saves its parent before processing the remaining windows. -/
theorem prepare_cons (done : prepareWindows s args (w::ws) initial parents = .ok (some (actual,kept))) :
    ∃ parent child, readByteView s args[w.position]! = .ok parent ∧ WindowSlice s w parent child ∧
      prepareWindows s args ws (initial.set! w.position (some (.byteView child)))
        ((w.position,parent)::parents) = .ok (some (actual,kept)) := by
  obtain ⟨parent,read,next⟩ := Result.bind_ok done
  obtain ⟨i,first,next⟩ := Result.bind_ok next
  obtain ⟨n,count,next⟩ := Result.bind_ok next
  cases narrowed : parent.window i.toNat n.toNat w.stride with
  | none => simp [narrowed,pure,Except.pure] at next
  | some child => exact ⟨parent,child,read,⟨i,n,first,count,narrowed⟩,by simpa only [narrowed] using next⟩

theorem prepare_size (done : prepareCall s args windows = .ok (some (actual,kept))) :
    actual.size = args.length := by
  have size (ws : List CallWindow) (initial parents)
      (ran : prepareWindows s args ws initial parents = .ok (some (actual,kept))) : actual.size = initial.size := by
    induction ws generalizing initial parents with
    | nil => cases ran; rfl
    | cons w ws ih =>
      obtain ⟨_,_,_,_,more⟩ := prepare_cons ran
      simpa using ih _ _ more
  simpa using size windows _ [] done

def restoreParents (views : List (Nat × ByteView)) (returned : Slots) : Slots :=
  views.foldl (fun s (i,view) => s.set! i (some (.byteView view))) returned

def Value.isView (v : Value) := v matches .span .. | .byteView ..

def initialView (args : Slots) : ByteSource → Option Value
  | .literal b => some (.byteView ⟨b.region, 0, b.data.size⟩)
  | .input i => args[i]?.join.filter Value.isView

def initialLocal (args : Slots) (s : Slot) := s.byteSource.bind (initialView args)

theorem initial_view (hit : initialLocal args s = some v) : v.isView := by
  cases src : s.byteSource <;> simp only [initialLocal,src,Option.bind] at hit
  · contradiction
  rename_i b
  cases b with
  | literal => cases hit; rfl
  | input => exact (Option.filter_eq_some.mp hit).2

def entrySlots (p : CheckedProc) (args : Slots) : Slots :=
  args ++ p.decl.locals.toArray.map (initialLocal args)

/-- Initialize directly in the frame. Byte sources still read the original arguments. -/
private def initializeSlots (p : CheckedProc) (args : Slots) : Slots :=
  p.decl.locals.foldl (fun frame slot => frame.push (initialLocal args slot)) args

@[csimp] private theorem entrySlots_eq_initialize : entrySlots = initializeSlots := by
  funext p args
  rw [entrySlots,initializeSlots,←List.foldl_map (f := initialLocal args) (g := Array.push),List.foldl_push]
  simp

theorem entrySlots_width {q : CheckedProc} {args : Slots} (arity : args.size = q.decl.args.length) :
    (entrySlots q args).size = q.decl.slots.length := by simp [entrySlots,Proc.slots,arity]

/-- Local initialization preserves every formal, including vacant outputs. -/
theorem entrySlots_arg {q : CheckedProc} {args : Slots} (room : i < args.size) :
    (entrySlots q args)[i]? = args[i]? := by rw [entrySlots,Array.getElem?_append_left room]

theorem entrySlots_value {q : CheckedProc} {args : Slots} (room : i < args.size) :
    (entrySlots q args)[i]! = args[i]! := by
  simp only [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,entrySlots_arg room]

theorem entrySlots_actual {q : CheckedProc} {s : Slots} {xs : List Nat} {i j : Nat} (pos : xs[j]? = some i) :
    (entrySlots q (gatherArgs s xs))[j]? = some s[i]! := by
  rw [entrySlots_arg (by simpa using (List.getElem?_eq_some_iff.mp pos).1),gatherArgs_slot pos]

/-- After the arguments, local slots follow the order of the declarations. -/
theorem entrySlots_local {q : CheckedProc} {args : Slots} (past : args.size ≤ i) :
    (entrySlots q args)[i]? = q.decl.locals[i-args.size]?.map (initialLocal args) := by
  rw [entrySlots,Array.getElem?_append_right past,Array.getElem?_map,List.getElem?_toArray]

theorem entrySlots_local_value {q : CheckedProc} {args : Slots} (past : args.size ≤ i)
    (declared : q.decl.locals[i-args.size]? = some slot) :
    (entrySlots q args)[i]! = initialLocal args slot := by
  rw [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,entrySlots_local past,declared]
  rfl

/-- A local without a byte initializer contributes a vacant cell to the
new frame. An out-of-range slot also reads as vacant. -/
theorem entry_vacant {args : Slots} {proc : CheckedProc}
    (local_ : args.size ≤ i) (unbound : proc.decl.locals[i-args.size]?.all (·.byteSource.isNone)) :
    (entrySlots proc args)[i]?.join = none := by
  rw [entrySlots_local local_]
  cases h : proc.decl.locals[i-args.size]? <;> simp_all [initialLocal]

/-- These locals have no byte initializer and enter the reference frame vacant. -/
abbrev VacantLocals (p : CheckedProc) (count : Nat) : Prop :=
  p.decl.locals.length = count ∧ p.decl.locals.all (·.byteSource.isNone) = true

private theorem initialLocals_vacant (args : Slots) (locals : List Slot)
    (empty : locals.all (·.byteSource.isNone) = true) :
    locals.map (initialLocal args) = List.replicate locals.length none := by
  induction locals with
  | nil => rfl
  | cons s rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at empty
    have source : s.byteSource = none := Option.isNone_iff_eq_none.mp empty.1
    simp [initialLocal, source, ih empty.2, List.replicate_succ]

theorem entry_vacant_locals {p : CheckedProc} {count : Nat}
    (vacant : VacantLocals p count) (args : Slots) :
    entrySlots p args = args ++ Array.replicate count none := by
  unfold entrySlots
  congr 1
  apply Array.toList_inj.mp
  simpa [vacant.1] using initialLocals_vacant args p.decl.locals vacant.2

/-- Capturing an input preserves its region, start and length. -/
theorem entry_input_view (p : CheckedProc) (args : Slots) {j src : Nat} {s : Slot} {view : ByteView}
    (localSlot : p.decl.locals[j]? = some s) (source : s.byteSource = some (.input src))
    (input : args[src]? = some (some (Value.byteView view))) :
    (entrySlots p args)[args.size + j]? = some (some (Value.byteView view)) := by
  rw [entrySlots_local (by omega),Nat.add_sub_cancel_left,localSlot]
  simp [initialLocal,source,initialView,input,Value.isView]

/-- An initially live local holds a view, including a captured input. -/
theorem entry_local_view (p : CheckedProc) (args : Slots) (i : Nat)
    (localSlot : args.size ≤ i) (live : (entrySlots p args)[i]? = some (some v)) : v.isView := by
  rw [entrySlots_local localSlot] at live
  obtain ⟨_,_,eq⟩ := Option.map_eq_some.mp live
  exact initial_view eq

/-- An initialized local holds an immutable descriptor. Word locals still
    enter vacant, including those selected for narrow arithmetic. -/
theorem entry_local_not_word (p : CheckedProc) (args : Slots) (i : Nat)
    (localSlot : args.size ≤ i) (v : UInt64) :
    (entrySlots p args)[i]? ≠ some (some (.word v)) := by
  intro live
  have impossible := entry_local_view p args i localSlot live
  contradiction

end Vive.Core.Reference
