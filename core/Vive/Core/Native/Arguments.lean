-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Membership
import Vive.Core.Check.CallAccess
import Vive.Core.IR.Operands
import Vive.Core.IR.Program
import Vive.Core.IR.SlotCounts

/-! Decide what crosses a worker boundary. Package planning and C emission
    use the same argument modes for retained values and borrowed places. -/
namespace Vive.Core.Native

/-- Argument positions supplied by each bound frame, keyed by worker symbol. -/
abbrev BoundWorker.Positions := List Nat
abbrev BoundWorker.Frames := Std.HashMap String BoundWorker.Positions

def rawValue (retained : Bool) (s : Slot) :=
  retained && (s.ty.isScalar || (s.ty matches .ref _))

/-- A descriptor issued for a call needs an address only for that call.
    User-opened windows may be reused. A fork needs stable storage through
    the join, beyond the expression that initializes the child frame. -/
def callViews (q : CheckedProc) : Thunk (Std.HashSet Nat) := Thunk.mk fun _ => Id.run do
  let mut views := {}
  for ins in q.code do
    match ins with
    | .step (.host (.shareBytes i _)) .. | .step (.lendOctets i _) .. | .step (.object (.lend i ..)) .. =>
      views := views.insert i
    | .step .joinStart .. => return {}
    | _ => pure ()
  return views

/-- Only an address can replace the caller's whole slot. The other
    forms give the worker a value or a temporary descriptor. -/
inductive Passing where
  | address | value | scalarCopy
  | readOnly (value : Bool)
  | window (range : CallWindow) (value guard : Bool)
  deriving Inhabited

structure Argument where
  slot : Nat
  ty : Ty
  passing : Passing
  deriving Inhabited

def Argument.writes (a : Argument) : Bool := a.passing matches .address

/-- Address-mode scalars need to know whether any other formal shares their slot. -/
abbrev withRepeatedSlots (_values : Nat) (args : List Nat) (visit : (Nat → Bool) → α) : α :=
  visit (repeatedSlots args)

@[noinline] private def delayedCounts (xs : List Nat) := Thunk.mk fun _ => slotCounts xs

/-- Count directly for a few address arguments. On a wide call, defer the
    shared table until a whole scalar needs it. Projected windows never do. -/
@[inline] private def indexedRepeats (values : Nat) (args : List Nat) (visit : (Nat → Bool) → α) :=
  if args.length - values ≤ 64 then visit (repeatedSlots args) else
    let counts := delayedCounts args
    visit fun i => counts.get.getD i 0 > 1

@[csimp] private theorem withRepeatedSlots_eq : @withRepeatedSlots = @indexedRepeats := by
  funext α values args visit
  unfold indexedRepeats
  split
  · rfl
  · apply congrArg visit
    funext i
    simp [repeatedSlots,delayedCounts,Thunk.get,slotCounts_eq]

@[inline] def wholeArgument (views : Thunk (Std.HashSet Nat)) (value : Bool) (repeated : Nat → Bool)
    (i : Nat) (formal : Slot) (actual : Ty) : Argument :=
  let localView := !value && formal.live && formal.ty.isWindow && !formal.ty.isExclusiveView &&
    views.get.contains i
  -- Repeated read-only scalars need distinct objects at a restrict boundary.
  let mode := if actual.reborrowsAs formal.ty || localView then .readOnly value
    else if value then .value else if formal.ty.isScalar && repeated i then .scalarCopy else Passing.address
  ⟨i,formal.ty,mode⟩

/-- A single window always needs its own bounds check. With several windows,
    a nonzero sibling start can establish the end of a prefix on the same slot. -/
inductive CallWindows where
  | empty
  | single (range : CallWindow)
  | pair (a b : CallWindow) (guardA guardB : Bool)
  | indexed (ranges : Array (Option (CallWindow × Bool)))

namespace CallWindows

private def multiplePrefixes : List CallWindow → Bool
  | [] => false
  | w :: rest =>
    if w.start == .lit 0 then rest.any (·.start == .lit 0) else multiplePrefixes rest

def starts (slots : Array Nat) (ws : List CallWindow) : Std.HashSet (Nat × Arg) :=
  .ofList <| ws.filterMap fun w =>
    if w.start == .lit 0 then none else slots[w.position]?.map (·,w.start)

def needsGuard (slots : Array Nat) (ws : List CallWindow)
    (supplied : Option (Std.HashSet (Nat × Arg))) (w : CallWindow) : Bool :=
  w.start != .lit 0 || !slots[w.position]?.any fun parent =>
    match supplied with
    | some keys => keys.contains (parent,w.count)
    | none => ws.any fun v => v.start == w.count && v.start != .lit 0 && slots[v.position]? == some parent

/-- Fill backwards to retain the first range at each argument position. -/
@[inline] def byPosition (n : Nat) (ws : List CallWindow) (guard : CallWindow → Bool) :=
  ws.foldr (fun w (ranges : Array (Option (CallWindow × Bool))) =>
    ranges.setIfInBounds w.position (some (w,guard w))) (Array.replicate n none)

def prepare (args : List Nat) (ws : List CallWindow) : CallWindows :=
  match ws with
  | [] => .empty
  | [w] => .single w
  | [a,b] => .pair a b (a.needsBounds args ws) (b.needsBounds args ws)
  | _ =>
    let slots := args.toArray
    let supplied := if multiplePrefixes ws then some (starts slots ws) else none
    .indexed (byPosition slots.size ws (needsGuard slots ws supplied))

@[inline] def get? (windows : CallWindows) (pos : Nat) : Option (CallWindow × Bool) :=
  match windows with
  | .empty => none
  | .single w => if w.position == pos then some (w,true) else none
  | .pair a b ga gb =>
    if a.position == pos then some (a,ga) else if b.position == pos then some (b,gb) else none
  | .indexed ranges => ranges[pos]?.join

end CallWindows

/-- Pair the slots at their formal ordinals without building two intermediate lists. -/
@[inline] def pairArguments (xs : List Nat) (formals : List Slot)
    (f : Nat → Nat → Slot → Result Argument) : Result (List Argument) :=
  go xs formals #[]
where
  @[specialize] go : List Nat → List Slot → Array Argument → Result (List Argument)
    | i :: more, slot :: rest, plan => do go more rest (plan.push (← f plan.size i slot))
    | _, _, plan => pure plan.toList

def arguments (typeAt : Nat → Result Ty) (views : Thunk (Std.HashSet Nat)) (values : List Nat)
    (formals : List Slot) (args : List Nat) (windows : List CallWindow) : Result (List Argument) :=
  let ranges := CallWindows.prepare args windows
  let kept := values.length
  Analysis.withMembers kept values fun byValue => withRepeatedSlots kept args fun repeated =>
    pairArguments args formals fun pos i formal => do
      let value := byValue pos
      if let some (w,guard) := ranges.get? pos then
        return ⟨i,formal.ty,.window w value guard⟩
      return wholeArgument views value repeated i formal (← typeAt i)

end Vive.Core.Native
