import ExchangeMachine
import Vive.Core.ScalarForwarding

namespace TypedSplit.SplitWrapper
open Vive.Core Vive.Core.Reference Vive.Core.Reference.Machine

structure Target where
  name : String
  types : List Ty

private def wrapOrder := [0,10,1,1,9,2,3,4,5,6,7]
private def pairOrder (reversed : Bool) := if reversed then [0,3,4,1,2,5,6,7,8,9,10] else [0,1,2,3,4,5,6,7,8,9,10]

def wrapperCode (target : Target) : Array Instr := #[
  .step (.set 10 (.lit 0)) 1 1, .step (.len 8 0) 2 2,
  .step (.cmp .le (.reg 1) (.reg 8)) 3 6,
  .step (.bin .sub 9 (.reg 8) (.reg 1)) 4 4,
  .step (.call target.name target.types wrapOrder []) 5 6, .ret true, .ret false]

def forwardCode (reversed : Bool) (target : Target) : Array Instr := #[
  .step (.call target.name target.types (pairOrder reversed) []) 1 2, .ret true, .ret false]

structure Binding (shape : Target → Array Instr) (body : List Instr) where
  target : Target
  exactBody : body = (shape target).toList

def inspectWrapper : (body : List Instr) → Option (Binding wrapperCode body)
  | [.step (.set 10 (.lit 0)) 1 1, .step (.len 8 0) 2 2,
     .step (.cmp .le (.reg 1) (.reg 8)) 3 6, .step (.bin .sub 9 (.reg 8) (.reg 1)) 4 4,
     .step (.call name ts [0,10,1,1,9,2,3,4,5,6,7] []) 5 6, .ret true, .ret false] => some ⟨⟨name,ts⟩, rfl⟩
  | _ => none

def inspectForward (reversed : Bool) (body : List Instr) : Option (Binding (forwardCode reversed) body) :=
  match reversed, body with
  | false, [.step (.call name ts [0,1,2,3,4,5,6,7,8,9,10] []) 1 2, .ret true, .ret false] => some ⟨⟨name,ts⟩,rfl⟩
  | true, [.step (.call name ts [0,3,4,1,2,5,6,7,8,9,10] []) 1 2, .ret true, .ret false] => some ⟨⟨name,ts⟩,rfl⟩
  | _, _ => none

/-- The independently authored client passes two local indices, two resource
    values, a direction, and an outcome through its checked generic call. -/
structure Extras where
  li : UInt64
  ri : UInt64
  first : Value
  second : Value
  reverse : UInt64
  outcome : UInt64

private def extra (a : Extras) : Slots :=
  #[some (.word a.li), some (.word a.ri), some a.first, some a.second, some (.word a.reverse), some (.word a.outcome)]

def inputs (cap : Nat) (cells : Array Value) (cut : UInt64) (a : Extras) : Slots :=
  #[some (.buffer cap cells), some (.word cut)] ++ extra a

private def staged (cap : Nat) (cells : Array Value) (cut : UInt64) (a : Extras) (size right zero : Option Value) : Slots :=
  inputs cap cells cut a ++ #[size,right,zero]

def children (cap : Nat) (cells : Array Value) (first count second length : UInt64) (a : Extras) : Slots :=
  #[some (.buffer cap cells),some (.word first),some (.word count),some (.word second),some (.word length)] ++ extra a

private theorem entered (d : CheckedProc) (locals : VacantLocals d 3) (cap cells cut a) :
    frame d (inputs cap cells cut a) = ⟨d,0,staged cap cells cut a none none none⟩ := by
  unfold frame
  rw [entry_vacant_locals locals]
  rfl

private theorem setZero (policy : RunPolicy) (mem : Memory) (cap cells cut a) :
    runOp policy (staged cap cells cut a none none none) mem (.set 10 (.lit 0)) =
      .ok ⟨true,staged cap cells cut a none none (some (.word 0)),mem⟩ := rfl

private theorem getSize (policy : RunPolicy) (mem : Memory) (cap : Nat) (cells : Array Value) (cut a) :
    runOp policy (staged cap cells cut a none none (some (.word 0))) mem (.len 8 0) =
      .ok ⟨true,staged cap cells cut a (some (.word cells.size.toUInt64)) none (some (.word 0)),mem⟩ := rfl

private theorem testCut (policy : RunPolicy) (mem : Memory) (cap cells cut a size) :
    let s := staged cap cells cut a (some (.word size)) none (some (.word 0))
    runOp policy s mem (.cmp .le (.reg 1) (.reg 8)) = .ok ⟨decide (cut ≤ size),s,mem⟩ := rfl

private theorem getRight (policy : RunPolicy) (mem : Memory) (cap cells cut a size) :
    runOp policy (staged cap cells cut a (some (.word size)) none (some (.word 0))) mem (.bin .sub 9 (.reg 8) (.reg 1)) =
      .ok ⟨true,staged cap cells cut a (some (.word size)) (some (.word (size-cut))) (some (.word 0)),mem⟩ := rfl

private theorem prepareSplit (cap cells cut a size) :
    let s := staged cap cells cut a (some (.word size)) (some (.word (size-cut))) (some (.word 0))
    prepareCall s wrapOrder [] = .ok (some (children cap cells 0 cut cut (size-cut) a,[])) := rfl

/-- A cut beyond the live prefix refuses before the callback. The original
    owner and six ordinary operands remain in place. Only scratch locals changed. -/
theorem refuses (p : Checked) (policy : RunPolicy) (d : CheckedProc)
    (binding : Binding wrapperCode d.code.toList) (locals : VacantLocals d 3)
    (cap : Nat) (cells : Array Value) (cut size : UInt64) (a : Extras) (mem : Memory)
    (extent : size.toNat = cells.size) (bad : ¬ cut ≤ size) (stack : List Continuation) (fuel : Nat) :
    exec p policy (fuel+4) (frame d (inputs cap cells cut a)) stack mem =
      MachineWorker.afterReturn p policy fuel stack false (staged cap cells cut a (some (.word size)) none (some (.word 0))) mem := by
  have len : cells.size.toUInt64 = size := by rw [← extent]; simp [Nat.toUInt64]
  have body := Array.toList_inj.mp binding.exactBody
  rw [entered d locals]
  cases stack <;> simp [exec, advance, body, wrapperCode, setZero, getSize, len, testCut, bad,
    MachineWorker.afterReturn, bind, pure, Except.bind, Except.pure]

/-- The first callback frame receives one backing and the exact two children
    of the admitted cut. The saved caller holds the actual move/restore map. -/
theorem enters (p : Checked) (policy : RunPolicy) (d callee : CheckedProc)
    (binding : Binding wrapperCode d.code.toList) (locals : VacantLocals d 3)
    (linked : findProc p binding.target.name = .ok callee) (ordinary : callee.decl.nativeLeaf.isSome = false)
    (cap : Nat) (cells : Array Value) (cut size : UInt64) (a : Extras) (mem : Memory)
    (extent : size.toNat = cells.size) (valid : cut ≤ size) (stack : List Continuation) (fuel : Nat) :
    let s := staged cap cells cut a (some (.word size)) (some (.word (size-cut))) (some (.word 0))
    let k := Continuation.mk ⟨d,4,moveArgs s wrapOrder⟩ wrapOrder [] 5 6
    exec p policy (fuel+5) (frame d (inputs cap cells cut a)) stack mem =
      exec p policy fuel (frame callee (children cap cells 0 cut cut (size-cut) a)) (k::stack) mem := by
  have len : cells.size.toUInt64 = size := by rw [← extent]; simp [Nat.toUInt64]
  have body := Array.toList_inj.mp binding.exactBody
  rw [entered d locals]
  simp [exec, advance, body, wrapperCode, setZero, getSize, len, testCut, valid, getRight,
    prepareSplit, linked, ordinary, bind, pure, Except.bind, Except.pure]

/-- Forwarding a pair moves the root once and carries each start and length
    together, in the source-selected order. Both continuations keep their edges. -/
theorem forwards (p : Checked) (policy : RunPolicy) (d callee : CheckedProc) (reversed : Bool)
    (binding : Binding (forwardCode reversed) d.code.toList) (locals : VacantLocals d 0)
    (linked : findProc p binding.target.name = .ok callee) (ordinary : callee.decl.nativeLeaf.isSome = false)
    (cap : Nat) (cells : Array Value) (first count second length : UInt64) (a : Extras) (mem : Memory)
    (stack : List Continuation) (fuel : Nat) :
    let original := children cap cells first count second length a
    let supplied := if reversed then children cap cells second length first count a else original
    let indices := pairOrder reversed
    let k := Continuation.mk ⟨d,0,moveArgs original indices⟩ indices [] 1 2
    exec p policy (fuel+1) (frame d original) stack mem = exec p policy fuel (frame callee supplied) (k::stack) mem := by
  dsimp only
  have body := Array.toList_inj.mp binding.exactBody
  have entry : frame d (children cap cells first count second length a) = ⟨d,0,children cap cells first count second length a⟩ := by
    unfold frame
    rw [entry_vacant_locals locals]
    rfl
  rw [entry]
  cases reversed <;> simp [exec, advance, body, forwardCode, pairOrder, prepare_empty, gatherArgs, linked,
    ordinary, children, extra, bind, pure, Except.bind, Except.pure]

/-- Restore reads only the formal prefix of a callee frame. Its private locals
    do not participate in the caller's argument transfer. -/
private theorem restore_formal_prefix (saved : Slots) (args : List Nat) (returned tail : Slots)
    (enough : args.length ≤ returned.size) :
    restoreArgs saved args (returned ++ tail) = restoreArgs saved args returned := by
  have go (xs : List Nat) (offset : Nat) (s : Slots) (bound : offset + xs.length ≤ returned.size) :
      (xs.zipIdx offset).foldl (fun (st : Slots) (i,j) => st.set! i (returned ++ tail)[j]!) s =
      (xs.zipIdx offset).foldl (fun (st : Slots) (i,j) => st.set! i returned[j]!) s := by
    induction xs generalizing offset s with
    | nil => rfl
    | cons i rest ih =>
      have valid : offset < returned.size := by simp at bound; omega
      have all : offset < (returned ++ tail).size := by rw [Array.size_append]; omega
      have slot : (returned ++ tail)[offset]! = returned[offset]! := by
        rw [getElem!_pos (returned ++ tail) offset all, getElem!_pos returned offset valid, Array.getElem_append_left valid]
      simp only [List.zipIdx_cons, List.foldl_cons, slot]
      apply ih
      simp at bound
      omega
  exact go args 0 saved (by simpa using enough)

private theorem restoredSplit (cap : Nat) (cells changed : Array Value) (cut size : UInt64)
    (initial final : Extras) (tail : Slots) :
    let s := staged cap cells cut initial (some (.word size)) (some (.word (size-cut))) (some (.word 0))
    restoreArgs (moveArgs s wrapOrder) wrapOrder
        (restoreParents [] (children cap changed 0 cut cut (size-cut) final ++ tail)) =
      staged cap changed cut final (some (.word size)) (some (.word (size-cut))) (some (.word 0)) := by
  dsimp only [restoreParents, List.foldl_nil]
  rw [restore_formal_prefix _ _ _ _ (by change 11 ≤ 11; decide)]
  apply Array.toList_inj.mp
  simp [restoreArgs, moveArgs, wrapOrder, staged, inputs, children, extra] <;> rfl

private theorem restoredForward (reversed : Bool) (cap : Nat) (cells changed : Array Value)
    (first count second length : UInt64) (initial final : Extras) (tail : Slots) :
    let s := children cap cells first count second length initial
    let out := if reversed then children cap changed second length first count final
      else children cap changed first count second length final
    restoreArgs (moveArgs s (pairOrder reversed)) (pairOrder reversed) (restoreParents [] (out ++ tail)) =
      children cap changed first count second length final := by
  cases reversed <;> dsimp only [restoreParents, List.foldl_nil, Bool.false_eq_true, if_false, if_true]
  all_goals
    rw [restore_formal_prefix _ _ _ _ (by change 11 ≤ 11; decide)]
    apply Array.toList_inj.mp
    simp [restoreArgs, moveArgs, pairOrder, children, extra] <;> rfl

/-- Once an ordinary callback returns its child formals, the generated split
    restores the caller's root and operands on that same outcome. Both aliases
    of the cut carry the same word. Private callback locals may follow them. -/
theorem returns (p : Checked) (policy : RunPolicy) (d callback : CheckedProc)
    (binding : Binding wrapperCode d.code.toList) (pc : Nat) (status : Bool)
    (terminal : callback.code[pc]? = some (.ret status)) (cap : Nat) (cells changed : Array Value)
    (cut size : UInt64) (initial final : Extras) (tail : Slots) (mem : Memory)
    (stack : List Continuation) (fuel : Nat) :
    let s := staged cap cells cut initial (some (.word size)) (some (.word (size-cut))) (some (.word 0))
    let k := Continuation.mk ⟨d,4,moveArgs s wrapOrder⟩ wrapOrder [] 5 6
    let out := children cap changed 0 cut cut (size-cut) final ++ tail
    exec p policy (fuel+2) ⟨callback,pc,out⟩ (k::stack) mem =
      MachineWorker.afterReturn p policy fuel stack status
        (staged cap changed cut final (some (.word size)) (some (.word (size-cut))) (some (.word 0))) mem := by
  dsimp only
  have body := Array.toList_inj.mp binding.exactBody
  cases status <;> cases stack <;> simp [exec, advance, terminal, body, wrapperCode, restoredSplit,
    MachineWorker.afterReturn, bind, pure, Except.bind, Except.pure]

/-- A reversed forward call restores the original ordering of the two child
    descriptors. The callback's returned backing and operands cross either exit. -/
theorem returnsForwarded (p : Checked) (policy : RunPolicy) (d callback : CheckedProc) (reversed : Bool)
    (binding : Binding (forwardCode reversed) d.code.toList) (pc : Nat) (status : Bool)
    (terminal : callback.code[pc]? = some (.ret status)) (cap : Nat) (cells changed : Array Value)
    (first count second length : UInt64) (initial final : Extras) (tail : Slots) (mem : Memory)
    (stack : List Continuation) (fuel : Nat) :
    let s := children cap cells first count second length initial
    let indices := pairOrder reversed
    let k := Continuation.mk ⟨d,0,moveArgs s indices⟩ indices [] 1 2
    let out := if reversed then children cap changed second length first count final
      else children cap changed first count second length final
    exec p policy (fuel+2) ⟨callback,pc,out ++ tail⟩ (k::stack) mem =
      MachineWorker.afterReturn p policy fuel stack status (children cap changed first count second length final) mem := by
  dsimp only
  have body := Array.toList_inj.mp binding.exactBody
  cases status <;> cases stack <;> simp [exec, advance, terminal, body, forwardCode, restoredForward,
    MachineWorker.afterReturn, bind, pure, Except.bind, Except.pure]

private theorem child_cut_slots (cap : Nat) (cells : Array Value) (first leftCut rightCut length : UInt64)
    (a : Extras) (tail : Slots) :
    let out := children cap cells first leftCut rightCut length a ++ tail
    out[2]? = some (some (.word leftCut)) ∧ out[3]? = some (some (.word rightCut)) := by
  dsimp only
  constructor
  · rw [Array.getElem?_append_left (by simp [children] <;> omega)]
    unfold children
    rw [Array.getElem?_append_left (by change 2 < 5; decide)] <;> rfl
  · rw [Array.getElem?_append_left (by simp [children] <;> omega)]
    unfold children
    rw [Array.getElem?_append_left (by change 3 < 5; decide)] <;> rfl

/-- The wrapper lends the same cut to the child's left count and right start. The checked
    repeated-word certificates preserve both positions at every finite reference visit. -/
theorem cut_retained (p : Checked) (policy : RunPolicy) (callback : CheckedProc)
    (found : p.procs.find? (·.decl.name == callback.decl.name) = some callback)
    (accepted : ScalarInputs.preserves p callback 2 = true ∧ ScalarInputs.preserves p callback 3 = true)
    (cap : Nat) (cells : Array Value) (cut size : UInt64) (initial : Extras) (pc : Nat) (out : Slots)
    (path : History p policy callback (entrySlots callback (children cap cells 0 cut cut (size-cut) initial)) pc out) :
    out[2]? = some (some (.word cut)) ∧ out[3]? = some (some (.word cut)) := by
  let inputs := children cap cells 0 cut cut (size-cut) initial
  obtain ⟨tail, slots⟩ : ∃ tail : Slots, entrySlots callback inputs = inputs ++ tail := ⟨_, rfl⟩
  rw [slots] at path
  obtain ⟨left,right⟩ := child_cut_slots cap cells 0 cut cut (size-cut) initial tail
  exact ⟨(ScalarInputs.preserves_slot found accepted.1 path).trans left,
         (ScalarInputs.preserves_slot found accepted.2 path).trans right⟩

/-- Restore the caller on an actual callback return. Its two returned cut words may be named
    independently because the reached history and the scalar certificates determine them. -/
theorem returns_checked_cut (p : Checked) (policy : RunPolicy) (d callback : CheckedProc)
    (binding : Binding wrapperCode d.code.toList) (pc : Nat) (status : Bool)
    (terminal : callback.code[pc]? = some (.ret status)) (cap : Nat) (cells changed : Array Value)
    (cut size leftCut rightCut : UInt64) (initial final : Extras) (tail : Slots) (mem : Memory)
    (stack : List Continuation) (fuel : Nat)
    (found : p.procs.find? (·.decl.name == callback.decl.name) = some callback)
    (accepted : ScalarInputs.preserves p callback 2 = true ∧ ScalarInputs.preserves p callback 3 = true)
    (path : History p policy callback (entrySlots callback (children cap cells 0 cut cut (size-cut) initial)) pc
      (children cap changed 0 leftCut rightCut (size-cut) final ++ tail)) :
    let s := staged cap cells cut initial (some (.word size)) (some (.word (size-cut))) (some (.word 0))
    let k := Continuation.mk ⟨d,4,moveArgs s wrapOrder⟩ wrapOrder [] 5 6
    let out := children cap changed 0 leftCut rightCut (size-cut) final ++ tail
    exec p policy (fuel+2) ⟨callback,pc,out⟩ (k::stack) mem =
      MachineWorker.afterReturn p policy fuel stack status
        (staged cap changed cut final (some (.word size)) (some (.word (size-cut))) (some (.word 0))) mem := by
  obtain ⟨oldLeft,oldRight⟩ := cut_retained p policy callback found accepted cap cells cut size initial pc _ path
  obtain ⟨newLeft,newRight⟩ := child_cut_slots cap changed 0 leftCut rightCut (size-cut) final tail
  have left : leftCut = cut := by simpa using newLeft.symm.trans oldLeft
  have right : rightCut = cut := by simpa using newRight.symm.trans oldRight
  subst leftCut
  subst rightCut
  exact returns p policy d callback binding pc status terminal cap cells changed cut size initial final tail mem stack fuel

end TypedSplit.SplitWrapper
