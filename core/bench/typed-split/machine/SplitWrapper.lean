import ExchangeMachine

namespace TypedSplit.SplitWrapper
open Vive.Values Vive.Values.Reference Vive.Values.Reference.Machine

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

private theorem entered (d : CheckedProc) (locals : d.decl.locals.length = 3) (cap cells cut a) :
    frame d (inputs cap cells cut a) = ⟨d,0,staged cap cells cut a none none none⟩ := by
  unfold frame entrySlots
  rw [locals]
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
    (binding : Binding wrapperCode d.code.toList) (locals : d.decl.locals.length = 3)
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
    (binding : Binding wrapperCode d.code.toList) (locals : d.decl.locals.length = 3)
    (linked : findProc p binding.target.name = .ok callee) (ordinary : callee.decl.foreignSymbol.isSome = false)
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
    (binding : Binding (forwardCode reversed) d.code.toList) (locals : d.decl.locals.length = 0)
    (linked : findProc p binding.target.name = .ok callee) (ordinary : callee.decl.foreignSymbol.isSome = false)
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
    unfold frame entrySlots
    rw [locals]
    rfl
  rw [entry]
  cases reversed <;> simp [exec, advance, body, forwardCode, pairOrder, prepare_empty, linked,
    ordinary, children, extra, bind, pure, Except.bind, Except.pure]

end TypedSplit.SplitWrapper
