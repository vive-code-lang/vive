-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Compaction.Worker.Instruction

/-! Execute whole C workers over typed storage. Calls pass addresses
with writeback for mutable parameters and separate slots for by-value inputs.
A budget counts labels across the caller and the called worker. -/
namespace Vive.C.Compaction

structure Receipt where
  base : Nat
  cap : Nat
  deriving DecidableEq, Repr

inductive Effect (α : Type) where
  | release (receipt : Receipt)
  | destroy (name : String) (value : α)
  | destroyBuffer (name : String) (storage : Buffer α)

inductive Transition (α : Type) where
  | go (dst : String) (s : State α) (effects : List (Effect α))
  | call (name : String) (args : Passing) (yes no : String)
  | ret (ok : Bool)

def wordValue (s : State α) : Scalar.Expr → Option UInt64
  | .load (.outer p) => do
    let .word x ← s p | none
    return x
  | .literal .u64 v => if 0 ≤ v ∧ v < 2^64 then some v.toNat.toUInt64 else none
  | _ => none

def arithmetic (op : Scalar.Binary) (x y : UInt64) : Option UInt64 :=
  match op with | .add => some (x+y) | .sub => some (x-y) | _ => none

def compare (op : Scalar.Binary) (x y : UInt64) : Option Bool :=
  match op with | .lt => some (decide (x<y)) | .le => some (decide (x≤y)) | .eq => some (x==y) | _ => none

def Operation.step (op : Operation) (s : State α) (yes no : String) : Option (Transition α) := do
  match op with
  | .copy dst src => return .go yes (s.write dst (← s src)) []
  | .borrow dst src => return .go yes (s.write dst (.reference src)) []
  | .measure dst src =>
    let c ← s.loadCursor src
    return .go yes (s.write dst (.word c.count.toUInt64)) []
  | .whole dst src _ =>
    let c ← s.loadCursor src
    return .go yes (s.write dst (.view (← c.view 0 c.count))) []
  | .zero p =>
    let .word n ← s p | none
    return .go (if n = 0 then yes else no) s []
  | .release p =>
    let .buffer b ← s p | none
    if b.len = 0 then return .go yes (s.write p (.buffer .empty)) [.release ⟨b.base,b.cap⟩]
    return .go no s []
  | .len dst src =>
    let .buffer b ← s src | none
    return .go yes (s.write dst (.word b.len.toUInt64)) []
  | .binary dst op a b =>
    let value ← arithmetic op (← wordValue s a) (← wordValue s b)
    return .go yes (s.write dst (.word value)) []
  | .compare op a b =>
    let ok ← Compaction.compare op (← wordValue s a) (← wordValue s b)
    return .go (if ok then yes else no) s []
  | .swap op =>
    let .buffer buf ← s op.object | none
    let .word i ← s op.left | none
    let .word j ← s op.right | none
    if i.toNat < buf.len ∧ j.toNat < buf.len then
      let x ← buf.data i.toNat
      let y ← buf.data j.toNat
      return .go yes (s.write op.object (.buffer (Rearrange.swapped buf i.toNat j.toNat x y))) []
    return .go no s []
  | .destroy fn src =>
    let event : Effect α ← match ← s src with
      | .item x => some (.destroy fn x)
      | .buffer b => some (.destroyBuffer fn b)
      | _ => none
    return .go yes (fun p => if p = src then none else s p) [event]

def Worker.step (w : Worker) (pc : String) (s : State α) : Option (Transition α) := do
  match ← w.fetch pc with
  | .transfer b =>
    let (dst,t) ← b.apply s
    return .go dst t []
  | .test op yes no => op.step s yes no
  | .invoke fn args y z => return .call fn (.pair args) y z
  | .apply_ fn args y z => return .call fn (.list args) y z
  | .jump dst => return .go dst s []
  | .ret b => return .ret b

structure Exit (α : Type) where
  ok : Bool
  state : State α
  steps : Nat
  effects : List (Effect α)

def Exit.freed (r : Exit α) : List Receipt :=
  r.effects.filterMap fun | .release x => some x | _ => none

def Exit.after (n : Nat) (fs : List (Effect α)) (r : Exit α) :=
  {r with steps := r.steps+n, effects := fs++r.effects}

abbrev Lookup := String → Option Worker

def Worker.run (w : Worker) (lookup : Lookup) : Nat → String → State α → Option (Exit α)
  | 0,_,_ => none
  | n+1,pc,s => do
    match ← w.step pc s with
    | .ret ok => return ⟨ok,s,1,[]⟩
    | .go dst next effects => (w.run lookup n dst next).map (Exit.after 1 effects)
    | .call fn args yes no =>
      let child ← lookup fn
      let frame ← args.bind child.params s
      let out ← child.run lookup n child.entry frame.entry
      let next := frame.resume out.state
      let dst := if out.ok then yes else no
      (w.run lookup (n-out.steps) dst next).map (Exit.after (out.steps+1) out.effects)
termination_by n _ _ => n
decreasing_by all_goals simp_wf <;> omega

def Worker.exec (w : Worker) (n : Nat) (pc : String) (s : State α) : Option (Bool × State α) :=
  (w.run (fun _ => none) n pc s).map fun r => (r.ok,r.state)

theorem Worker.transfer {w : Worker} (hit : w.fetch pc = some (.transfer b))
    (step : b.apply s = some (dst,t)) : w.exec (fuel+1) pc s = w.exec fuel dst t := by
  unfold exec
  rw [run]
  simp [Worker.step,hit,step,Option.map_map,Function.comp_def,Exit.after]

theorem Worker.returned {w : Worker} (hit : w.fetch pc = some (.ret ok)) :
    w.exec (fuel+1) pc s = some (ok,s) := by
  unfold exec
  rw [run]
  simp [Worker.step,hit]

end Vive.C.Compaction
