-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Compaction.Worker.Instruction

/-! Execute whole C workers over typed storage. Calls pass addresses
of the two parameter objects, including the caller's destination.
A budget counts labels across the caller and the called worker. -/
namespace Vive.C.Compaction

structure Receipt where
  base : Nat
  cap : Nat
  deriving DecidableEq, Repr

inductive Transition (α : Type) where
  | go (dst : String) (s : State α) (freed : List Receipt)
  | call (name : String) (args : Operands) (yes no : String)
  | ret (ok : Bool)

def Operation.step (op : Operation) (s : State α) (yes no : String) : Option (Transition α) := do
  match op with
  | .copy dst src => return .go yes (s.write dst (← s src)) []
  | .borrow dst src => return .go yes (s.write dst (.reference src)) []
  | .measure dst src =>
    let c ← s.loadCursor src
    return .go yes (s.write dst (.word c.count.toUInt64)) []
  | .slice dst src start count _ =>
    let c ← s.loadCursor src
    let i ← position s start
    let n ← position s count
    let some v := c.view i n | return .go no s []
    return .go yes (s.write dst (.view v)) []
  | .zero p =>
    let .word n ← s p | none
    return .go (if n = 0 then yes else no) s []
  | .release p =>
    let .buffer b ← s p | none
    if b.len = 0 then return .go yes (s.write p (.buffer .empty)) [⟨b.base,b.cap⟩]
    return .go no s []

def Worker.step (w : Worker) (pc : String) (s : State α) : Option (Transition α) := do
  match ← w.fetch pc with
  | .transfer b =>
    let (dst,t) ← b.apply s
    return .go dst t []
  | .test op yes no => op.step s yes no
  | .invoke fn args y z => return .call fn args y z
  | .jump dst => return .go dst s []
  | .ret b => return .ret b

structure Exit (α : Type) where
  ok : Bool
  state : State α
  steps : Nat
  freed : List Receipt

def Exit.after (n : Nat) (fs : List Receipt) (r : Exit α) :=
  {r with steps := r.steps+n, freed := fs++r.freed}

abbrev Lookup := String → Option Worker

def Worker.run (w : Worker) (lookup : Lookup) : Nat → String → State α → Option (Exit α)
  | 0,_,_ => none
  | n+1,pc,s => do
    match ← w.step pc s with
    | .ret ok => return ⟨ok,s,1,[]⟩
    | .go dst next freed => (w.run lookup n dst next).map (Exit.after 1 freed)
    | .call fn args yes no =>
      let child ← lookup fn
      let formals ← child.formals
      let initial := args.copy formals s (fun _ => none)
      let out ← child.run lookup n child.entry initial
      let next := formals.copy args out.state s
      let dst := if out.ok then yes else no
      (w.run lookup (n-out.steps) dst next).map (Exit.after (out.steps+1) out.freed)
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
