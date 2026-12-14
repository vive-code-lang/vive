-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Cached.Model.Reads
import ViveProofs.Libraries.Resident.Shared
import Vive.Core.Reference.Provider.Execution

namespace ViveProofs.Libraries.Resident.Cached

open Vive.Core Reference Library IndexedSort

namespace Project

/-- A suppressed refusal edge is valid for a method whose selected
    instructions contain no returning refusal. -/
def refuses (q : CheckedProc) := q.code.toList.any (fun ins => ins matches .ret false)

theorem refusal (ran : Returns p pol n (Machine.frame q args) m false out t) : refuses q := by
  let oracle : Provider.Oracle Unit := fun _ _ _ _ _ _ => False
  have supply : Provider.Supplies p oracle (fun _ _ _ _ => True) := fun _ _ _ _ _ _ _ _ _ _ _ => True.intro
  have run_ := Provider.Execution.of_exec (oracle:=oracle) (host:=()) ran.choose_spec.1
  obtain ⟨pc,_,ret⟩ := run_.history supply
  apply List.any_eq_true.mpr
  refine ⟨.ret false,?_,rfl⟩
  exact List.mem_of_getElem? (show q.code.toList[pc]? = some (.ret false) by simpa using ret)

def code (method_ : String) (fail_ : Nat) : List Instr :=
  [.step (.set 6 (.lit 0)) 1 1,
   .step (.cmp .lt (.reg 6) (.reg 3)) 2 15,
   .step (.borrowCell 7 0 (.reg 6)) 5 3,
   .step (.set 4 (.lit 0)) 4 4,
   .ret true,
   .step (.call method_ [] [1, 7, 8] []) 9 fail_,
   .step (.set 4 (.lit 0)) 7 7,
   .step (.drop 7) 8 8,
   .ret true,
   .step (.drop 7) 10 10,
   .step (.pack 9 []) 11 11,
   .step (.pack 5 [8, 9]) 12 12,
   .step (.put 2 5) 13 17,
   .step (.bin .add 6 (.reg 6) (.lit 1)) 14 14,
   .jump 1,
   .step (.set 4 (.lit 1)) 16 16,
   .ret true,
   .ret false]

structure Layout (p : Checked) (q : CheckedProc) where
  method_ : Target p
  fail_ : Nat
  returns : refuses method_.proc → fail_ = 6
  body : Body q (code method_.name fail_) 4

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let t ← target p q 5
  let some (.step _ _ fail_) := (q.code[5]? : Option Instr) | none
  if ok : refuses t.proc → fail_ = 6 then
    return ⟨t,fail_,ok,(← body? q (code t.name fail_) 4).down⟩
  none

def call (policy x : Value) (key : Option Value) := #[ref policy,ref x,key]

def Instance (p : Checked) (q : CheckedProc) (pol : RunPolicy) (w : Window) (spec : KeySpec) :=
  ∀ i, i < w.n → ∀ m, ∃ fuel key after,
    let x := w.read w.initial i
    Returns p pol fuel (Machine.frame q (call w.policy x none)) m key.isSome (call w.policy x key) after ∧ spec x m key after

abbrev slot (w : Window) (xs : Storage) : Option Value := some (.buffer w.n xs)

def flag (v : Option Bool) := v.map (fun ok => Value.word (if ok then 1 else 0))

def args (w : Window) (xs : Storage) (complete : Option Bool) :=
  #[w.slice w.initial,w.policyRef,slot w xs,reg w.n,flag complete,none]

def base (w : Window) (xs : Storage) (s : Bank) :=
  let view := (((s.set 0 (w.slice w.initial)).set 1 w.policyRef).set 2 (slot w xs)).set 3 (reg w.n)
  (((view.set 4 none).set 5 none).set 7 none).set 8 none

def state (w : Window) (xs : Storage) (s : Bank) := (base w xs s).set 6 (reg xs.size)

def result (w : Window) (spec : KeySpec) (xs : Storage) (m : Memory) : Post := fun ok fields after =>
  ∃ r ys, ok = true ∧ fields = args w ys (some r) ∧ Reads w spec xs m r ys after

abbrev PC (p : Checked) (pol : RunPolicy) (q : CheckedProc) := At p pol q 10

theorem insert (site : q.code[pc]? = some (.step (.put dst item) y z))
    (source : liveAt (packed n s) dst = .ok (.buffer cap xs)) (value : liveAt (packed n s) item = .ok v)
    (room : xs.size < cap)
    (next : At p pol q n y m ((Bank.set s item none).set dst (some (.buffer cap (xs.push v)))) P) :
    At p pol q n pc m s P := by
  refine At.advance site (ok := true) ?_ next
  simp [runOp,source,readBuffer,value,show ¬xs.size ≥ cap by omega,bind,pure,Except.bind,Except.pure,packed_set,
    -Array.set!_eq_setIfInBounds]

end Project

end ViveProofs.Libraries.Resident.Cached
