-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Visibility.Cleanup
import Vive.Core.Reference.Machine
import Vive.Core.Reference.FrameOccupancy.Ready.Operands
import Vive.Compiler.Correspondence.Homes
import Vive.Compiler.Optimization.LoanValues
import Vive.Compiler.Optimization.Cells

/-! One-step validation for ordinary primitive instructions and jumps.
The criterion is equality of the next PC, memory and visible slots. A
hidden source slot has no release effect on a later fault. -/

namespace Vive.Compiler.Optimization
open Core Reference Visibility

open Correspondence.Frame

structure Point where
  records : List Record
  shape : Thunk FrameOccupancy.Composition.Facts
  copies : Thunk Homes.Facts
  loans : Thunk Loans.Facts
  cells : Thunk Cells.Facts

structure Holds (facts : Point) (s : Slots) : Prop where
  typed : ∃ args, FrameOccupancy.Composition.Matches facts.records args facts.shape.get s
  words : Homes.Holds facts.copies.get s
  places : Loans.Holds facts.loans.get s
  cells : Cells.Holds facts.cells.get s

structure After where
  pc : Nat
  slots : Slots
  mem : Memory

def After.visible (m : Mask) (a : After) := {a with slots := erase m a.slots}

def ordinary : Instr → Bool
  | .step (.call ..) .. => false
  | .step .. | .jump _ => true
  | _ => false

def perform (op : Instr) (policy : RunPolicy) (s : Slots) (mem : Memory) : Result After :=
  match op with
  | .step i yes no => (runOp policy s mem i).map fun e => ⟨if e.ok then yes else no,e.slots,e.mem⟩
  | .jump dst => .ok ⟨dst,s,mem⟩
  | _ => .error "expected an ordinary step or jump"

theorem performed (site : f.proc.code[f.pc]? = some i) (action : ordinary i) :
    Machine.advance p policy f stack mem = (perform i policy f.slots mem).map fun e =>
      .next {f with pc := e.pc,slots := e.slots} stack e.mem := by
  cases i with
  | ret _ | fault => contradiction
  | jump _ => simp [Machine.advance,site,perform,pure,Except.pure,Except.map]
  | step op y n =>
    let advance := fun (raw : Result Effect) => do
      let e ← raw
      return Machine.Next.next {f with pc := if e.ok then y else n,slots := e.slots} stack e.mem
    have same : Machine.advance p policy f stack mem = advance (runOp policy f.slots mem op) := by
      simp only [Machine.advance,site]
      cases op <;> first | rfl | contradiction
    rw [same]
    dsimp only [perform]
    cases runOp policy f.slots mem op <;> rfl

/-- The two actions commute with the projection at a frame satisfying
the independently checked source facts. Both retain the cleanup invariant. -/
structure Local (m : Mask) (shape : Point) (before after : Instr) : Prop where
  left : ordinary before
  right : ordinary after
  step : ∀ {s mem policy}, Holds shape s → Clean m s →
    perform after policy (erase m s) mem = (perform before policy s mem).map (After.visible m)
  clean : ∀ {s mem policy post}, Holds shape s → Clean m s →
    perform before policy s mem = .ok post → Clean m post.slots

theorem Local.jump : Local m shape (.jump dst) (.jump dst) :=
  ⟨rfl,rfl,fun _ _ => rfl,fun _ clean h => by cases h; exact clean⟩

theorem Local.same (ord : ordinary (.step op y n)) (safe : exposed m op) :
    Local m shape (.step op y n) (.step op y n) := by
  refine ⟨ord,ord,?_,?_⟩
  · intro s mem policy _ _
    dsimp only [perform,erase]
    rw [primitive safe]
    cases runOp policy s mem op <;> rfl
  · intro s mem policy post _ clean ran
    dsimp only [perform] at ran
    cases h : runOp policy s mem op <;> rw [h] at ran
    · contradiction
    · cases ran
      exact clean.primitive safe h

/-- The removed write reads a live word at the original PC. Its target
is a private position whose value has no destructor. -/
theorem Local.omit (hidden : m d = false) (ready : FrameOccupancy.Composition.WordOperand shape.shape.get x) :
    Local m shape (.step (.set d x) y n) (.jump y) := by
  refine ⟨rfl,rfl,?_,?_⟩
  · rintro s mem policy ⟨⟨_,valid⟩,_,_,_⟩ clean
    obtain ⟨v,read⟩ := valid.word ready
    simp only [perform,runOp,read,bind,Except.bind,pure,Except.pure,Except.map,After.visible,erase_write hidden]
    rfl
  · rintro s mem policy post ⟨⟨_,valid⟩,_,_,_⟩ clean ran
    obtain ⟨v,read⟩ := valid.word ready
    simp only [perform,runOp,read,bind,Except.bind,pure,Except.pure,Except.map] at ran
    cases ran
    exact clean.write (by funext m; simp [release])

def checkLocal (mask : Mask) (shape : Point) (i j : Instr) : Option (PLift (Local mask shape i j)) :=
  match i, j with
  | .jump a,.jump b => if same : a = b then some ⟨by subst b; exact .jump⟩ else none
  | .step (.set d x) y n, .jump dst =>
    if valid : y = dst ∧ mask d = false ∧ FrameOccupancy.Composition.WordOperand shape.shape.get x then
      some ⟨by rw [← valid.1]; exact .omit valid.2.1 valid.2.2⟩
    else none
  | .step op y n, other =>
    if valid : ordinary (.step op y n) ∧ exposed mask op ∧ other = .step op y n then
      some ⟨by rw [valid.2.2]; exact .same valid.1 valid.2.1⟩
    else none
  | _,_ => none

end Vive.Compiler.Optimization
