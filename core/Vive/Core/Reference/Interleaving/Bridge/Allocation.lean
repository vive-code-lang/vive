-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Bridge.Arms

/-! The scheduler's allocation preflight agrees with the serial
    allocator in a fresh bank under default options. An initial
    literal assignment preserves the epoch of the following issue.
    Called frames start with fresh private banks. -/
namespace Vive.Core.Reference.Interleaving.Bridge.Allocation

def basic (d : Proc) : Instr → Bool
  | .step (.bank ..) .. | .step (.protocol ..) .. | .step .joinStart .. | .step .choice .. => false
  | ins => (Scheduler.allocation? d ins).isNone

def allowed (d : Proc) : Instr → Bool
  | .step .joinStart .. | .step .choice .. => true
  | ins => basic d ins

def exposed (d : Proc) (i : Instr) := allowed d i || (Scheduler.allocation? d i).isSome

def issue (q : CheckedProc) (pc : Nat) :=
  match Scheduler.allocation? q.decl q.code[pc]! with
  | some (i,_,true) => some i
  | _ => none

def prelude (q : CheckedProc) : Instr → Option Nat
  | .step (.set _ (.lit _)) y _ => if y < q.code.size then issue q y else none
  | _ => none

def needed (q : CheckedProc) (pc : Nat) := (issue q pc).orElse fun _ => prelude q q.code[pc]!

def Beginning (q : CheckedProc) :=
  0 < q.code.size ∧ (needed q 0).all (fun i => i < q.decl.args.length+q.decl.locals.length)
instance (q) : Decidable (Beginning q) := by unfold Beginning; infer_instance

def Clear (q : CheckedProc) (pc : Nat) := pc < q.code.size ∧ needed q pc = none
instance (q pc) : Decidable (Clear q pc) := by unfold Clear; infer_instance

def Entry (q : CheckedProc) (count : Nat) :=
  0 < q.code.size ∧ (needed q 0).all (fun i => count ≤ i && i < count+q.decl.locals.length)
instance (q count) : Decidable (Entry q count) := by unfold Entry; infer_instance

def Resolved (p : Checked) (name : String) (count : Nat) :=
  (p.findProc? name).any fun q => decide (Entry q count)

def permit (p : Checked) (q : CheckedProc) : Instr → Bool
  | .jump j => decide (Clear q j)
  | .step (.call name _ ids _) y n => decide (Clear q y ∧ Clear q n) && Resolved p name ids.length
  | .step _ y n => decide (Clear q y ∧ Clear q n)
  | _ => true

def shape (p : Checked) := p.procs.all fun q => q.code.all fun i => exposed q.decl i && (permit p q i || (prelude q i).isSome)

def Profile (p : Checked) (q : CheckedProc) := shape p ∧ Beginning q
instance (p q) : Decidable (Profile p q) := by unfold Profile; infer_instance

end Vive.Core.Reference.Interleaving.Bridge.Allocation
