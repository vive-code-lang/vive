-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.LoanValues
import Vive.Compiler.Optimization.StorageFlow

namespace Vive.Compiler.Optimization.Loans
open Core Reference Borrows

local instance : BEq Location := instBEqOfDecidableEq

private def capture (size : Nat) (before : Facts) (op : Op) (_ : Bool) :=
  match op with
  | .borrow d i path =>
    let loc := resolve before i path
    if d < size && d != loc.base then some (d,loc) else none
  | _ => none

private def tracker : Flow.Tracker (Nat × Location) where
  meaning := fun (i,loc) s => Snapshot s i loc
  keep := fun f (i,loc) => f i && f loc.base
  same := by
    rintro f ⟨i,loc⟩ s t both test prior
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp both
    simpa only [Snapshot,value,liveAt,readPlace,readRoot,test _ x,test _ y] using prior
  capture := fun n fs op ok => (capture n fs op ok).toList
  captured := by
    intro policy s m op out fs x raw prior candidate
    have candidate := Option.mem_toList.mp candidate
    unfold capture at candidate
    split at candidate <;> try contradiction
    rename_i d i path
    dsimp only at candidate
    split at candidate <;> try contradiction
    rename_i target
    simp only [Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at target
    cases candidate
    obtain ⟨v,read,hit⟩ := Result.bind_ok raw
    cases hit
    have found := (resolved prior).trans read
    refine ⟨v,liveAt_set_self target.1 _,?_⟩
    simpa only [value,readPlace,readRoot,liveAt_set_other target.2] using found
  passive := by
    intro _ _ _ _ other
    unfold capture
    split <;> first | rfl | contradiction

def infer := tracker.infer

abbrev Table := Thunk (Option (Array (Option Facts)))

def table (plan : Thunk CallFrame.Plan) (q : CheckedProc) : Table := Thunk.mk fun _ => infer plan q

def atPC (t : Table) (pc : Nat) := Thunk.mk fun _ => Flow.row t.get pc

/-- Projecting an entire borrowed slot reads its base directly. The
result may then participate in any of the subsequent copy equations. -/
def toCopy (fs : Thunk Facts) (op : Op) : Op :=
  match op with
  | .scalar d (.project i path) =>
    let loc := resolve fs.get i path
    if loc.path = {} then .scalar d (.copy loc.base) else op
  | _ => op

theorem toCopy_eq (known : Holds fs.get s) : runOp policy s mem (toCopy fs op) = runOp policy s mem op := by
  unfold toCopy
  split <;> try rfl
  rename_i d i path
  dsimp only
  split <;> try rfl
  rename_i here
  have base := resolved (i := i) (path := path) known
  simp only [value,here,direct] at base
  simp only [runOp,scalarResult,base]

def aliases (plan : Thunk CallFrame.Plan) (q : CheckedProc) (pc : Nat) := Flow.row (infer plan q) pc

theorem onVisit (path : Analysis.Visit (CallFrame.SizedStep plan.get q policy) start pc slots)
    (arity : start.size = q.decl.slots.length) : Holds (aliases plan q pc) slots :=
  tracker.onVisit path arity

end Vive.Compiler.Optimization.Loans
