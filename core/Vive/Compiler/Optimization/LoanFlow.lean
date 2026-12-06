-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.LoanValues
import Vive.Compiler.Optimization.StorageFlow

namespace Vive.Compiler.Optimization.Loans
open Core Reference Borrows

local instance : BEq Fact := instBEqOfDecidableEq

private def record (size : Nat) (before : Facts) (d i : Nat) (path : PlacePath) (indirect : Bool) : Option Fact :=
  let loc := resolve before i path
  if d < size && d != loc.base then some ⟨d,indirect,loc⟩ else none

private theorem recorded (prior : Holds fs s) (read : readPlace s i path = .ok v)
    (hit : record s.size fs d i path indirect = some x) :
    Snapshot (s.set! d (some (if indirect then .reference v else v))) x.slot x.loc x.indirect := by
  unfold record at hit
  dsimp only at hit
  split at hit <;> try contradiction
  rename_i target
  simp only [Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at target
  cases hit
  refine ⟨v,liveAt_set_self target.1 _,?_⟩
  have found := (resolved prior).trans read
  simpa only [value,readPlace,readRoot,liveAt_set_other target.2] using found

private def capture (project : Nat → Nat → Bool) (size : Nat) (before : Facts) (op : Op) :=
  match op with
  | .borrow d i path => record size before d i path true
  | .scalar d (.project i path) =>
    if path.indirect && project i d then record size before d i path false else none
  | _ => none

private def tracker (project : Nat → Nat → Bool) : Flow.Tracker Fact where
  meaning := fun p s => Snapshot s p.slot p.loc p.indirect
  keep := fun f p => f p.slot && f p.loc.base
  same := by
    intro f p s t both test prior
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp both
    simpa only [Snapshot,value,liveAt,readPlace,readRoot,test _ x,test _ y] using prior
  capture := fun n fs op _ => (capture project n fs op).toList
  captured := by
    intro policy s m op out fs x raw prior candidate
    have candidate := Option.mem_toList.mp candidate
    unfold capture at candidate
    split at candidate <;> try contradiction
    · obtain ⟨v,read,hit⟩ := Result.bind_ok raw
      cases hit
      exact recorded prior read candidate
    · split at candidate <;> try contradiction
      obtain ⟨_,result,hit⟩ := Result.bind_ok raw
      obtain ⟨v,read,ok⟩ := Result.bind_ok result
      cases ok
      cases hit
      exact recorded prior read candidate
  passive := by
    intro _ _ _ _ other
    unfold capture
    split <;> first | rfl | contradiction

/-- Only collect value snapshots when their slot is borrowed directly.
    Build the set on the first projection from a shared input. -/
@[noinline] private def borrowed (q : CheckedProc) : Thunk (Std.HashSet Nat) :=
  Thunk.mk fun _ => q.code.foldl (fun (homes : Std.HashSet Nat) ins =>
    match ins with
    | .step (.borrow _ i ⟨false,_⟩) .. => homes.insert i
    | _ => homes) {}

private def track (q : CheckedProc) : Flow.Tracker Fact :=
  let args := q.decl.args.toArray
  let homes := borrowed q
  tracker fun i d => args[i]?.any Slot.sharedReferenceInput && homes.get.contains d

def infer (plan : Thunk CallFrame.Plan) (q : CheckedProc) := (track q).infer plan q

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
  (track q).onVisit path arity

end Vive.Compiler.Optimization.Loans
