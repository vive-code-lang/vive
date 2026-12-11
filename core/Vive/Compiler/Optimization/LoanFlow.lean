-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.LoanValues
import Vive.Compiler.Optimization.StorageFlow

namespace Vive.Compiler.Optimization.Loans
open Core Reference Borrows

local instance : BEq Fact := instBEqOfDecidableEq

private def record (size d : Nat) (loc : Location) (indirect : Bool) : Option Fact :=
  if d < size && d != loc.base then some ⟨d,indirect,loc⟩ else none

private theorem recorded (read : value s loc = .ok v) (hit : record s.size d loc indirect = some x) :
    Snapshot (s.set! d (some (if indirect then .reference v else v))) x.slot x.loc x.indirect := by
  unfold record at hit
  split at hit <;> try contradiction
  rename_i target
  simp only [Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at target
  cases hit
  refine ⟨v,liveAt_set_self target.1 _,?_⟩
  simpa only [value,readPlace,readRoot,liveAt_set_other target.2] using read

private def capture (project : Nat → Nat → Bool) (size : Nat) (before : Facts) (op : Op) :=
  match op with
  | .borrow d i path => record size d (resolve before i path) true
  | .set d (.reg i) =>
    match get before i false with
    | some loc => record size d loc false
    | none => none
  | .scalar d (.project i path) =>
    if project i d then record size d (resolve before i path) false else none
  | .scalar d (.copy i) =>
    if project i d then record size d ⟨i,{}⟩ false else none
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
      exact recorded ((resolved prior).trans read) candidate
    · split at candidate <;> try contradiction
      rename_i loc found
      obtain ⟨v,slot,read⟩ := find prior found
      simp only [Bool.false_eq_true,↓reduceIte] at slot
      simp only [runOp,readArg,slot,bind,Except.bind,pure,Except.pure] at raw
      cases v <;> cases raw
      exact recorded read candidate
    all_goals
      split at candidate <;> try contradiction
      obtain ⟨_,result,hit⟩ := Result.bind_ok raw
      obtain ⟨v,read,ok⟩ := Result.bind_ok result
      cases ok
      cases hit
      apply recorded (hit := candidate)
    · exact (resolved prior).trans read
    · simpa only [value,direct] using read
  passive := by
    intro _ _ _ _ other
    unfold capture
    split <;> first | rfl | contradiction

/-- In addition to word snapshots, keep aggregate snapshots where a
    direct borrow may refer back to the original field. -/
@[noinline] private def borrowed (q : CheckedProc) : Thunk (Std.HashSet Nat) :=
  Thunk.mk fun _ => q.code.foldl (fun (homes : Std.HashSet Nat) ins =>
    match ins with
    | .step (.borrow _ i ⟨false,_⟩) .. => homes.insert i
    | _ => homes) {}

private def track (q : CheckedProc) : Flow.Tracker Fact :=
  let args := q.decl.args.toArray
  let homes := borrowed q
  let slots := q.decl.slots.toArray
  tracker fun i d =>
    (slots[d]?.any (·.ty == .word) && (args[i]?.any Slot.sharedReferenceInput || q.graph.fixedInputs[i]?.getD false))
      || homes.get.contains d

def infer (plan : Thunk CallFrame.Plan) (q : CheckedProc) := (track q).infer plan q

abbrev Table := Thunk (Option (Array (Option Facts)))

def table (plan : Thunk CallFrame.Plan) (q : CheckedProc) : Table := Thunk.mk fun _ => infer plan q

def atPC (t : Table) (pc : Nat) := Thunk.mk fun _ => Flow.row t.get pc

private def sourceHome? (fs : Facts) (loc : Location) : Option Nat :=
  if loc.path = {} then some loc.base else
    (fs.find? fun f => decide (f.indirect = false ∧ f.loc = loc)).map Fact.slot

private theorem sourceHome_read (known : Holds fs s) (hit : sourceHome? fs loc = some i) :
    liveAt s i = value s loc := by
  unfold sourceHome? at hit
  split at hit
  · rename_i path
    cases hit
    rw [value,path,direct]
  · obtain ⟨f,found,rfl⟩ := Option.map_eq_some.mp hit
    have member := List.find?_some found
    have same : f.indirect = false ∧ f.loc = loc := of_decide_eq_true member
    obtain ⟨v,slot,read⟩ := known f (List.mem_of_find?_eq_some found)
    simp only [same.1,Bool.false_eq_true,↓reduceIte] at slot
    rw [same.2] at read
    exact slot.trans read.symm

/-- A field held in another slot participates in the word copy facts. -/
def toCopy (fs : Thunk Facts) (op : Op) : Op :=
  match op with
  | .scalar d (.project i path) =>
    match sourceHome? fs.get (resolve fs.get i path) with
    | some slot => .scalar d (.copy slot)
    | none => op
  | _ => op

theorem toCopy_eq (known : Holds fs.get s) : runOp policy s mem (toCopy fs op) = runOp policy s mem op := by
  unfold toCopy
  split <;> try rfl
  rename_i d i path
  split <;> try rfl
  rename_i slot hit
  have base := (sourceHome_read known hit).trans (resolved known)
  simp only [runOp,scalarResult,base]

def aliases (plan : Thunk CallFrame.Plan) (q : CheckedProc) (pc : Nat) := Flow.row (infer plan q) pc

theorem onVisit (path : Analysis.Visit (CallFrame.SizedStep plan.get q policy) start pc slots)
    (arity : start.size = q.decl.slots.length) : Holds (aliases plan q pc) slots :=
  (track q).onVisit path arity

end Vive.Compiler.Optimization.Loans
