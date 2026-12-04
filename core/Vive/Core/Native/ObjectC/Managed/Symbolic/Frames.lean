-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Managed.Symbolic.Slots

namespace Vive.Core.Native.ObjectC.Managed.Symbolic
open Reference
open C.Objects.Managed.Symbolic (Env Above)

structure Frame where
  proc : CheckedProc
  pc : Nat
  values : Template

structure Caller where
  old : Frame
  args : List Nat
  yes : Nat
  no : Nat

def frame (e : Env) (f : Frame) : Machine.Frame := ⟨f.proc,f.pc,slots e f.values⟩

def caller (e : Env) (k : Caller) : Machine.Continuation :=
  ⟨{frame e k.old with slots := moveArgs (slots e k.old.values) k.args},k.args,[],k.yes,k.no⟩

def enter (proc : CheckedProc) (s : Template) : Option Frame :=
  if proc.decl.locals.all (·.byteSource.isNone) then some ⟨proc,0,s.enter proc.decl.locals.length⟩ else none

theorem entered (h : enter proc s = some f) : frame e f = Machine.frame proc (slots e s) := by
  unfold enter at h
  split at h <;> try contradiction
  rename_i vacant
  cases h
  unfold frame Machine.frame
  congr 1
  exact (world e).enter _ ⟨rfl,vacant⟩

abbrev Final := Bool × Template × Memory

inductive State where
  | current (f : Frame) (ks : List Caller) (m : Memory)
  | done (result : Final)

def make (e : Env) : State → Machine.Next
  | .current f ks m => .next (frame e f) (ks.map (caller e)) m
  | .done (ok,vs,m) => .stop (.returned ok (slots e vs)) m

def jump (f : Frame) (ks : List Caller) (m : Memory) (dst : Nat) : State :=
  .current {f with pc:=dst} ks m

theorem jumped (site : f.proc.code[f.pc]? = some (.jump dst)) :
    Machine.advance p cfg (frame e f) (ks.map (caller e)) m = .ok (make e (jump f ks m dst)) := by
  simp [Machine.advance,frame,site,make,jump,pure,Except.pure]

def ret (f : Frame) (ks : List Caller) (m : Memory) (ok : Bool) : State :=
  match ks with
  | [] => .done (ok,f.values,m)
  | k::rest =>
    .current {k.old with pc := if ok then k.yes else k.no,values := k.old.values.restore k.args f.values} rest m

theorem restored (s out : Template) (args : List Nat) :
    slots e (s.restore args out) = restoreArgs (moveArgs (slots e s) args) args (slots e out) :=
  (world e).restore_slots s out args (fun _ _ => rfl)

theorem returned (site : f.proc.code[f.pc]? = some (.ret ok)) :
    Machine.advance p cfg (frame e f) (ks.map (caller e)) m = .ok (make e (ret f ks m ok)) := by
  cases ks <;> simp [Machine.advance,frame,site,make,ret,caller,restored,restoreParents,pure,Except.pure]

def call (p : Checked) (f : Frame) (ks : List Caller) (m : Memory) (name : String) (args : List Nat) (yes no : Nat) :
    Option State := do
  let q ← p.findProc? name
  guard q.decl.nativeLeaf.isNone
  let next ← enter q (f.values.gather args)
  return .current next (⟨f,args,yes,no⟩::ks) m

private theorem prepared (s : Template) (args : List Nat) :
    prepareCall (slots e s) args [] = .ok (some (slots e (s.gather args),[])) := by
  have h := (world e).args s args
  change slots e (s.gather args) = _ at h
  rw [h]
  rfl

theorem called (site : f.proc.code[f.pc]? = some (.step (.call name tys args []) yes no))
    (h : call p f ks m name args yes no = some next) :
    Machine.advance p cfg (frame e f) (ks.map (caller e)) m = .ok (make e next) := by
  obtain ⟨q,lookup,rest⟩ := Option.bind_eq_some.mp h
  obtain ⟨_,ordinary,rest⟩ := Option.bind_eq_some.mp rest
  obtain ⟨entry,admit_,eqn⟩ := Option.bind_eq_some.mp rest
  cases eqn
  have local_ : q.decl.nativeLeaf = none := by simpa [guard] using ordinary
  have found : Machine.findProc p name = .ok q := by rw [Machine.findProc,lookup]
  have body := entered (e:=e) admit_
  simp only [make,body]
  simp [Machine.advance,frame,site,prepared,found,local_,caller,bind,Except.bind,pure,Except.pure]

end Vive.Core.Native.ObjectC.Managed.Symbolic
