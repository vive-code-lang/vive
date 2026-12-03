-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Checksum.Loop

/-! Rebind an invocation’s memory after a provider response,
    keeping every carried input and private local at its
    original position. -/
namespace Vive.Core.Reference.Library.TaskGroup.Checksum

open Adapter (Payload Fields)
open Provider (Oracle)
open Interleaving.CallTree (boundary)
variable {x : Request} {m : Memory}

def Sample.update (s : Sample b) (mem : Memory) : Sample .idle :=
  ⟨{s.x with mem},s.i,True.intro,s.saved⟩

private theorem scalar_old (v : Label) : scalar {x with mem := m} i v = scalar x i v := by cases v <;> rfl
private theorem object_old (v : Object) : object {x with mem := m} i v = object x i v := by cases v <;> rfl
private theorem num_old (s : Sample b) (n : Num) : (parameters (s.update m)).number n = (parameters s).number n := by
  cases n with
  | lit _ => rfl
  | ref n => exact scalar_old n

mutual
private theorem old (s : Sample b) (val : Item) : val.value (parameters (s.update m)) = val.value (parameters s) :=
  match val with
  | .atom v => object_old v
  | .word n => congrArg Value.word (num_old s n)
  | .ref a => congrArg Value.reference (old s a)
  | .record fs => congrArg Value.record (oldFields s fs)

private theorem oldFields (s : Sample b) (fs : Fields Label Object) :
    fs.values (parameters (s.update m)) = fs.values (parameters s) :=
  match fs with
  | .nil => rfl
  | .cons a fs => by rw [Fields.values,Fields.values,old,oldFields]
end

theorem Sample.retains (s : Sample b) (a : Cells) : (env (s.update m)).slots a = (env s).slots a := by
  unfold Adapter.Env.slots
  have eq : (env (s.update m)).value = (env s).value := by
    funext c
    cases c with
    | word n => exact congrArg word (num_old s n)
    | object v => exact congrArg some (old s v)
    | vacant | saved _ => rfl
  rw [eq]

structure Visit (phase : Phase) (p : Checked) (q : CheckedProc) (pt : Point) (name : String) (args : Cells) (after : Nat) where
  call : Transfer.Call (env (b := phase)) (boundary p) q pt name args
  memory_ : call.pre.final = after

def selectVisit? (phase : Phase) (p : Checked) (q : CheckedProc) (pt : Point) (name : String) (args : Cells) (after : Nat) :
    Option (Visit phase p q pt name args after) := do
  let c ← Transfer.call? (reader (boundary p) phase) q pt name args
  if eq : c.pre.final = after then return ⟨c,eq⟩
  none

def Visit.next (v : Visit phase p q pt name a n) (tag : Bool) (out : Cells) := v.call.resume tag v.call.pre.out out

theorem Visit.replies {oracle : Oracle σ} {s : Sample phase} (v : Visit phase p q pt name a n)
    (source_ : Runs (boundary p) q pt oracle s h stop mem k) :
    ∃ out mid, oracle (.external name) ((env s).slots a) (memory s.x n) h out mid ∧
      ∀ cells, cells.size = a.size → Prefix ((env s).slots cells) out.slots →
        Runs (boundary p) q (v.next out.ok cells) oracle (s.update out.mem) mid stop mem k := by
  obtain ⟨out,mid,sent,resume_⟩ := v.call.replies source_
  rw [v.memory_] at sent
  exact ⟨out,mid,sent,fun cells fit val =>
    resume_ (env (s.update out.mem)) _ cells (s.retains _) fit (by rwa [s.retains cells])⟩

def first (q : CheckedProc) : Point := Transfer.Point.first q input
abbrev Finish (p : Checked) (q : CheckedProc) := Transfer.Finish (env (b := .idle)) (boundary p) q

structure Terminal (phase : Phase) (p : Checked) (q : CheckedProc) (pt : Point) (release : String) (n : Nat)
    (tag : Bool) (out : Cells) where
  close : Visit phase p q pt release tokenArgs n
  done_ : Finish p q (close.next true unused) tag out

def terminal? (phase : Phase) (p : Checked) (q : CheckedProc) (pt : Point) (release : String) (n : Nat)
    (tag : Bool) (out : Cells) : Option (Terminal phase p q pt release n tag out) := do
  let close ← selectVisit? phase p q pt release tokenArgs n
  return ⟨close,←Transfer.finish? (reader (boundary p) .idle) q (close.next true unused) tag out⟩

end Vive.Core.Reference.Library.TaskGroup.Checksum
