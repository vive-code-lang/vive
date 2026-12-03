-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Marked.History
import Vive.Core.Reference.Provider.Prefix

/-!
# Calls within a reached activation

The saved caller retains its sequence of completed exchanges while the
child executes. On a return the caller receives one exchange including
the arguments prepared at dispatch, the response bit and all reply
slots. The root may still be running when a nested activation returns.
-/
namespace Vive.Compiler.Correspondence.Marked
open Core Reference Reference.Machine

/-- From one invocation's entry to its current instruction. Every
completed child uses the actual memory and host state at its dispatch. -/
inductive Segment (p : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ)
    (q : CheckedProc) (args : Slots) (m₀ : Memory) (h₀ : σ) :
    Nat → Slots → Memory → σ → List Exchange → Prop where
  | start : Segment p policy oracle q args m₀ h₀ 0 (entrySlots q args) m₀ h₀ []
  | jump (past : Segment p policy oracle q args m₀ h₀ pc s m h trace) (fetch : q.code[pc]? = some (.jump dst)) :
      Segment p policy oracle q args m₀ h₀ dst s m h trace
  | op (past : Segment p policy oracle q args m₀ h₀ pc s m h trace)
      (fetch : q.code[pc]? = some (.step op y n)) (ran : runOp policy s m op = .ok out) :
      Segment p policy oracle q args m₀ h₀ (if out.ok then y else n) out.slots out.mem h (trace ++ effects q op s out)
  | denied (past : Segment p policy oracle q args m₀ h₀ pc s m h trace)
      (fetch : q.code[pc]? = some (.step (.call name ts xs ws) y n))
      (pre : prepareCall s xs ws = .ok none) :
      Segment p policy oracle q args m₀ h₀ n s m h trace
  | call (past : Segment p policy oracle q args m₀ h₀ pc s m h trace)
      (fetch : q.code[pc]? = some (.step (.call name ts xs ws) y n))
      (pre : prepareCall s xs ws = .ok (some (actual, parents)))
      (found : findProc p name = .ok child) (local_ : child.decl.nativeLeaf.isSome = false)
      (body : History p policy oracle child 0 (entrySlots child actual) m h nested ok r mem host) :
      Segment p policy oracle q args m₀ h₀ (if ok then y else n)
        (restoreArgs (moveArgs s xs) xs (restoreParents parents r)) mem host
        (trace ++ [⟨.procedure name, actual, ok, r⟩])
  | native (past : Segment p policy oracle q args m₀ h₀ pc s m h trace)
      (fetch : q.code[pc]? = some (.step (.call name ts xs ws) y n))
      (pre : prepareCall s xs ws = .ok (some (actual, parents)))
      (found : findProc p name = .ok child) (leaf : child.decl.nativeLeaf = some provider)
      (reply : oracle provider actual m h out host) :
      Segment p policy oracle q args m₀ h₀ (if out.ok then y else n)
        (restoreArgs (moveArgs s xs) xs (restoreParents parents out.slots)) out.mem host
        (trace ++ [⟨.procedure name, actual, out.ok, out.slots⟩])

private theorem Segment.follow (seen : Segment p policy oracle q args m₀ h₀ pc s m h trace)
    (tail : Observes p policy oracle q pc s m h rest point mem host) :
    Observes p policy oracle q 0 (entrySlots q args) m₀ h₀ (trace ++ rest) point mem host := by
  induction seen generalizing rest with
  | start => exact tail
  | jump _ site ih => exact ih (.jump site tail)
  | op _ site ran ih => simpa using ih (.op site ran tail)
  | denied _ site pre ih => exact ih (.denied site pre tail)
  | call _ site pre found local_ body ih =>
    simpa using ih (.call site pre found local_ body tail)
  | native _ site pre found leaf reply ih =>
    simpa using ih (.native site pre found leaf reply tail)

theorem Segment.observes (seen : Segment p policy oracle q args m₀ h₀ pc s m h trace)
    (now : Observes p policy oracle q pc s m h [] point m h) :
    Observes p policy oracle q 0 (entrySlots q args) m₀ h₀ trace point m h := by
  simpa using seen.follow now

/-- A reached return completes exactly the exchanges of its own activation. -/
theorem Segment.returned (seen : Segment p policy oracle q args m₀ h₀ pc s m h trace)
    (fetch : q.code[pc]? = some (.ret ok)) :
    History p policy oracle q 0 (entrySlots q args) m₀ h₀ trace ok s m h := by
  simpa using seen.follow (.ret fetch)

/-- The exchange list at a prepared operation contains exactly the
completed replies that precede this request. -/
theorem Segment.request (seen : Segment p policy oracle q args m₀ h₀ pc s m h trace)
    (fetch : q.code[pc]? = some (.step (.call name ts xs ws) y n))
    (prepared : prepareCall s xs ws = .ok (some (actual,parents))) :
    Observes p policy oracle q 0 (entrySlots q args) m₀ h₀ trace (.request (.procedure name) actual) m h := by
  simpa using seen.follow (.request fetch prepared)

/-- The actual path into each suspended call, including its caller's
partial exchanges and the live callee's exact prepared arguments. -/
inductive Started (p : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ)
    (root : CheckedProc) (args : Slots) (m₀ : Memory) (h₀ : σ) :
    CheckedProc → Slots → Memory → σ → List Continuation → Prop where
  | root : Started p policy oracle root args m₀ h₀ root args m₀ h₀ []
  | child (caller : Started p policy oracle root args m₀ h₀ q inputs before start stack)
      (prior : Segment p policy oracle q inputs before start pc s m h trace)
      (fetch : q.code[pc]? = some (.step (.call name ts xs ws) y n))
      (prepared : prepareCall s xs ws = .ok (some (actual,parents)))
      (found : findProc p name = .ok next) (local_ : next.decl.nativeLeaf.isSome = false) :
      Started p policy oracle root args m₀ h₀ next actual m h (⟨⟨q,pc,moveArgs s xs⟩,xs,parents,y,n⟩ :: stack)

def Active (p : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ)
    (root : CheckedProc) (args : Slots) (m₀ : Memory) (h₀ : σ)
    (f : Frame) (stack : List Continuation) (m : Memory) (h : σ) : Prop :=
  ∃ actual before host trace, Started p policy oracle root args m₀ h₀ f.proc actual before host stack ∧
    Segment p policy oracle f.proc actual before host f.pc f.slots m h trace

private def activeNext (p : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ)
    (root : CheckedProc) (args : Slots) (m₀ : Memory) (h₀ : σ) (h : σ) : Next → Prop
  | .next f stack m => Active p policy oracle root args m₀ h₀ f stack m h
  | .stop .. => True

private theorem Active.step (past : Active p policy oracle root args m₀ h₀ f stack m h)
    (step : Provider.Step p policy oracle f stack m h out next) :
    activeNext p policy oracle root args m₀ h₀ next out := by
  obtain ⟨_,_,_,_,start,body⟩ := past
  cases step with
  | foreign native =>
    cases native with
    | dispatch site pre found leaf reply => exact ⟨_,_,_,_,start,body.native site pre found leaf reply⟩
  | ordinary ordinary =>
    cases InstructionStep.observed ordinary with
    | fault => trivial
    | jump site => exact ⟨_,_,_,_,start,body.jump site⟩
    | op site ran => exact ⟨_,_,_,_,start,body.op site ran⟩
    | refused site pre => exact ⟨_,_,_,_,start,body.denied site pre⟩
    | call site pre found local_ =>
      exact ⟨_,_,_,_,start.child body site pre (by simp [findProc, found, frame]) local_,.start⟩
    | ret site =>
      cases start with
      | root => trivial
      | child caller prior at_ pre found local_ =>
        exact ⟨_,_,_,_,caller,prior.call at_ pre found local_ (body.returned site)⟩

/-- At any instruction boundary, the entire live stack has an
invocation history. The root's eventual disposition is unrestricted. -/
theorem Active.ofPrefix (run : Provider.Prefix p policy oracle root args m₀ h₀ f stack m h) :
    Active p policy oracle root args m₀ h₀ f stack m h := by
  induction run with
  | begin => exact ⟨_,_,_,_,.root,.start⟩
  | next _ step ih => exact ih.step step

end Vive.Compiler.Correspondence.Marked
