-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Provider.Caller

/-! Decompose an actual call after argument preflight. The selected
    procedure is either interpreted in its own frame or supplied an
    answer by the appropriate provider. Both answers resume the same
    saved continuation. -/
namespace Vive.Core.Reference.Provider

open Machine

def save (f : Machine.Frame) (args : List Nat) (parents : List (Nat × ByteView)) (yes no : Nat) : Continuation :=
  ⟨{f with slots := moveArgs f.slots args},args,parents,yes,no⟩

/-- The actual answer of an invocation with the prepared operands. -/
def Invocation (p : Checked) (policy : RunPolicy) (oracle : Oracle σ) (callee : CheckedProc)
    (args : Slots) (m : Memory) (host : σ) (result : Stop) (mem : Memory) (final : σ) : Prop :=
  match callee.decl.nativeLeaf with
  | none => Execution p policy oracle (frame callee args) [] m host result mem final
  | some leaf => ∃ out, oracle leaf args m host out final ∧ result = .returned out.ok out.slots ∧ mem = out.mem

variable {f : Machine.Frame} {callee : CheckedProc}

theorem Step.native_iff
    (site : f.proc.code[f.pc]? = some (.step (.call name types args windows) yes no))
    (prep : prepareCall f.slots args windows = .ok (some (values,parents)))
    (resolved : findProc p name = .ok callee) (native : callee.decl.nativeLeaf = some leaf) :
    Step p policy oracle f stack m host n k ↔
      ∃ out, oracle leaf values m host out k ∧ n = .next (resume f args parents yes no out) stack out.mem := by
  constructor
  · intro step
    cases step with
    | ordinary raw => simp [advance,site,prep,resolved,native,bind,Except.bind,throw] at raw
    | foreign call =>
      cases call with
      | dispatch atCall prepared found nativ reply =>
        cases atCall.symm.trans site
        cases prepared.symm.trans prep
        cases found.symm.trans resolved
        cases nativ.symm.trans native
        exact ⟨_,reply,rfl⟩
  · rintro ⟨_,reply,rfl⟩
    exact .foreign (.dispatch site prep resolved native reply)

/-- For a complete run, one actual invocation accounts for the callee
    result, memory, and host state seen by its continuation. Conversely
    it suffices to provide that invocation and a run of the continuation. -/
theorem Execution.invoked
    (site : f.proc.code[f.pc]? = some (.step (.call name types args windows) yes no))
    (prep : prepareCall f.slots args windows = .ok (some (values,parents)))
    (resolved : findProc p name = .ok callee) :
    Execution p policy oracle f stack m host result mem final ↔
      ∃ answer mid k, Invocation p policy oracle callee values m host answer mid k ∧
        Continues p policy oracle (save f args parents yes no) stack answer mid k result mem final := by
  cases native : callee.decl.nativeLeaf with
  | none =>
    have ordinary : Machine.advance p policy f stack m =
        .ok (.next (frame callee values) (save f args parents yes no :: stack) m) := by
      simp [advance,site,prep,resolved,native,save,bind,Except.bind,pure,Except.pure]
    rw [Execution.after ordinary]
    simp only [Invocation,native,After]
    exact under_iff (stack := [])
  | some leaf =>
    rw [Execution.first]
    simp only [Step.native_iff site prep resolved native,Invocation,native]
    constructor
    · rintro ⟨_,_,⟨out,h,rfl⟩,tail⟩
      exact ⟨_,_,_,⟨out,h,rfl,rfl⟩,tail⟩
    · rintro ⟨_,_,_,⟨out,h,rfl,rfl⟩,tail⟩
      exact ⟨_,_,⟨out,h,rfl⟩,tail⟩

end Vive.Core.Reference.Provider
