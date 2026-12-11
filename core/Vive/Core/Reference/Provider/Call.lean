-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.InstructionStep

/-! A relational extension at the one point where Reference refuses
    to execute a native leaf. Everything else uses Machine.advance. -/
namespace Vive.Core.Reference.Provider

/-- `State` can include a file system, scheduler or event log. An
    observation supplies the callee's ordinary return frame. -/
abbrev Oracle (State : Type) := NativeLeaf → Slots → Memory → State → Effect → State → Prop

def resume (f : Machine.Frame) (args : List Nat) (parents : List (Nat × ByteView))
    (yes no : Nat) (out : Effect) : Machine.Frame :=
  (f.save args parents yes no).resume out.ok out.slots

/-- Preflight must finish before a provider can observe its arguments. -/
inductive Call (p : Checked) (oracle : Oracle σ) (f : Machine.Frame)
    (stack : List Machine.Continuation) (m : Memory) (host : σ) : Machine.Next → σ → Prop where
  | dispatch (site : f.proc.code[f.pc]? = some (.step (.call name types args windows) yes no))
      (prepared : prepareCall f.slots args windows = .ok (some (actual,parents)))
      (resolved : Machine.findProc p name = .ok callee)
      (native : callee.decl.nativeLeaf = some leaf)
      (observed : oracle leaf actual m host out final) :
      Call p oracle f stack m host (.next (resume f args parents yes no out) stack out.mem) final

inductive Step (p : Checked) (policy : RunPolicy) (oracle : Oracle σ) (f : Machine.Frame)
    (stack : List Machine.Continuation) (m : Memory) (host : σ) : Machine.Next → σ → Prop where
  | ordinary (actual : Machine.advance p policy f stack m = .ok next) :
      Step p policy oracle f stack m host next host
  | foreign (call : Call p oracle f stack m host next final) : Step p policy oracle f stack m host next final

/-- A provider step can run under any enclosing continuation stack. -/
theorem Step.under (step : Step p policy oracle f stack m host n k) (tail : List Machine.Continuation) :
    Step p policy oracle f (stack ++ tail) m host (Machine.stacked tail n) k := by
  cases step with
  | ordinary raw => exact .ordinary (by rw [Machine.advance_stack,raw]; rfl)
  | foreign call =>
    cases call with
    | dispatch site prepared found native reply => exact .foreign (.dispatch site prepared found native reply)

theorem Step.under_iff :
    Step p policy oracle f (stack ++ tail) m host n k ↔
      ∃ inner, Step p policy oracle f stack m host inner k ∧ Machine.stacked tail inner = n := by
  constructor
  · intro step
    cases step with
    | ordinary raw =>
      rw [Machine.advance_stack] at raw
      cases actually : Machine.advance p policy f stack m <;> simp [actually,Except.map] at raw
      exact ⟨_,.ordinary actually,raw⟩
    | foreign call =>
      cases call with
      | dispatch site prepared found native reply => exact ⟨_,.foreign (.dispatch site prepared found native reply),rfl⟩
  · rintro ⟨_,one,rfl⟩; exact one.under tail

inductive Execution (p : Checked) (policy : RunPolicy) (oracle : Oracle σ) :
    Machine.Frame → List Machine.Continuation → Memory → σ → Machine.Stop → Memory → σ → Prop where
  | stop (last : Step p policy oracle f stack m host (.stop result mem) final) :
      Execution p policy oracle f stack m host result mem final
  | next (first : Step p policy oracle f stack m host (.next g rest mid) state)
      (suffix : Execution p policy oracle g rest mid state result mem final) :
      Execution p policy oracle f stack m host result mem final

/-- The extension adds no second interpretation of an ordinary step. -/
theorem Call.no_ordinary (call : Call p oracle f stack m host next final) (policy : RunPolicy) :
    ∀ n, Machine.advance p policy f stack m ≠ .ok n := by
  cases call with
  | dispatch site prepared resolved native _ =>
    simp [Machine.advance,site,prepared,resolved,native,bind,Except.bind,throw]

theorem Step.preflight (step : Step p policy oracle f stack m host next final)
    (site : f.proc.code[f.pc]? = some (.step (.call name types args windows) yes no))
    (refused : prepareCall f.slots args windows = .ok none) :
    next = .next { f with pc := no } stack m ∧ final = host := by
  have ran : Machine.advance p policy f stack m = .ok (.next {f with pc := no} stack m) := by
    simp [Machine.advance,site,refused,bind,Except.bind,pure,Except.pure]
  cases step with
  | ordinary raw => exact ⟨Except.ok.inj (raw.symm.trans ran), rfl⟩
  | foreign call => exact (call.no_ordinary _ _ ran).elim

theorem Execution.of_exec (done : Machine.exec p policy fuel f stack m = .ok (result,final)) :
    Execution p policy oracle f stack m host result final host := by
  induction fuel generalizing f stack m with
  | zero => simp [Machine.exec,throw] at done
  | succ fuel ih =>
    obtain ⟨stage,ran,rest⟩ := Result.bind_ok done
    cases stage with
    | stop stop mem =>
      cases Except.ok.inj rest
      exact .stop (.ordinary ran)
    | next frame ks next => exact .next (.ordinary ran) (ih rest)

def closed : Oracle σ := fun _ _ _ _ _ _ => False

private theorem Step.closed (step : Step p policy closed f stack m host next final) :
    Machine.advance p policy f stack m = .ok next ∧ final = host := by
  cases step with
  | ordinary ran => exact ⟨ran,rfl⟩
  | foreign call => cases call; contradiction

theorem Execution.closed (done : Execution p policy closed f stack m host result mem final) :
    final = host ∧ ∃ fuel, Machine.exec p policy fuel f stack m = .ok (result,mem) := by
  induction done with
  | stop last =>
    obtain ⟨ran,rfl⟩ := last.closed
    exact ⟨rfl,1,by simp [Machine.exec,ran,bind,Except.bind,pure,Except.pure]⟩
  | next first _ ih =>
    obtain ⟨ran,rfl⟩ := first.closed
    obtain ⟨same,fuel,done⟩ := ih
    exact ⟨same,fuel+1,by simp [Machine.exec,ran,done,bind,Except.bind]⟩

end Vive.Core.Reference.Provider
