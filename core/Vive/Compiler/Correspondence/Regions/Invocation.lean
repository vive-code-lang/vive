-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Regions.Activation

/-! A prepared call has two ways to obtain its answer. A local
    procedure runs under the supplied callee contract. A native leaf
    uses the provider oracle. Both restore the caller in the same way. -/
namespace Vive.Compiler.Correspondence.Region.Reference
open Vive.Core Vive.Core.Reference Vive.Core.Reference.Machine

abbrev World (σ : Type) := Memory × σ

inductive Invoked (p : Checked) (oracle : Provider.Oracle σ) (calls : Contract σ) (name : String) (args : Slots) :
    World σ → Stop → World σ → Prop where
  | internal (found : findProc p name = .ok q) (local_ : q.decl.nativeLeaf = none)
      (run : calls (frame q args) m a answer out b) :
      Invoked p oracle calls name args (m,a) answer (out,b)
  | external (found : findProc p name = .ok q) (native : q.decl.nativeLeaf = some leaf)
      (run : oracle leaf args m a e b) :
      Invoked p oracle calls name args (m,a) (.returned e.ok e.slots) (e.mem,b)

def saved (f : Frame) (args : List Nat) (parents : List (Nat×ByteView)) (yes no : Nat) : Continuation :=
  ⟨{f with slots := moveArgs f.slots args},args,parents,yes,no⟩

def answerTo (k : Continuation) (answer : Stop) (out : World σ) : State σ :=
  (stacked [k] (.stop answer out.1),out.2)

variable {p : Checked} {policy : RunPolicy} {oracle : Provider.Oracle σ} {calls : Contract σ} {f : Frame}

theorem Invoked.step (s : f.proc.code[f.pc]? = some (.step (.call n types args windows) yes no))
    (prep : prepareCall f.slots args windows = .ok (some (values,parents)))
    (ran : Invoked p oracle calls n values (m,a) ans out) :
    Local p policy oracle calls (.next f [] m,a) [] (answerTo (saved f args parents yes no) ans out) := by
  cases ran with
  | internal found loc result =>
    apply Local.call (k := saved f args parents yes no) _ result
    exact .ordinary (by simp [advance,s,prep,found,loc,bind,Except.bind,Pure.pure,Except.pure,saved])
  | external found nat effect =>
    exact .direct (.foreign (.dispatch s prep found nat effect)) rfl

private theorem dispatched (s : f.proc.code[f.pc]? = some (.step (.call n types args windows) yes no))
    (prep : prepareCall f.slots args windows = .ok (some (values,parents)))
    (ok : advance p policy f [] m = .ok next) :
    ∃ q, findProc p n = .ok q ∧ q.decl.nativeLeaf = none ∧
      next = .next (frame q values) [saved f args parents yes no] m := by
  simp [advance,s,prep,bind,Except.bind] at ok
  cases r : findProc p n with
  | error _ => simp [r] at ok
  | ok q =>
    cases h : q.decl.nativeLeaf <;> simp [r,h,Pure.pure,Except.pure,throw] at ok
    exact ⟨q,rfl,h,ok.symm⟩

theorem invoked (s : f.proc.code[f.pc]? = some (.step (.call n types args windows) yes no))
    (prep : prepareCall f.slots args windows = .ok (some (values,parents)))
    (ran : Local p policy oracle calls (.next f [] m,a) ev y) :
    ev = [] ∧ ∃ ans out, Invoked p oracle calls n values (m,a) ans out ∧
      y = answerTo (saved f args parents yes no) ans out := by
  cases ran with
  | direct step low =>
    cases step with
    | ordinary ok =>
      obtain ⟨_,_,_,rfl⟩ := dispatched s prep ok
      cases low
    | foreign call =>
      cases call with
      | dispatch site prep' found nat run =>
        cases s.symm.trans site
        cases prep.symm.trans prep'
        exact ⟨rfl,_,_,.external found nat run,rfl⟩
  | call step ran =>
    cases step with
    | ordinary ok =>
      obtain ⟨q,found,loc,eq⟩ := dispatched s prep ok
      cases eq
      exact ⟨rfl,_,_,.internal found loc ran,rfl⟩
    | foreign call => cases call

/-- A definite instruction that keeps its current stack has exactly
    one transition under any interpretation of calls. -/
theorem Local.unique (ran : advance p policy f [] m = .ok y) (zero : depth y = 0)
    (s : Local p policy oracle calls (.next f [] m,a) trace next) :
    trace = [] ∧ next = (y,a) := by
  cases s with
  | direct step _ =>
    cases step with
    | foreign call => exact (call.no_ordinary _ _ ran).elim
    | ordinary ok => cases ok.symm.trans ran; exact ⟨rfl,rfl⟩
  | call step _ =>
    cases step with
    | ordinary ok => cases ok.symm.trans ran; cases zero
    | foreign call => cases call

end Vive.Compiler.Correspondence.Region.Reference
