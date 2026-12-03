-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Linking.Provider

/-! Exact error, result and fault pairing for the fuel-bounded Reference machine. -/
namespace ViveProofs.Diagnostics.Linking
open Vive.Core

open Reference Reference.Machine Vive.Compiler.Correspondence
open Link (Frames Saves Valid Certificate)
variable {p q : Checked} {rename : Link.Renaming} {names : List String}


abbrev Started (p : Checked) (a : CheckedProc) (policy : RunPolicy) (args : Slots) (m : Memory)
    (f : Frame) (ks : List Continuation) (before : Memory) :=
  Provider.Prefix p policy Provider.closed a args m () f ks before ()

abbrev Final (p : Checked) (a : CheckedProc) (policy : RunPolicy) (args : Slots) (m : Memory)
    (f : Frame) (ks : List Continuation) (before after : Memory) :=
  Fault p a policy Provider.closed args m () f ks before after ()

/-- The two stock executions have the same error, ordinary result or
    faulting activation. The fault case records both full messages
    at the locations of the linked workers. -/
inductive Runs (p q : Checked) (rename : Link.Renaming) (names : List String)
    (a b : CheckedProc) (policy : RunPolicy) (args : Slots) (initial : Memory) :
    Result (Stop × Memory) → Result (Stop × Memory) → Prop where
  | error : Runs p q rename names a b policy args initial (.error msg) (.error msg)
  | returned : Runs p q rename names a b policy args initial (.ok (.returned ok slots,m)) (.ok (.returned ok slots,m))
  | fault (src : Final p a policy args initial f ks before out) (dst : Final q b policy args initial g ls before out)
    (position : Frames rename names f g) (stack : Saves rename names ks ls) :
    Runs p q rename names a b policy args initial
      (.ok (.fault (siteAt f.proc f.pc).message,out)) (.ok (.fault (siteAt g.proc g.pc).message,out))

theorem Runs.erased (r : Runs p q rename names a b policy args initial src dst) :
    Link.observation src = Link.observation dst := by cases r <;> rfl

private theorem step (fuel : Nat) (v : Valid p q rename names)
    (original : Started p a policy args initial f ks m) (linked : Started q b policy args initial g ls m)
    (pos : Frames rename names f g) (stack : Saves rename names ks ls) :
    Runs p q rename names a b policy args initial (exec p policy fuel f ks m) (exec q policy fuel g ls m) := by
  induction fuel generalizing f g ks ls m with
  | zero => exact .error
  | succ fuel ih =>
    have both := Link.advance_related (policy := policy) (mem := m) v pos stack
    generalize l : advance p policy f ks m = x at both
    generalize r : advance q policy g ls m = y at both
    cases both <;> simp only [exec,l,r,bind,Except.bind,pure,Except.pure]
    case error => exact .error
    case returned => exact .returned
    case fault =>
      obtain ⟨src,rfl⟩ := issue original l
      obtain ⟨dst,rfl⟩ := issue linked r
      exact .fault src dst pos stack
    case next cur saved => exact ih (.next original (.ordinary l)) (.next linked (.ordinary r)) cur saved

/-- Applies uniformly to every execution budget. Exhaustion is
    reported identically, and ordinary refusals return their slots. -/
theorem stock (cert : Certificate p q rename root)
    (left : p.findProc? root = some a) (right : q.findProc? (rename root) = some b) (args : Slots) (fuel : Nat) :
    Runs p q rename cert.names a b policy args initial
      (exec p policy fuel (frame a args) [] initial) (exec q policy fuel (frame b args) [] initial) :=
  step fuel cert.valid .begin .begin (begin cert left right args) .empty

end ViveProofs.Diagnostics.Linking
