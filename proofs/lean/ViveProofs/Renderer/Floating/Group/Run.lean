-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Floating.Group.Step

/-!
# Whole-stack simulation of a parsed mixed worker group

At each finite budget, the running C activation and its suspended
callers have a matching permitted Core prefix. A returned status
identifies a typed Core return at the root, including the exact
result objects and the corresponding execution fuel. Under the
reference profile the same prefix is an ordinary deterministic
execution. A forward group runs within its computed bound.
-/

namespace ViveProofs.Renderer.Floating.Group

open Vive.Core Reference Native
open Vive.C.Scalar (Store)
open Native.FloatingC.Group (Image)
open Vive.C.Floating (Platform)
open Vive.C.Floating.Program (State resolve)
open Arithmetic.Floating.Sequence (Choose)
open Flow (Trail)

variable {p : Checked} {u : Vive.C.TranslationUnit}
variable {pc : Nat} {store : Store}
variable {img : Image p name sym u}

open Vive.C.Scalar (Exit Status)
open Vive.C.Floating.Program (run)

abbrev view (u : Vive.C.TranslationUnit) (host : Platform) (fuel : Nat) (current : State) :=
  (run (resolve u.definitions) host fuel current).view

private theorem unfold_run (start : Situated img cost frame stack current) :
    view u host (fuel+1) current = view u host fuel (next u host current) := by
  cases start
  rfl

private theorem done (u : Vive.C.TranslationUnit) (host : Platform) (fuel : Nat) :
    view u host fuel (.returned ok store) = .returned ok store := by cases fuel <;> rfl

inductive Agreement (img : Image p name sym u) (policy : RunPolicy) (choose : Choose) (mem : Memory)
    (frame : Machine.Frame) (stack : List Machine.Continuation) (fuel cost : Nat) : Status → Prop where
  | running (trace : Trail p policy choose mem fuel frame stack g parents)
      (here : Situated img left g parents (.running w cur older)) (unfinished : img.Forward → fuel < cost) :
      Agreement img policy choose mem frame stack fuel cost (.running cur)
  | returned {pc : Nat} {store : Store} (used : k < fuel)
      (trace : Trail p policy choose mem k frame stack (Frame img.root pc out) [])
      (ret : img.proc.code[pc]? = some (.ret ok)) (here : Here img.root pc out store) :
      Agreement img policy choose mem frame stack fuel cost (.returned ok store)

theorem simulate (start : Situated img cost frame stack current) (model : Compatible img host choose) (fuel : Nat) :
    Agreement img policy choose mem frame stack fuel cost (view u host fuel current) := by
  induction fuel generalizing cost frame stack current with
  | zero =>
    cases start with
    | live h older =>
      refine .running .start (.live h older) ?_
      intro fwd
      have := positive fwd h.member h.here
      omega
  | succ n ih =>
    have first := advance (policy := policy) (mem := mem) start model
    rw [unfold_run start]
    generalize next u host current = curr at first ⊢
    cases first with
    | done ret ready =>
      rw [done]
      exact .returned (Nat.zero_lt_succ n) .start ret ready
    | more move after less =>
      have rest := ih after
      generalize view u host n curr = final at rest ⊢
      cases rest with
      | running path here unfinished =>
        exact .running (.more move path) here (fun fwd => Nat.lt_of_le_of_lt (Nat.succ_le_of_lt (unfinished fwd)) (less fwd))
      | returned used path ret here =>
        exact .returned (Nat.succ_lt_succ used) (.more move path) ret here

theorem Agreement.defined (h : Agreement img policy choose mem frame stack fuel cost status) : status ≠ .undefined := by
  cases h <;> simp

end ViveProofs.Renderer.Floating.Group
