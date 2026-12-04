-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Numeric
import ViveProofs.Renderer.Views.Motion.Transitions
import Vive.C.Views.Worker.Program
import Vive.C.Views.Worker.Loans
import Vive.Core.Native.ViewC.Group.Routing

/-!
Recover the numerical fragment from the actual worker block and preserve its continuations and affected storage.
-/

namespace ViveProofs.Renderer.Views.Numeric

open Vive
open C.Views (Block Worker Vars Slots Guarded)
open C.Floating (Fragment)
open C.Views.Numeric (form compute reference)
open C.Views.Program (ordinary calculate)
open Core.Native.ViewC.Numeric (refusal)
variable {f : Fragment} {w : Worker} {vars : Vars} {s c : Slots} {b : Block}

private theorem guarded (q : Guarded) :
    compute ⟨some (q.condition,q.refusal),q.dst,.integer q.expr,q.finish⟩ reference vars c = q.step vars c := by
  cases t : q.condition.eval (C.Views.lookup vars c) with
  | none => simp [compute,C.Floating.redirect,Guarded.step,C.Views.test,t]
  | some x =>
    by_cases z : x.val = 0 <;> cases v : q.expr.eval (C.Views.lookup vars c) <;>
      simp [compute,C.Floating.redirect,Guarded.step,C.Views.test,C.Views.value,C.Floating.Formula.eval,t,z,v]

private theorem assigned (p : C.Scalar.Place) (e : C.Scalar.Expr)
    (ran : compute ⟨none,p,.integer e,k⟩ reference vars c = some (l,s)) :
    (Block.assign p e k).eval vars c m byteOrder = some (.running ⟨l,s,m⟩) := by
  simp only [compute,C.Floating.redirect,C.Floating.Formula.eval,Option.bind_eq_bind,Option.some_bind] at ran
  obtain ⟨x,h,run⟩ := Option.bind_eq_some.mp ran
  obtain ⟨d,put,eq⟩ := Option.bind_eq_some.mp run
  obtain ⟨_,saved,eq⟩ := Option.bind_eq_some.mp eq
  cases Option.some.inj eq
  simp [Block.eval,C.Views.value,put,saved]

theorem record {w : Worker} (known : Motion.Recorded p w loc c) (safe : C.Views.Motion.Valid p w)
    (fetch : w.fetch loc = some b) (read : form b = some f) (ran : compute f reference w.vars c = some (l,s))
    (edge : l ∈ b.targets) (change : Motion.Stable w.vars b c s) : Motion.Recorded p w l s := by
  cases b <;> try contradiction
  case assign x e k =>
    cases Option.some.inj read
    exact known.primitive safe fetch (assigned (m:=#[]) x e ran)
  case calculation t =>
    apply known.keep safe fetch edge _ change
    cases t <;> first | rfl | contradiction

private theorem calculation (same : form (.calculation t) = some f) : compute f reference vars c = t.step vars c := by
  cases t with
  | division | saved | batch => contradiction
  | numeric => cases Option.some.inj same; rfl
  | guarded g => cases Option.some.inj same; exact guarded g

theorem dispatch (read : form b = some f) (hit : w.fetch loc = some b)
    (ran : compute f reference w.vars c = some (l,s)) :
    ordinary resolver w ⟨loc,c,m⟩ ls byteOrder = .go w ⟨l,s,m⟩ ls := by
  cases b <;> try contradiction
  case assign p e k =>
    cases Option.some.inj read
    simp [ordinary,hit,C.Views.step,assigned p e ran]
  case calculation t =>
    rw [calculation read] at ran
    simp [ordinary,hit,calculate,ran]

theorem edges (read : form b = some f) : f.next ∈ b.targets ∧ (f.branch.isSome → refusal f ∈ b.targets) := by
  cases b <;> try contradiction
  case assign => cases Option.some.inj read; simp [Block.targets]
  case calculation t =>
    cases t <;> try contradiction
    case guarded => cases Option.some.inj read; simp [Block.targets,C.Views.Calculation.targets,refusal]
    case numeric =>
      cases Option.some.inj read
      cases h : f.branch <;> simp [Block.targets,C.Views.Calculation.targets,C.Views.Numeric.targets,refusal,h]

theorem offered (read : form b = some f) : C.Views.offered vars l b = [] := by
  cases b <;> first | contradiction | rfl

theorem touched (read : form b = some f) (place : C.Views.number? vars f.dst = some i) :
    C.Views.Loans.touched vars b i := by
  cases b <;> try contradiction
  case assign => cases Option.some.inj read; simp_all [C.Views.Loans.touched,Block.output]
  case calculation t =>
    cases t <;> try contradiction
    all_goals cases Option.some.inj read; simp [C.Views.Loans.touched,C.Views.Calculation.touched,place]

end ViveProofs.Renderer.Views.Numeric
