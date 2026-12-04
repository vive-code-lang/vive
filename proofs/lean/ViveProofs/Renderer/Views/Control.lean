-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Packed

namespace ViveProofs.Renderer.Views
open Vive Vive.Core Reference Native
open C.Views (Vars Block Worker)
variable {vars : Vars} {m : Memory} {s : Slots} {c : C.Views.Slots} {b : Block} {q : CheckedProc} {w : Worker}

theorem follows (h : Storage vars.length m s c homes) [Named homes vars] (rule : ViewC.operation vars y n op b)
    (ran : runOp policy s m op = .ok effect) : Follows b vars m c y n effect homes := by
  unfold ViewC.operation at rule
  split at rule
  · obtain ⟨v,live,e⟩ := Result.bind_ok ran
    cases e
    rw [h.release live,rule]
    exact cleared h _
  · cases ran
    rw [rule]
    exact cleared h _
  · rw [rule.1]
    exact assignments h rule.2 ran
  · rw [rule.1,rule.2.1]
    exact branch h rule.2.2 ran
  · exact byteSteps h rule.2.2 rule.1 rule.2.1 ran
  · exact (Packed.transfer h rule (by simp) (by simp) ran).follows
  · contradiction

private theorem plain (rule : ViewC.operation vars y n op b) :
    ∀ name sig args wins, op ≠ .call name sig args wins := by
  rintro name sig args wins rfl
  cases b <;> simp [ViewC.operation,ViewC.assignments,ViewC.byte,ViewC.byteWith,ViewC.packedWith,ViewC.field] at rule

private theorem primitive (site : q.code[pc]? = some (.step op y n))
    (ordinary : ∀ name sig args wins, op ≠ .call name sig args wins) :
    Machine.advance p policy ⟨q,pc,s⟩ stack m = (do
      let e ← runOp policy s m op
      return .next ⟨q,if e.ok then y else n,e.slots⟩ stack e.mem) := by
  simp only [Machine.advance,site]
  rfl

theorem corresponding (fit : ViewC.Fits q w) (h : Storage w.vars.length m s c)
    (ran : Machine.advance p policy ⟨q,pc,s⟩ [] m = .ok next) :
    match next with
    | .stop (.returned ok slots) after => slots = s ∧ after = m ∧
        C.Views.step w ⟨C.label pc,c,m.regions⟩ = .returned ok c m.regions
    | .next f stack after => f.proc = q ∧ stack = [] ∧
        ∃ d, C.Views.step w ⟨C.label pc,c,m.regions⟩ = .running ⟨C.label f.pc,d,after.regions⟩ ∧
          Storage w.vars.length after f.slots d ∧ Effects w.vars c d m after
    | .stop (.fault _) _ => False := by
  cases site : q.code[pc]? with
  | none => simp [Machine.advance,site] at ran
  | some ins =>
    obtain ⟨b,fetch,rule⟩ := fit.site site
    cases ins with
    | fault => cases b <;> contradiction
    | jump dst =>
      simp [Machine.advance,site,pure,Except.pure] at ran
      cases ran
      cases b <;> try contradiction
      cases rule
      exact ⟨rfl,rfl,c,by simp [C.Views.step,fetch,Block.eval],h,.refl⟩
    | ret ok =>
      simp [Machine.advance,site,pure,Except.pure] at ran
      cases ran
      cases b <;> try contradiction
      cases rule
      exact ⟨rfl,rfl,by simp [C.Views.step,fetch,Block.eval]⟩
    | step op y n =>
      rw [primitive site (plain rule)] at ran
      obtain ⟨effect,raw,e⟩ := Result.bind_ok ran
      cases e
      obtain ⟨d,go,state,edits⟩ := follows h rule raw
      exact ⟨rfl,rfl,d,by simp [C.Views.step,fetch,go],state,edits⟩

end ViveProofs.Renderer.Views
