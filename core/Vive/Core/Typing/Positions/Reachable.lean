-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Positions.Attribution
import Vive.Core.Typing.Rules

/-! At every reached site, a loan state installed on an owned position
    names the dependency declared in that slot. -/
namespace Vive.Core.Typing

private abbrev frameAt (notes : Notes) (q : CheckedProc) (pc : Nat) :=
  ((notes.point q.decl.name pc).getD default).frame

theorem WellTyped.invariant {contract : Env → Frame → Prop} (typed : WellTyped p root notes)
    (start : ∀ q ∈ p.procs, let g := env p q.decl notes.plan; contract g (Typing.entry g))
    (join_ : ∀ q ∈ p.procs, let g := env p q.decl notes.plan; ∀ a b, contract g a → Fits g a b → contract g b)
    (step : ∀ q pc op y z, Reached p root notes q pc → q.code[pc]? = some (.step op y z) →
      let g := env p q.decl notes.plan
      let f := frameAt notes q pc
      contract g f → ∀ ok, contract g (result g (retire g f op) op ok))
    (path : Reached p root notes q pc) : contract (env p q.decl notes.plan) (frameAt notes q pc) := by
  have entry_ {q} (path : Reached p root notes q 0) : contract (env p q.decl notes.plan) (frameAt notes q 0) := by
    obtain ⟨mem,impl,_⟩ := reachable_typed typed path
    have flow := (typed.atProc _ mem).2
    rw [if_pos impl] at flow
    obtain ⟨pt,lookup,incl,_⟩ := flow.2.1
    change notes.point q.decl.name 0 = some pt at lookup
    simp only [frameAt,lookup,Option.getD_some]
    exact join_ _ mem _ _ (start _ mem) incl
  induction path with
  | enter h => exact entry_ (.enter h)
  | callback before site callee callback_ impl body_ _ => exact entry_ (.callback before site callee callback_ impl body_)
  | call before site resolved impl _ => exact entry_ (.call before site resolved impl)
  | @next q pc ins k t before fetched edge ih =>
    obtain ⟨mem,_,_,pt,source,_,op,match_,_,_,flow⟩ := reachable_typed typed before
    cases Option.some.inj (match_.symm.trans fetched)
    have known : contract (env p q.decl notes.plan) t.frame := by
      cases edge <;> first | exact ih | exact step _ _ _ _ _ before fetched ih _
    simp only [source,Option.getD_some] at edge
    obtain ⟨next_,target,inc,_⟩ := (flow _ _ edge).2
    change notes.point q.decl.name k = some next_ at target
    simp only [frameAt,target,Option.getD_some]
    exact join_ _ mem _ _ known inc

theorem WellTyped.attributed (typed : WellTyped p root notes) (path : Reached p root notes q pc) :
    Attributed (env p q.decl notes.plan) ((notes.point q.decl.name pc).getD default).frame :=
  typed.invariant (fun _ _ => Attributed.entry _) (fun _ _ _ _ h fit => h.weaken fit)
    (fun _ _ _ _ _ _ _ h _ => h.retire.result) path

end Vive.Core.Typing
