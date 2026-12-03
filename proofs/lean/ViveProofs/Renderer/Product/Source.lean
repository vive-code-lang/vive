-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Execution
import Vive.Core.Reference.Provider.History
import ViveProofs.Renderer.Product.Selection
import ViveProofs.Renderer.Words.Progress

/-! Execution of both selected instructions under an arbitrary caller
stack, with initialization and provider history at the final site. -/
namespace ViveProofs.Renderer.Product
open Vive.Core Reference Native Reference.Machine
open Renderer.Workers
variable {graph : Checked} {root : String} {notes : Typing.Notes} {q : CheckedProc}
variable {first : Bin} {pair : WordProducts.Pair} {dst yes no pc : Nat} {x y : Arg}
variable {s initial : Slots} {a b : UInt64} {m : Memory}

private theorem ran (lhs : readArg s x = .ok a) (rhs : readArg s y = .ok b) :
    runOp policy s m (.bin first dst x y) = .ok ⟨true,write s dst (first.eval a b),m⟩ := by
  simp [runOp,lhs,rhs,pure,Except.pure,bind,Except.bind,write]

theorem reads (typed : Typing.WellTyped graph root notes) (ready : Ready graph root notes q pc s)
    (site : q.code[pc]? = some (.step (.bin first dst x y) yes no)) : Words.Uses (point notes q pc).frame x y := by
  have h := ready.reads typed site
  cases x <;> cases y <;> exact h.1

private theorem operations
    (found : WordProducts.followedBy? q first dst x y yes = some pair)
    (left : readArg s x = .ok a) (right : readArg s y = .ok b) :
    let mid := write s dst (first.eval a b)
    ∃ second other l r fail, q.code[yes]? = some (.step (.bin second other l r) pair.finish fail) ∧
      runOp policy s m (.bin first dst x y) = .ok ⟨true,mid,m⟩ ∧
      runOp policy mid m (.bin second other l r) = .ok ⟨true,results s pair a b,m⟩ ∧
      write mid other (second.eval a b) = results s pair a b := by
  obtain ⟨second,other,l,r,_,next,order,sep,inputs⟩ := selected found
  let mid := write s dst (first.eval a b)
  obtain ⟨u,v,hx,hy,eq⟩ := inputs.values (v := first.eval a b) order left right
  have one : runOp policy s m (.bin first dst x y) = .ok ⟨true,mid,m⟩ := ran left right
  have two : runOp policy mid m (.bin second other l r) = .ok ⟨true,write mid other (second.eval a b),m⟩ := by
    rw [←eq]; exact ran hx hy
  have same : write mid other (second.eval a b) = results s pair a b := order.writes sep
  rw [same] at two
  exact ⟨_,_,_,_,_,next,one,two,same⟩

theorem advances
    (site : q.code[pc]? = some (.step (.bin first dst x y) yes no))
    (found : WordProducts.followedBy? q first dst x y yes = some pair)
    (left : readArg s x = .ok a) (right : readArg s y = .ok b) :
    ∃ mid, advance graph policy ⟨q,pc,s⟩ stack m = .ok (.next ⟨q,yes,mid⟩ stack m) ∧
      advance graph policy ⟨q,yes,mid⟩ stack m = .ok (.next ⟨q,pair.finish,results s pair a b⟩ stack m) := by
  obtain ⟨_,_,_,_,_,next,one,two,_⟩ := operations (policy := policy) (m := m) found left right
  exact ⟨_,Library.advance_step site one,Library.advance_step next two⟩

theorem source_steps (typed : Typing.WellTyped graph root notes) (ready : Ready graph root notes q pc s)
    (hist : Provider.History graph policy supply q initial pc s)
    (site : q.code[pc]? = some (.step (.bin first dst x y) yes no))
    (found : WordProducts.followedBy? q first dst x y yes = some pair)
    (left : readArg s x = .ok a) (right : readArg s y = .ok b) :
    ∃ mid, advance graph policy ⟨q,pc,s⟩ stack m = .ok (.next ⟨q,yes,mid⟩ stack m) ∧
      advance graph policy ⟨q,yes,mid⟩ stack m = .ok (.next ⟨q,pair.finish,results s pair a b⟩ stack m) ∧
      Ready graph root notes q pair.finish (results s pair a b) ∧
      Provider.History graph policy supply q initial pair.finish (results s pair a b) := by
  obtain ⟨second,other,l,r,_,next,one,two,same⟩ := operations (policy := policy) (m := m) found left right
  let mid := write s dst (first.eval a b)
  change write mid other (second.eval a b) = results s pair a b at same
  have h₁ : Ready graph root notes q yes mid := Words.write_ready (f := .binary first x y) typed ready site
  have h₂ : Ready graph root notes q pair.finish (write mid other (second.eval a b)) :=
    Words.write_ready (f := .binary second l r) typed h₁ next
  rw [same] at h₂
  exact ⟨mid,Library.advance_step site one,Library.advance_step next two,h₂,.op (.op hist site one) next two⟩

end ViveProofs.Renderer.Product
