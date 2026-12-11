-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Provider.Determinism
import Vive.Compiler.Correspondence.Lexical.SmallStep.Source

/-! A functional native oracle supplies at most one response to a
    request or launch decision. It may leave some requests unanswered. -/
namespace ViveProofs.Expressions.Progress
open Vive.Core Reference Vive.Compiler.Correspondence
open Lexical (HostFrame)
private theorem same {oracle : Provider.Oracle σ} (fixed : Provider.Functional oracle) {f : HostFrame}
    (x : f.response oracle args m v s) (y : f.response oracle args m w t) : v = w ∧ s = t := by
  obtain ⟨_,a,h,_,rfl,mem⟩ := x
  obtain ⟨_,b,k,_,rfl,other⟩ := y
  obtain ⟨rfl,host⟩ := fixed h k
  exact ⟨rfl,Prod.ext (mem.trans other.symm) host⟩


theorem fixed {oracle : Provider.Oracle σ} (yes : Provider.Functional oracle) (enabled : Bool) (arbiter : Option String) :
    Lexical.SmallStep.Exclusive (.host enabled oracle arbiter) where
  call := fun a b => same (oracle := oracle) yes a.2 b.2
  choose := by
    intro grant m v s w t a b
    cases arbiter with
    | none => exact ⟨a.1.trans b.1.symm,a.2.trans b.2.symm⟩
    | some key =>
      obtain ⟨out,x,rfl,mem⟩ := a
      obtain ⟨ret,y,rfl,after_⟩ := b
      obtain ⟨rfl,host⟩ := yes x y
      exact ⟨rfl,Prod.ext (mem.trans after_.symm) host⟩

end ViveProofs.Expressions.Progress
