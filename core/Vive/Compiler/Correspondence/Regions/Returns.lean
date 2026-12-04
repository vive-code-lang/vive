-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Regions.Reference
import Vive.Core.Reference.Library.Call

/-! Lift a checked callee's functional return into the bounded
    physical span ending at the caller's selected continuation. -/
namespace Vive.Compiler.Correspondence.Region.Reference
open Core Core.Reference Machine ParallelReturn

theorem Span.returned (done : exec p policy fuel f ks m = .ok (.returned ok slots,after))
    (saved : Continuation) (tail : List Continuation) :
    ∃ steps ≤ fuel, Span p policy steps (.next f (ks ++ saved :: tail) m)
      (.next (resumeCaller saved ok slots) tail after) := by
  induction fuel generalizing f ks m with
  | zero => contradiction
  | succ fuel ih =>
    obtain ⟨next,ran,rest⟩ := Result.bind_ok done
    have lift_ := advance_with_caller p policy f ks m saved tail
    simp only [ran,Except.map] at lift_
    cases next with
    | stop out state =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj rest)
      exact ⟨1,by omega,.next lift_ .nil⟩
    | next g ps mid =>
      obtain ⟨n,bound,route⟩ := ih rest
      exact ⟨n+1,by omega,.next lift_ route⟩

theorem Span.invoke (w : Library.Worker p proof)
    (site : f.proc.code[f.pc]? = some (.step (.call w.name ts args []) y no))
    (passed : (args.map fun i => f.slots[i]!).toArray = inputs)
    (effect : Library.Returns p policy fuel (frame w.proc inputs) m ok out after)
    (enough : args.length ≤ out.size) :
    ∃ steps ≤ fuel+1, Span p policy steps (.next f ks m) (.next
      { f with pc := if ok then y else no, slots := restoreArgs (moveArgs f.slots args) args out } ks after) := by
  obtain ⟨returned,done,pref⟩ := effect
  let saved : Continuation := ⟨{f with slots:=moveArgs f.slots args},args,[],y,no⟩
  have prep : prepareCall f.slots args [] = .ok (some (inputs,[])) := by rw [←passed]; rfl
  have first : advance p policy f ks m = .ok (.next (frame w.proc inputs) (saved::ks) m) := by
    simp [advance,site,prep,w.found,w.ordinary,saved,bind,Except.bind,Pure.pure,Except.pure]
  obtain ⟨n,bound,span⟩ := Span.returned done saved ks
  rw [←pref.restore enough]
  exact ⟨n+1,by omega,.next first span⟩

end Vive.Compiler.Correspondence.Region.Reference
