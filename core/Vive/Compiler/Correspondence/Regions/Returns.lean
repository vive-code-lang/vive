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

theorem Span.call (site : f.proc.code[f.pc]? = some (.step (.call name ts args windows) y no))
    (prep : prepareCall f.slots args windows = .ok (some (inputs,parents)))
    (found : findProc p name = .ok callee) (ordinary : callee.decl.nativeLeaf.isSome = false)
    (effect : Library.Returns p policy fuel (frame callee inputs) m ok out after)
    (restore : ∀ slots, Library.Prefix out slots → restoreArgs (moveArgs f.slots args) args (restoreParents parents slots) = resumed) :
    ∃ steps ≤ fuel+1, Span p policy steps (.next f ks m) (.next
      { f with pc := if ok then y else no, slots := resumed } ks after) := by
  obtain ⟨returned,done,pref⟩ := effect
  let saved : Continuation := ⟨{f with slots:=moveArgs f.slots args},args,parents,y,no⟩
  have first : advance p policy f ks m = .ok (.next (frame callee inputs) (saved::ks) m) := by
    simp [advance,site,prep,found,ordinary,saved,bind,Except.bind,Pure.pure,Except.pure]
  obtain ⟨n,bound,span⟩ := Span.returned done saved ks
  rw [←restore _ pref]
  exact ⟨n+1,by omega,.next first span⟩

theorem Span.invoke (w : Library.Worker p proof)
    (site : f.proc.code[f.pc]? = some (.step (.call w.name ts args []) y no))
    (passed : (args.map fun i => f.slots[i]!).toArray = inputs)
    (effect : Library.Returns p policy fuel (frame w.proc inputs) m ok out after)
    (enough : args.length ≤ out.size) :
    ∃ steps ≤ fuel+1, Span p policy steps (.next f ks m) (.next
      { f with pc := if ok then y else no, slots := restoreArgs (moveArgs f.slots args) args out } ks after) := by
  have prep : prepareCall f.slots args [] = .ok (some (inputs,[])) := by rw [←passed]; rfl
  exact Span.call site prep w.found w.ordinary effect (fun _ pref => pref.restore enough)

end Vive.Compiler.Correspondence.Region.Reference
