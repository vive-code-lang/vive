-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Call

/-! Lift a checked callee's functional return into the bounded
    physical span ending at the caller's selected continuation. -/
namespace Vive.Core.Reference.Machine

theorem Span.call (site : f.proc.code[f.pc]? = some (.step (.call name ts args windows) y no))
    (prep : prepareCall f.slots args windows = .ok (some (inputs,parents)))
    (found : findProc p name = .ok callee) (ordinary : callee.decl.nativeLeaf.isSome = false)
    (effect : Library.Returns p policy fuel (frame callee inputs) m ok out after)
    (restore : ∀ slots, Library.Prefix out slots → restoreArgs (moveArgs f.slots args) args (restoreParents parents slots) = resumed) :
    ∃ steps ≤ fuel+1, Span p policy steps (.next f ks m) (.next
      { f with pc := if ok then y else no, slots := resumed } ks after) := by
  obtain ⟨returned,done,pref⟩ := effect
  obtain ⟨n,bound,path⟩ := Span.completed done (f.save args parents y no :: ks)
  rw [←restore _ pref]
  exact ⟨n+1+1,by omega,.next (advance_call site prep found ordinary) path⟩

theorem Span.invoke (w : Library.Worker p proof)
    (site : f.proc.code[f.pc]? = some (.step (.call w.name ts args []) y no))
    (passed : (args.map fun i => f.slots[i]!).toArray = inputs)
    (effect : Library.Returns p policy fuel (frame w.proc inputs) m ok out after)
    (enough : args.length ≤ out.size) :
    ∃ steps ≤ fuel+1, Span p policy steps (.next f ks m) (.next
      { f with pc := if ok then y else no, slots := restoreArgs (moveArgs f.slots args) args out } ks after) := by
  have prep : prepareCall f.slots args [] = .ok (some (inputs,[])) := by rw [←passed]; rfl
  exact Span.call site prep w.found w.ordinary effect (fun _ pref => pref.restore enough)

end Vive.Core.Reference.Machine
