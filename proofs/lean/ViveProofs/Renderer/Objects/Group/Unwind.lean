-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Objects.Group.States
import Vive.Core.Reference.ReleaseProof

namespace ViveProofs.Renderer.Objects.Group
open Vive Core Reference Native ObjectC.Group
open C.Objects.Group (unwind)
variable {root sym : String} {p : Checked} {u : C.TranslationUnit} {im : Image p root sym u}

/-- A reached fault site selects the original C tokens of its
    signed return, possibly by a direct jump. Its cleanup actions
    resolve to emitted functions and preserve the byte table. -/
theorem faultSite (im : Image p root sym u) (present : f ∈ im.all) (taken : ProcFlow.Visited f.proc.code pc)
    (at_ : f.proc.code[pc]? = some .fault) : C.Objects.Group.Exits f.worker (C.label pc) .fault := by
  obtain ⟨_,found,match_⟩ := im.site present taken at_ (by intro h; cases h)
  cases match_ with
  | fault _ => exact C.Objects.Group.exits found
  | atom _ h =>
    cases h with | plain bad => unfold ObjectC.Machine.plain at bad; split at bad <;> contradiction

/-- Every caller of a signed worker reaches a parsed negative
    handler, disposes its inert objects and returns -1. -/
theorem Stack.unwinds (st : Stack im notes policy base m f init ks ls) (signed : f.worker.signed)
    (values : C.Objects.Machine.Slots) :
    im.top.worker.signed ∧ ∃ out, unwind values m.regions ls = .fault out m.regions := by
  induction st generalizing values with
  | root => exact ⟨signed,values,rfl⟩
  | push e _ _ _ _ _ ih =>
    simp only [unwind,saved,signed,↓reduceIte]
    exact ih (e.propagates signed) _

theorem fault (st : Stack im notes policy base m f init ks ls) (signed : f.worker.signed)
    (ins : f.proc.code[pc]? = some .fault) :
    ∃ next, Machine.advance p policy ⟨f.proc,pc,s⟩ ks m = .ok next ∧
      Together im notes policy base next (unwind c m.regions ls) := by
  obtain ⟨top,_,end_⟩ := st.unwinds signed c
  let frame := Machine.Frame.mk f.proc pc s
  obtain ⟨entries,account⟩ := Destruction.stack_accounts (frame :: ks.map (·.caller))
  obtain ⟨message,actual⟩ := Destruction.fault_inventory p policy frame ks m ins account
  exact ⟨_,actual,by rw [end_]; exact .fault top⟩

end ViveProofs.Renderer.Objects.Group
