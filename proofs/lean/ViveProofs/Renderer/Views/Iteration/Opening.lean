-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Iteration.State
import ViveProofs.Renderer.Views.Iteration.Formula
import ViveProofs.Renderer.Views.Ordinal.Activation
import ViveProofs.Renderer.Views.Group.Preheader

/-! On a successful guard the captured C count and initialized
    local words belong to the first source ordinal. A failed
    guard proceeds directly to the original checked head. -/
namespace ViveProofs.Renderer.Views.Iteration
open Vive Core Reference Native ViewC.Group Native.ViewC.Ordinal Native.ViewC.Iteration Renderer.Views.Group
variable {p : Checked} {unit : C.TranslationUnit} {extraRule : ExternalRule p unit.definitions} {cfg : Fields p root}
    {im : Image p root sym unit cfg extraRule} {f : Member p unit.definitions}
variable {mode : Option (ViewC.Projection.Body cfg f)}
variable (typed : Core.Typing.WellTyped p root notes) (cur : Current im notes policy scope m f start pc s cs loc mode)
open C.Views.Iteration (Memo Opening)
variable {o : Opening}

include typed cur in
private theorem initial (declared : Declared f.worker.vars ms ls) (available : ∀ m ∈ ms, ViewC.Group.Preheader.Term f pc false m.initial) :
    ms.mapM (fun x => C.Views.value (C.Views.lookup f.worker.vars cs) x.initial) = some (fields ls s 0) := by
  induction declared with
  | nil => rfl
  | next h step t ih =>
    have val := calculated typed cur first h (available _ (.head _))
    have eq := (progresses (s:=s) (i:=0) step).1
    have tail := ih (List.forall_mem_cons.mp available).2
    rw [List.mapM_cons,integer val,tail]
    simp [fields,eq]

include typed cur in
theorem open_ (ready : ViewC.Iteration.Ready f pc o) (fetch : f.worker.fetch loc = some (.opening o))
    (first_ : C.Views.Control.Attached f.worker o.gate.yes pc) (fallback : C.Views.Control.Attached f.worker o.gate.no pc) :
    ∃ dst out, o.pick f.worker.vars cs = some (dst,out) ∧ (dst = o.gate.yes ∨ dst = o.gate.no) ∧
      Current im notes policy scope m f start pc s out dst mode := by
  obtain ⟨yes,no,width,guard,_,available,ls,declared⟩ := ready
  obtain ⟨k,run_⟩ := Renderer.Views.Preheader.computed typed cur guard
  cases k with
  | none =>
    have edge : o.gate.no ∈ (C.Views.Block.opening o).targets := .tail _ (.head _)
    refine ⟨o.gate.no,cs,by simp [Opening.pick,run_],.inr rfl,
      updated cur width (.refl cur.storage.physical) fallback no (cur.retain fetch edge rfl) cur.typed cur.history
        (carryExtent cur.gates fetch edge rfl) (Loans.stay fetch edge cur.pins)
        ⟨activated cur.live cur.frameWidth fetch edge ?_,Hoisted.Running.absent fetch edge rfl⟩⟩
    intro r same _ eq
    exact (r.separate (eq.symm.trans (congrArg (·.no) same.symm))).elim
  | some k =>
    have edge : o.gate.yes ∈ (C.Views.Block.opening o).targets := .head _
    have init := initial typed cur declared available
    let out := C.Views.Iteration.put f.worker.vars cs (frame ls s 0 k)
    have retain := install cur.storage.physical (frame ls s 0 k)
    refine ⟨o.gate.yes,out,by simp [Opening.pick,run_,C.Views.Iteration.initial,init,out,frame],.inl rfl,
      updated cur width retain.1 first_ yes (cur.retain fetch edge rfl) cur.typed cur.history
        (carryExtent cur.gates fetch edge rfl) (Loans.stay fetch edge cur.pins)
        ⟨activated cur.live cur.frameWidth fetch edge ?_,Hoisted.Running.absent fetch edge rfl⟩⟩
    intro r same vals _
    have decl : Declared f.worker.vars o.locals r.lanes := by simpa [vals] using r.declared
    have expr := initial typed cur decl available
    have eq := Option.some.inj (init.symm.trans expr)
    have parsed := r.parsed
    rw [same] at parsed
    obtain ⟨x,y,proof⟩ := Renderer.Views.Ordinal.opened typed cur guard (Renderer.Views.Preheader.entered run_) parsed
    refine ⟨x,y,k,proof,fun _ => ?_⟩
    simpa [frame,eq,out] using retain.2

end ViveProofs.Renderer.Views.Iteration
