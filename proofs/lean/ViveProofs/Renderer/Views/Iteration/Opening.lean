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

open C.Views.Iteration (bindName)
variable {names : Homes} {env : C.Scalar.Lookup}

private theorem Supplied.bind (h : Supplied names env entry 0 key) (v : ViewC.Iteration.Field) (name : String) :
    Supplied (bindName names name v.lane?) (bindName env name (some (C.Views.integerCell (evaluated entry 0 v)))) entry 0 key := by
  intro x found
  by_cases eq : key = .outer (.name name)
  · simp only [bindName,eq,↓reduceIte] at found
    cases v <;> cases found
    simp [Workers.WordVal,Eval,C.Scalar.Expr.eval,bindName,eq,C.Views.integerCell,evaluated]
  · simp only [bindName,eq,↓reduceIte] at found
    simpa [Workers.WordVal,Eval,C.Scalar.Expr.eval,bindName,eq] using h x found

private theorem initialized (declared : Declarations names ms ls)
    (ok : ∀ k ∈ inputs ms, Supplied names env s 0 k) :
    C.Views.Iteration.values env ms = some (fields ls s 0) := by
  induction declared generalizing env with
  | nil => rfl
  | next term step _ ih =>
    obtain ⟨head,rest⟩ := List.forall_mem_append.mp ok
    have val := evaluate term head
    have tail := ih (fun k mem => (rest k mem).bind _ _)
    have eq := (progresses (s:=s) (i:=0) step).1
    simp [C.Views.Iteration.values,integer val,tail,fields,←eq]

include typed cur in
private theorem initial (declared : Declared f.worker.vars ms ls)
    (available : ∀ key ∈ ViewC.Iteration.operands f.worker.vars ms, ViewC.Group.Preheader.Term f pc false (.load key)) :
    C.Views.Iteration.values (C.Views.lookup f.worker.vars cs) ms = some (fields ls s 0) := by
  apply initialized declared
  intro key member x hit
  obtain ⟨_,at_,_⟩ := Option.bind_eq_some.mp hit
  have term := available key (List.mem_filter.mpr ⟨member,by simp [at_]⟩)
  exact supplied typed cur first term x hit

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
      updated cur width (.refl cur.storage.physical) fallback no (cur.retain fetch edge rfl) cur.trace
        (Loans.stay fetch edge cur.pins)
        (activated cur.live cur.frameWidth fetch edge ?_)⟩
    intro r same _ eq
    exact (r.separate (eq.symm.trans (congrArg (·.no) same.symm))).elim
  | some k =>
    have edge : o.gate.yes ∈ (C.Views.Block.opening o).targets := .head _
    have init := initial typed cur declared available
    let out := C.Views.Iteration.put f.worker.vars cs (frame ls s 0 k)
    have retain := install cur.storage.physical (frame ls s 0 k)
    refine ⟨o.gate.yes,out,by simp [Opening.pick,run_,C.Views.Iteration.initial,init,out,frame],.inl rfl,
      updated cur width retain.1 first_ yes (cur.retain fetch edge rfl) cur.trace
        (Loans.stay fetch edge cur.pins)
        (activated cur.live cur.frameWidth fetch edge ?_)⟩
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
