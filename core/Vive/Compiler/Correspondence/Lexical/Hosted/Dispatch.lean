-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Interactions
import Vive.Compiler.Correspondence.Lexical.Hosted.Inputs
import Vive.Compiler.Correspondence.Lexical.Hosted.Output

/-! A native request and the selected foreign instruction use the
    same symbol and initial slots. Its host effect determines both
    the source response and the resumed physical activation. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.Reference Region.Reference
namespace HostFrame

private def modes (f : HostFrame) := [f.mode true,f.mode false]

private theorem deliver {s : Lexical.State} {f : HostFrame} {q : CheckedProc} {args : List Nat} (seen : s.Valid v slots q.decl.slots.length)
    (ok : ∀ i ∈ args, i < q.decl.slots.length) (size : args.length = f.formals.length)
    (valid : f.typed out) :
    receipt q (modes f) (f.continuation s args yes no) v (some (f.packet out)) y
      (answerTo (Machine.Frame.save ⟨q,pc,slots⟩ args [] yes no) (.returned out.ok out.slots) y) := by
  have either : f.mode out.ok ∈ modes f := by cases out.ok <;> simp [modes]
  refine ⟨f.mode out.ok,either,mode_fits f out,_,continued seen valid ok size,?_⟩
  simp only [continuation,mode_ok]
  rfl

def interaction (w : Worker) (pc : Nat) (s : Lexical.State) (f : HostFrame) (ts : Terms) :
    Result (Interaction w pc s (.foreign f) ts) := do
  match site : w.proc.code[pc]? with
  | some (.step (.call target tys args []) yes no) =>
    if can : w.imports.native target = some f ∧ ∀ i ∈ args, i < w.proc.decl.slots.length then
      let prep ← prepare s f.formals args ts
      return ⟨modes f,continuation f s args yes no,fun {σ} {α} {oracle} {k} {meaning} {p} {policy}
        {calls} {v} {slots} {world} _ _ {probe} agree seen rest => by
        let initial := Machine.Frame.mk w.proc pc slots
        have loc : initial.proc.code[initial.pc]? = some (.step (.call target tys args []) yes no) := site
        have gather := prep.down.gather seen
        obtain ⟨⟨q,selected,leaf⟩,typed,source⟩ := agree.native can.1
        have shape : (ts.eval v).length = f.formals.length := by simp [Terms.eval,prep.down.values]
        have signal := (agree.signals.native (args := ts.eval v) (w := world) can.1).trans (probe.tested loc gather).symm
        refine Follows.ask (P := receipt _ _ _ v) (k := k) signal (.foreign can.1 shape) (fun h => h) ?_ ?_ rest
        · rintro ans ⟨m,z⟩ hit
          obtain ⟨_,out,ran,live,rfl,rfl⟩ := (source _ _ _ _).mp hit
          have called := Invoked.external (calls := calls) selected leaf ran
          exact ⟨_,called.step loc gather,deliver seen can.2 prep.down.places live⟩
        · intro tr next step
          obtain ⟨rfl,_,_,run,rfl⟩ := Region.Reference.invoked loc gather step
          cases run with
          | internal found local_ h => cases Except.ok.inj (found.symm.trans selected); rw [leaf] at local_; cases local_
          | external found native h =>
            cases Except.ok.inj (found.symm.trans selected)
            cases Option.some.inj (native.symm.trans leaf)
            have live := typed shape h
            refine ⟨rfl,_,_,?_,deliver seen can.2 prep.down.places live⟩
            exact (source _ _ _ _).mpr ⟨shape,_,h,live,rfl,rfl⟩⟩
    throw s!"expected host symbol '{f.symbol}' and its declared word frame"
  | _ => throw s!"expected a host call at PC {pc}"

end HostFrame

end Vive.Compiler.Correspondence.Lexical
