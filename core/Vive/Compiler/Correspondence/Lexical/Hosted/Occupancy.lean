-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Provider.Execution
import Vive.Compiler.Correspondence.Lexical.Hosted.Reply
import Vive.Core.Reference.Typing.Arguments

/-! The ordinary provider frame contract entails the lexical host
    premise. Incoming words and vacancies inhabit the declared frame,
    and selected live outputs retain their declared word shape. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.Reference Region.Reference
namespace HostFrame

open FrameOccupancy Composition

private theorem identified (h : identify d = some f) :
    f.formals = WordRole.ofProc d ∧ ∀ x ∈ d.args, x.ty = .word := by
  unfold identify at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i checked
  cases h
  exact ⟨rfl,fun x h => eq_of_beq (List.all_eq_true.mp checked x h)⟩

private theorem initial_size {d : Proc} {ws : Packet} (h : ws.length = d.args.length) : (initial (WordRole.ofProc d) ws).size = d.args.length := by
  simp [initial,WordRole.ofProc,h]

private theorem inputAt {i : Nat} {a : Slot} {d : Proc} {ws : Packet} (h : ws.length = d.args.length) (loc : d.args[i]? = some a) :
    (initial (WordRole.ofProc d) ws)[i]? = some (if a.live then some (Value.word ws[i]!) else none) := by
  obtain ⟨idx,rfl⟩ := List.getElem?_eq_some_iff.mp loc
  have val : i < ws.length := h.symm ▸ idx
  rw [getElem?_pos (initial (WordRole.ofProc d) ws) i (by rwa [initial_size h])]
  simp [initial,WordRole.ofProc,val]

theorem inputs {ws : Packet} (h : identify d = some f) (size : ws.length = f.formals.length) :
    Composition.Inputs records d (initial f.formals ws) := by
  obtain ⟨eq,types⟩ := identified h
  rw [eq]
  have n : ws.length = d.args.length := by simpa [eq,WordRole.ofProc] using size
  have word {i : Nat} {a : Slot} (idx : d.args[i]? = some a) := types a (List.mem_of_getElem? idx)
  refine ⟨initial_size n,?_,?_,?_⟩
  · intro i a hit
    rw [inputAt n hit]
    cases a.live <;> rfl
  · intro i a hit _ ty
    rw [word hit] at ty
    cases ty
  · intro i a hit live
    refine ⟨.word ws[i]!,?_,?_⟩
    · simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,inputAt n hit,live]
    · rw [word hit]; exact .word

theorem typed_of_parameters {out : Effect} (h : identify d = some f) (held : Typed.Parameters records d (d.liveOnExit out.ok) out.slots) : f.typed out := by
  obtain ⟨eq,types⟩ := identified h
  rcases f with ⟨symbol,formals⟩
  change formals = _ at eq
  subst formals
  intro i
  have fit : i.val < d.args.length := by simpa [WordRole.ofProc] using i.isLt
  let slot := d.args[i.val]
  have loc : d.args[i.val]? = some slot := by simp [slot,fit]
  have word : slot.ty = .word := types _ (List.getElem_mem fit)
  have live : ((WordRole.ofProc d)[i.val]).live out.ok = d.liveOnExit out.ok slot := by
    cases out.ok <;> simp [WordRole.ofProc,WordRole.live,Proc.liveOnExit,slot]
  rw [live]
  cases edge : d.liveOnExit out.ok slot with
  | true =>
    obtain ⟨val,hv,form⟩ := (held _ _ loc).get edge
    rw [word] at form
    cases form
    simp [hv,agrees]
  | false =>
    have vacant := (held _ _ loc).present.trans edge
    cases h : out.slots[i.val]! <;> simp_all [agrees]

theorem typed_of_outputs {out : Effect} (h : identify d = some f) (held : Outputs records d args out.ok out.slots) : f.typed out :=
  typed_of_parameters h (Typed.output_parameters held)

theorem conforms_of_supplies (all : Provider.Supplies p oracle (Composition.Supply p.records)) : conforms p oracle := by
  intro n f key ws m state out z size ran
  obtain ⟨q,found,typed⟩ := selected key
  exact typed_of_outputs typed (all n q _ found (leaf typed) _ m state out z ran (inputs typed size))

end HostFrame

end Vive.Compiler.Correspondence.Lexical
