-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Bridge
import Vive.Compiler.Correspondence.Lexical.FrameTransfer

/-! The selected caller may pass through an internal procedure to
    perform its pending source request. Transfer the caller's places
    into that frame and recover the appropriate continuation after
    the nested execution, including its exact world and slot values. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.Reference
open Region.Reference (Invoked answerTo saved World)

private def via (w : Worker) (pc : Nat) (s : State) (key : Request) (ts : Terms)
    {name : String} {sig : Profile} {q : CheckedProc} {args : List Nat}
    (loc : w.proc.code[pc]? = some (.step (.call name types args []) yes no))
    (imp : w.imports key = some sig) (known : sig.routes name = some q)
    (ready : FrameTransfer.ready w.proc.decl.slots.length q args)
    (b : Bridge {w with proc := q} (FrameTransfer.enter q s args) key ts) : Interaction w pc s key ts := by
  let dest := fun mode => Node.here (if (b.out mode).flag then yes else no)
    (FrameTransfer.resume (s.reply [] [] mode) args (b.out mode).state)
  refine ⟨b.modes,dest,?_⟩
  intro σ α oracle k meaning p policy calls v slots world post cost a valid more
  let f := Machine.Frame.mk w.proc pc slots
  let outer := saved f args [] yes no
  let physical := FrameTransfer.actuals slots args
  have site : f.proc.code[f.pc]? = some (.step (.call name types args []) yes no) := loc
  have input := FrameTransfer.entered ready valid
  have sent {stop val} {x : World σ} (h : b.returns v val stop) : receipt w.proc b.modes dest v val x (answerTo outer stop x) := by
    obtain ⟨r,hit,fit,ret,seen,rfl⟩ := h
    exact ⟨r,hit,fit,_,FrameTransfer.resumed ready (valid.receive fit) seen,rfl⟩
  refine Follows.ask (P := receipt w.proc b.modes dest v) (k := k) (fun h => h) ?_ ?_ more
  · intro val x accept
    obtain ⟨stop,ran,out⟩ := b.forward a input accept
    have seen : Invoked p oracle calls name physical world stop x := (a.routes imp known).mpr ran
    exact ⟨_,seen.step site FrameTransfer.prepare,sent out⟩
  · intro tr y step
    obtain ⟨rfl,stop,x,seen,rfl⟩ := Region.Reference.invoked site FrameTransfer.prepare step
    obtain ⟨val,accept,out⟩ := b.backward a input ((a.routes imp known).mp seen)
    exact ⟨rfl,val,x,accept,sent out⟩

def Interaction.explore (w : Worker) (pc : Nat) (s : State) (key : Request) (ts : Terms) :
    Result (Interaction w pc s key ts) := do
  match loc : w.proc.code[pc]?, imp : w.imports key with
  | some (.step (.call name _ args []) ..), some sig =>
    if sig.symbol != name then
      match h : sig.routes name with
      | none => throw s!"expected '{sig.symbol}', found '{name}'"
      | some q =>
        if ok : FrameTransfer.ready w.proc.decl.slots.length q args then
          let bridge ← Bridge.read {w with proc := q} (FrameTransfer.enter q s args) key ts
          return via w pc s key ts loc imp h ok bridge
        throw s!"could not prepare adapter '{name}'"
    read w pc s key ts
  | _,_ => read w pc s key ts

end Vive.Compiler.Correspondence.Lexical
