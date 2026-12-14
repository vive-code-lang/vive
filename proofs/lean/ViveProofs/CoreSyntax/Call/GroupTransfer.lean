-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Call.Installation
import ViveProofs.CoreSyntax.Layouts.Cuts

/-! A source cut with a named group enters the frontend with its
    exact label, mode, target, expanded members and original suffix.
    A call with no writeback lowers to a single structured invocation. -/
namespace ViveProofs.CoreSyntax.Call.Supplied
open Vive.Source (SuppliedCall)
open Vive.Core (Line Proc)
open Vive.Core.Check (Continuation)
open Vive.Core.Syntax (appendSupplied emitInvocation)
open Vive.Frontend.Layouts (bindingLines supplied? arguments)
open Header (bind_iff)
open Layouts (Produced Segments)
open Layouts.Cuts (Item)
open Schemas (Collection)

theorem members_iff (schemas : Collection ms fs.layouts) :
    supplied? fs ns label ws = .ok (some c) ↔
    c.label = label ∧ ∃ rest pre, ws = c.mode.word :: c.target :: rest ∧
      Cut Layouts.operand rest pre c.suffix ∧
      pre.any (·.startsWith "%") ∧ Segments (Item fs ns) pre c.args := by
  simp only [Layouts.supplied_iff,Produced,Layouts.Cuts.bindArguments_iff schemas]

theorem installed (src : (ln : Vive.Source.Line).content = .text words)
    (shape : Vive.Source.statement words = (label,ws)) (parsed : Produced fs ns label ws c) :
    bindingLines fs ns ln = .ok {ln with content := .supplied c} := by
  have found : (words.drop 2).any (Vive.Source.hasMarker · '%') := by
    obtain ⟨_,rest,pre,rfl,cut,has,_⟩ := parsed
    rw [←Body.parts shape,cut.source]
    cases label <;> simp [Vive.Source.hasMarker,has]
  simp [bindingLines,src,Vive.Source.Line.words,Vive.Source.Instruction.words,shape,Layouts.hasFrameMarker_eq,found,
    Layouts.supplied_iff.mpr parsed,bind,Except.bind,pure,Except.pure]

theorem inference (src : (ln : Vive.Source.Line).content = .supplied c)
    (value : Forwarding.Binding c.inputs args) (caller : Vive.Frontend.Layouts.Caller) :
    caller.calls (arguments ln) = [(c.target,args)] := by
  rw [arguments,src]
  exact Layouts.Rules.direct (direct c.mode) caller value

def shared : Continuation → Continuation
  | .target both => .branch both both
  | edge => edge

def edges : List String → List String
  | ["->",both] => ["->",both,both]
  | suffix => suffix

theorem edges_iff : Continuation.parse (edges ws) = .ok out ↔ ∃ e, ws = e.words ∧ out = shared e := by
  constructor
  · intro read
    unfold edges at read
    split at read
    · rename_i n
      cases read; exact ⟨.target n,rfl,rfl⟩
    · rename_i no
      have eq := continuation_iff.mp read
      refine ⟨out,eq,?_⟩
      cases out <;> try rfl
      exact (no _ eq).elim
  · rintro ⟨e,rfl,rfl⟩; cases e <;> rfl

def sent (c : SuppliedCall) (edge : Continuation) : Vive.Source.Invocation :=
  ⟨c.target,⟨some (explicitSlots c.args),grants c.args⟩,shared edge⟩

theorem ordinary_iff (no : "=>" ∉ c.args) :
    appendSupplied p ln c = .ok q ↔ ∃ e, c.suffix = e.words ∧
      q = {p with body := p.body.push {ln with content := .invoke (sent c e)}} := by
  have plain_ : c.args.contains "=>" = false := by simpa using no
  unfold appendSupplied
  simp only [plain_,Bool.false_eq_true,if_false]
  change (do let row ← emitInvocation ln c.target c.inputs (edges c.suffix)
             return ({p with body := p.body.push row} : Proc)) = Except.ok q ↔ _
  unfold emitInvocation
  simp only [bind_assoc,pure_bind]
  rw [Header.bind_iff]
  simp only [edges_iff,pure,Except.pure,Except.ok.injEq,SuppliedCall.inputs,explicit]
  constructor
  · rintro ⟨_,⟨edge,words,rfl⟩,rfl⟩; exact ⟨_,words,rfl⟩
  · rintro ⟨edge,words,rfl⟩; exact ⟨_,⟨_,words,rfl⟩,rfl⟩

end ViveProofs.CoreSyntax.Call.Supplied
