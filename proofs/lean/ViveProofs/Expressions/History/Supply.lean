-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.History.Process

/-! A second provider can reproduce this particular execution
    exactly when it supplies every receipt in its history.
    Only the operations reached by the path matter. -/
namespace ViveProofs.Expressions.History
open Vive.Core Reference Vive.Compiler.Correspondence
open Progress (Tape count bump Allowed Records)
open Vive.Analysis (Infinite)

def admits (o : Provider.Oracle σ) (event : Receipt σ) :=
  o event.call.leaf event.call.slots event.call.before event.prior event.call.reply event.next

def Offered (o : Provider.Oracle σ) (t : Journal σ) := ∀ i e, t i = some e → admits o e

namespace Process
variable {o u : Provider.Oracle σ} {m : Process α}

private theorem permits_ (go : m.labelled o x (some r) y) : admits o r := by
  obtain ⟨e,_,ok,h⟩ := go
  cases e <;> cases h
  exact ok

theorem offered (h : m.history o x s tape) : Offered o tape := by
  obtain ⟨r,log⟩ := h
  intro i e eq
  obtain ⟨n,_,k⟩ := log.receipt_iff.mp eq
  exact permits_ (k ▸ r.move n)

private theorem supply (go : m.labelled o x e y) (has : ∀ t, e = some t → admits u t) : m.labelled u x e y := by
  obtain ⟨call,moved,given,rfl⟩ := go
  refine ⟨call,moved,?_,rfl⟩
  cases call with
  | none => exact given
  | some c => exact has ⟨c,x.2,y.2⟩ rfl

theorem replace (run : m.history o x s t) : m.history u x s t ↔ Offered u t := by
  refine ⟨offered,?_⟩
  intro satisfies
  obtain ⟨r,log⟩ := run
  refine ⟨⟨r.state,r.marks,r.start,fun i => supply (r.move i) ?_⟩,log⟩
  intro e eq
  exact satisfies _ _ (log.receipt_iff.mpr ⟨i,rfl,eq⟩)

end Process

end ViveProofs.Expressions.History
