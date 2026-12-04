-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.History.Text
import ViveProofs.Expressions.Classification

/-! Full native histories of infinite lexical and compiled executions.

    `compiled_iff` compares a captured source program and the selected
    worker under a given oracle. `replacement` identifies the receipts
    needed to reproduce a history on another deployment. A pure
    counterexample admits exactly the empty history. -/
namespace ViveProofs.Expressions.History
open Vive.Core Reference Vive.Compiler.Correspondence
open Progress (Tape count bump Allowed Records)
open Vive.Analysis (Infinite)

open Region.Reference (World)
open Classification (Counterexample)
open Lexical.Termination.Replay (inputs)

variable {o : Provider.Oracle σ} {w : World σ} {en nominal : Bool} {t : Journal σ}
    {α : Type} {p : α → Lexical.Borrowed.Program} {src : Result α} {fmt : α → Lexical.Encoding}

theorem counterexample (h : Counterexample read_ name) :
    Captured read_ name en policy o (inputs h.args) w t ↔ t = entries [] := by
  obtain ⟨model,read,_,_⟩ := h.verified
  have infinite (plan : Journal σ) : Lexical.SmallStep.Diverges (Source.run (model.serial policy) en none (replay o plan))
      name (inputs h.args) (w.1,w.2,0) := by
    obtain ⟨_,hit,run⟩ := h.source (enabled := en) (policy := policy) (oracle := replay o plan) (world := (w.1,w.2,0))
    cases Except.ok.inj (read.symm.trans hit)
    exact run
  simp only [Captured,read,Except.ok.injEq,exists_eq_left',Source.precise]
  constructor
  · intro min
    funext i
    cases e : t i with
    | none => simp [entries]
    | some a => exact (min.2 i (by simp [e]) (infinite _)).elim
  · rintro rfl
    exact ⟨infinite _,by simp [entries]⟩

theorem silent (h : Counterexample (src.map p) name) (c : Views.Translation p src built name target en nominal fmt)
    (native : en → Lexical.HostFrame.conforms c.graph o) :
    Compiled built target policy o (inputs h.args) w t ↔ t = entries [] :=
  (compiled_iff c h.verified.accepted native).symm.trans (counterexample h)

end ViveProofs.Expressions.History
