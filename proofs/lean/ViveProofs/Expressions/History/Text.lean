-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.History.Forms
import ViveProofs.Expressions.History.Selected
import ViveProofs.Expressions.History.Supply
import ViveProofs.Expressions.HostContracts

/-! Complete native histories start in a lexical program read from
    the supplied documents. Every receipt identifies the leaf, its
    prepared slots and memory, both host states, and the returned
    effect. A finite list describes a computation that eventually
    continues silently. A stream describes infinitely many replies. -/
namespace ViveProofs.Expressions.History
open Vive.Core Reference Vive.Compiler.Correspondence
open Progress (Tape count bump Allowed Records)
open Vive.Analysis (Infinite)

open Lexical.Borrowed (Actuals)
open Region.Reference (World)

def Captured (src : Result Lexical.Borrowed.Program) (name : String) (enabled : Bool) (policy : RunPolicy)
    (o : Provider.Oracle σ) (xs : Actuals) (w : World σ) (t : Journal σ) :=
  ∃ p, src = .ok p ∧ Source.history (p.serial policy) enabled none o name xs w t

def Compiled (build : Result Checked) (target : String) (policy : RunPolicy) (o : Provider.Oracle σ)
    (xs : Actuals) (w : World σ) (t : Journal σ) :=
  ∃ input g names q, build = .ok input ∧ input.prepareRoots target = .ok (g,names) ∧
    g.findProc? target = some q ∧ Physical.history g policy o (Progress.entry q xs w.1 w.2) t

variable {o u : Provider.Oracle σ} {policy : RunPolicy} {w : World σ} {en nominal : Bool} {t : Journal σ}
    {α : Type} {p : α → Lexical.Borrowed.Program} {src : Result α} {fmt : α → Lexical.Encoding}

theorem source_histories : Protocol.source read_ name en policy o xs w .diverges ↔ ∃ t, Captured read_ name en policy o xs w t := by
  constructor
  · rintro ⟨p,decl,d⟩
    obtain ⟨t,run⟩ := (Source.all (p := p.serial policy) (enabled := en) (arbiter := none) (o := o)).mp d
    exact ⟨t,p,decl,run⟩
  · rintro ⟨t,p,decl,run⟩
    exact ⟨p,decl,Source.all.mpr ⟨_,run⟩⟩

theorem admits_iff (original : Captured read_ name en policy o xs w t) :
    Captured read_ name en policy u xs w t ↔ Offered u t := by
  obtain ⟨p,decl,run⟩ := original
  simp only [Captured,decl,Except.ok.injEq,exists_eq_left']
  exact Process.replace run

theorem compiled_iff (c : Views.Translation p src built name target en nominal fmt)
    (input : Execution.Accepted (src.map p) name xs nominal) (native : en → Lexical.HostFrame.conforms c.graph o) :
    Captured (src.map p) name en policy o xs w t ↔ Compiled built target policy o xs w t := by
  simp only [Captured,Compiled,c.original,c.built,Except.ok.injEq,exists_eq_left']
  simp [-Checked.findProc?_eq,c.selected,c.lexical.selected]
  exact selected c.lexical ((Execution.accepted_iff c).mp input) native

theorem hosted_iff {p : Clients.Sources → Lexical.Borrowed.Program} {fmt : Clients.Sources → Lexical.Encoding}
    (c : Views.Translation p read_ built name target true nominal fmt) (native : HostContracts.Covers c.front c.graph)
    (input : Execution.Accepted (read_.map p) name xs nominal) (provided : HostContracts.Conforms read_ o) :
    Captured (read_.map p) name true policy o xs w t ↔ Compiled built target policy o xs w t :=
  compiled_iff c input (fun _ => native.physical c.resolved provided)

theorem replacement (left : Views.Translation p src built name k en nominal fmt)
    (right : Views.Translation p src other name l en nominal fmt)
    (valid : Execution.Accepted (src.map p) name xs nominal)
    (before : en → Lexical.HostFrame.conforms left.graph o) (after_ : en → Lexical.HostFrame.conforms right.graph u)
    (run : Compiled built k policy o xs w t) : Compiled other l policy u xs w t ↔ Offered u t :=
  (compiled_iff right valid after_).symm.trans (admits_iff ((compiled_iff left valid before).mpr run))

theorem alternatives : Protocol.source read_ name en policy o xs w .diverges ↔
    (∃ calls, Captured read_ name en policy o xs w (entries calls)) ∨
    (∃ calls, Captured read_ name en policy o xs w (stream calls)) := by
  rw [source_histories]
  constructor
  · rintro ⟨t,p,decl,run⟩
    rcases form (ordered run) with ⟨calls,rfl⟩|⟨calls,rfl⟩
    · exact .inl ⟨calls,p,decl,run⟩
    · exact .inr ⟨calls,p,decl,run⟩
  · rintro (⟨calls,h⟩|⟨calls,h⟩) <;> exact ⟨_,h⟩

end ViveProofs.Expressions.History
