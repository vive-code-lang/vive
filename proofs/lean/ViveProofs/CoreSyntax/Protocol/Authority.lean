-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Protocol.Signature

/-! Recognition of the entry and both return authorities at the
    production capability reader. Each boundary consumes precisely
    its written markers up to permutation. -/
namespace ViveProofs.CoreSyntax.Protocol
open Vive.Source (Signature)
open Vive.Core.IR (Grants CapabilityFrame)
open Vive.Std (Library)
open Vive.Std.Primitives (grants)
open Vive.Frontend (parseCapabilities)
open Header (bind_iff)

def Authority (imports : List Library) (s : Signature) (f : CapabilityFrame) :=
  Written imports (incoming s) f.entry ∧ Written imports (outgoing s s.ok) f.yes ∧ Written imports (outgoing s s.err) f.no

private theorem empty (libs : List Library) : grants libs [] = .ok {} := by
  apply written
  exact ⟨.refl [],by simp [Required,Available,need,channel]⟩

private def collect (libs : List Library) (entry yes no : List String) : Except String CapabilityFrame := do
  return ⟨←grants libs entry,←grants libs yes,←grants libs no⟩

private def pick (libs : List Library) (entry yes no : List String) : Except String CapabilityFrame := do
  if entry.isEmpty && yes.isEmpty && no.isEmpty then return {}
  collect libs entry yes no

private theorem pick_eq : pick libs args yes no = collect libs args yes no := by
  unfold pick
  split
  · rename_i h
    simp only [Bool.and_eq_true,List.isEmpty_iff] at h
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := h
    simp [collect,empty,bind,Except.bind,pure,Except.pure]
  · rfl

private theorem read (s : Signature) : parseCapabilities libs s = collect libs (incoming s) (outgoing s s.ok) (outgoing s s.err) := by
  change pick libs (incoming s) (signs (s.exitFields s.ok)) (signs (s.exitFields s.err)) = _
  rw [pick_eq,exit_fields,exit_fields]

theorem capabilities_iff (s : Signature) : parseCapabilities libs s = .ok f ↔ Authority libs s f := by
  rw [read]
  simp only [collect,bind_iff,pure,Except.pure,Except.ok.injEq,Authority,incoming,outgoing,grants_iff (signs_only _)]
  constructor
  · rintro ⟨_,a,_,b,_,c,rfl⟩; exact ⟨a,b,c⟩
  · rintro ⟨a,b,c⟩; exact ⟨_,a,_,b,_,c,rfl⟩

theorem Authority.imported (a : Authority libs s f) : Required libs f.entry ∧ Required libs f.yes ∧ Required libs f.no :=
  ⟨a.1.2,a.2.1.2,a.2.2.2⟩

theorem Authority.success (a : Authority libs s f) (ok : Lexical s) (inherit_ : s.ok.inheritEntry = true)
    (extra : signs s.ok.fields = []) : f.yes = f.entry := by
  have eq := a.2.1.1
  rw [inherited ok,if_pos inherit_,extra,List.append_nil] at eq
  exact exact_identity.mp (eq.symm.trans a.1.1)

theorem Authority.refusal (a : Authority libs s f) (ok : Lexical s) (inherit_ : s.err.inheritEntry = true)
    (extra : signs s.err.fields = []) : f.no = f.entry := by
  have eq := a.2.2.1
  rw [inherited ok,if_pos inherit_,extra,List.append_nil] at eq
  exact exact_identity.mp (eq.symm.trans a.1.1)

end ViveProofs.CoreSyntax.Protocol

