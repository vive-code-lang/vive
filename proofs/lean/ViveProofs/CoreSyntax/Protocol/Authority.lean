-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Protocol.Signature

/-! Recognition of the entry and both return authorities at the
    production capability reader. Each boundary consumes precisely
    its written markers up to permutation. -/
namespace ViveProofs.CoreSyntax.Protocol
open Vive.Source (Field Exit Signature)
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

private theorem marked (f : Field) : parseCapabilities.marked f = f.entryToken.startsWith "@" := by
  cases f with
  | slot f =>
    cases live : f.live <;> simp [Field.entryToken,parseCapabilities.marked,live,leading]
  | capability | group => rfl

private theorem input (s : Signature) :
    (s.entry.filter parseCapabilities.marked).map Field.entryToken = incoming s := by
  unfold incoming signs matching
  rw [List.filter_map]
  have same : parseCapabilities.marked = (fun token : String => token.startsWith "@") ∘ Field.entryToken :=
    funext marked
  rw [same]

private theorem output (s : Signature) (e : Exit) :
    signs (e.tokens (s.entry.filter parseCapabilities.marked)) = outgoing s e := by
  unfold outgoing Exit.tokens
  cases e.inheritEntry <;> simp only [Bool.false_eq_true,if_false,if_true,List.nil_append]
  unfold signs matching
  rw [List.filter_append,List.filter_append]
  congr 1
  generalize s.entry = xs
  induction xs with
  | nil => rfl
  | cons f xs ih =>
    cases tag : f.entryToken.startsWith "@" <;>
      simp only [List.filter_cons,marked,tag,Bool.false_eq_true,↓reduceIte]
    all_goals
      cases f with
      | capability | group => simp [tag,ih]
      | slot f => cases live : f.live <;> simp [tag,live,ih]

private theorem read (s : Signature) : parseCapabilities libs s = collect libs (incoming s) (outgoing s s.ok) (outgoing s s.err) := by
  let entry := s.entry.filter parseCapabilities.marked
  change pick libs (entry.map Field.entryToken) (signs (s.ok.tokens entry)) (signs (s.err.tokens entry)) = _
  unfold entry
  rw [input,output,output,pick_eq]

theorem capabilities_iff (s : Signature) : parseCapabilities libs s = .ok f ↔ Authority libs s f := by
  rw [read]
  simp only [collect,bind_iff,pure,Except.pure,Except.ok.injEq,Authority,incoming,outgoing,grants_iff (signs_only _)]
  constructor
  · rintro ⟨_,a,_,b,_,c,rfl⟩; exact ⟨a,b,c⟩
  · rintro ⟨a,b,c⟩; exact ⟨_,a,_,b,_,c,rfl⟩

structure SameMarkers (s t : Signature) : Prop where
  entry : incoming s = incoming t
  yes : outgoing s s.ok = outgoing t t.ok
  no : outgoing s s.err = outgoing t t.err

theorem SameMarkers.refl (s : Signature) : SameMarkers s s := ⟨rfl,rfl,rfl⟩

theorem SameMarkers.trans (a : SameMarkers s t) (b : SameMarkers t u) : SameMarkers s u :=
  ⟨a.entry.trans b.entry,a.yes.trans b.yes,a.no.trans b.no⟩

def SameExit (x y : Vive.Source.Exit) := x.inheritEntry = y.inheritEntry ∧ signs x.fields = signs y.fields

theorem SameMarkers.lists (before : Lexical s) (after : Lexical t) (args : identities s.entry = identities t.entry)
    (yes : SameExit s.ok t.ok) (no : SameExit s.err t.err) : SameMarkers s t := by
  have same := (input_identities before).trans (args.trans (input_identities after).symm)
  exact ⟨same,by rw [inherited before,inherited after,yes.1,yes.2,same],
    by rw [inherited before,inherited after,no.1,no.2,same]⟩

theorem SameMarkers.capabilities (h : SameMarkers s t) : parseCapabilities libs s = parseCapabilities libs t := by
  rw [read,read,h.entry,h.yes,h.no]

theorem SameMarkers.authority (h : SameMarkers s t) : Authority libs s f ↔ Authority libs t f := by
  rw [←capabilities_iff,←capabilities_iff,h.capabilities]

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
