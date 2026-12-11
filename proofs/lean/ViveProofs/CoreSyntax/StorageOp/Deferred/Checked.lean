-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Key.Resolution
import ViveProofs.CoreSyntax.StorageOp.Key.Lexical
import ViveProofs.CoreSyntax.StorageOp.Key.Tags
import ViveProofs.CoreSyntax.StorageOp.WordOp.Resolution
import ViveProofs.CoreSyntax.StorageOp.WordOp.Tags
import ViveProofs.CoreSyntax.StorageOp.Storage

/-! The shared operations have disjoint opcode domains. Each reader
    checks only the operands of its own domain. -/
namespace ViveProofs.CoreSyntax.StorageOp.Deferred
open Vive.Core
open Check (resolveOp OperandScope)

def Meaning (rs : List Record) (s : OperandScope) (ws : List String) (op : Op) :=
  Key.Meaning rs s ws op ∨ WordOp.Computation s ws op ∨ Storage.Meaning rs s ws op

theorem tagged (h : Meaning rs s ws op) : ∃ k args, ws = k::args ∧ Deferred k := by
  rcases h with h|h|h
  · obtain ⟨k,args,rfl,t⟩ := Key.tagged h
    exact ⟨k,args,rfl,.inr (.inr t)⟩
  · obtain ⟨k,args,rfl,t⟩ := h.tagged
    exact ⟨k,args,rfl,.inr (.inl t)⟩
  · obtain ⟨k,args,rfl,t⟩ := Storage.tagged h
    exact ⟨k,args,rfl,.inl t⟩

private theorem excluded (no : ¬Deferred k) (h : Meaning rs s (k::args) op) : False := by
  obtain ⟨_,_,eq,t⟩ := tagged h
  cases eq
  exact no t

theorem key_refused (no : ¬Deferred k) : Check.resolveKeyOp p s (k::args) = .ok op ↔ False :=
  iff_false_intro fun ok => excluded no (.inl (Key.resolve_iff.mp ok))

theorem word_refused (no : ¬Deferred k) : Check.resolveWordOp s (k::args) = .ok op ↔ False :=
  iff_false_intro fun ok => excluded (rs:=[]) no (.inr (.inl (WordOp.resolve_iff.mp ok)))

theorem storage_refused (no : ¬Deferred k) : Check.resolveStorageOp rs s (k::args) = .ok op ↔ False :=
  iff_false_intro fun ok => excluded no (.inr (.inr (Storage.resolve_iff.mp ok)))

theorem read (h : Meaning p.records s ws op) : resolveOp p s ws = .ok op := by
  rcases h with h|h|h
  · obtain ⟨k,args,rfl,t⟩ := Key.tagged h
    rw [readKey t,Key.resolve_iff]
    exact h
  · obtain ⟨k,args,rfl,t⟩ := h.tagged
    rw [readWord t,WordOp.resolve_iff]
    exact h
  · obtain ⟨k,args,rfl,t⟩ := Storage.tagged h
    rw [t.resolve,Storage.resolve_iff]
    exact h

theorem checked_iff (tag : Deferred key) :
    resolveOp p s (key::args) = .ok op ↔ Meaning p.records s (key::args) op := by
  refine ⟨?_,read⟩
  rcases tag with c|w|k
  · rw [c.resolve,Storage.resolve_iff]
    exact fun h => .inr (.inr h)
  · rw [readWord w,WordOp.resolve_iff]
    exact fun h => .inr (.inl h)
  · rw [readKey k,Key.resolve_iff]
    exact Or.inl

theorem lexical_on (names : NamesOn s ws) (fields : FieldsNamed rs) (h : Meaning rs s ws op) : Form ws := by
  rcases h with key|word|buf
  · exact Key.lexical_on names key
  · exact ⟨wordOps,.head _,word.lexical_on names⟩
  · exact Storage.lexical_on names fields buf

theorem syntax_iff (r : Ebnf.StorageOp.Link g) (tag : Deferred key) (names : Names s) (fields : FieldsNamed p.records) :
    resolveOp p s (key::args) = .ok op ↔
      Ebnf.Accepts g (.ref "storage-value") (key::args) ∧ Meaning p.records s (key::args) op := by
  rw [checked_iff tag,r.form_iff]
  exact ⟨fun h => ⟨lexical_on (names.on _) fields h,h⟩,And.right⟩

end ViveProofs.CoreSyntax.StorageOp.Deferred
