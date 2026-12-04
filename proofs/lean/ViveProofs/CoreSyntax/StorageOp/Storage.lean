-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Buffer.Checked
import ViveProofs.CoreSyntax.StorageOp.Sparse.Checked

/-! The two direct container readers have disjoint namespaces.
    Their union specifies the complete storage fallback. -/
namespace ViveProofs.CoreSyntax.StorageOp
open Vive.Core (Op Record)
open Vive.Core.Check (OperandScope resolveStorageOp)
open Header (bind_iff)

theorem Buffer.tagged (h : Buffer.Meaning s ws op) :
    ∃ key args, ws = key::args ∧ Prefix "buffer." key := by
  rcases ws with _ | ⟨key,args⟩
  · cases h
  refine ⟨key,args,rfl,?_⟩
  revert h
  delta Buffer.Meaning
  delta Buffer.Meaning.match_1
  dsimp only
  repeat' (apply Cases.branch <;> intro c <;> try subst key)
  all_goals intro hit
  all_goals first | decide | exact False.elim hit

theorem Sparse.tagged (h : Sparse.Meaning rs s ws op) :
    ∃ key args, ws = key::args ∧ Prefix "slots." key := by
  rcases ws with _ | ⟨key,args⟩
  · cases h
  refine ⟨key,args,rfl,?_⟩
  revert h
  delta Sparse.Meaning
  delta Sparse.Meaning.match_1
  dsimp only
  repeat' (apply Cases.branch <;> intro c <;> try subst key)
  all_goals intro hit
  all_goals first | decide | exact False.elim hit

namespace Storage

def Meaning (rs : List Record) (s : OperandScope) (ws : List String) (op : Op) :=
  Sparse.Meaning rs s ws op ∨ Buffer.Meaning s ws op ∧ Buffer.Bulk rs s op

theorem tagged (h : Meaning rs s ws op) : ∃ key args, ws = key::args ∧ Container key := by
  rcases h with slots | ⟨buf,_⟩
  · obtain ⟨k,a,e,t⟩ := Sparse.tagged slots
    exact ⟨k,a,e,.inr t⟩
  · obtain ⟨k,a,e,t⟩ := Buffer.tagged buf
    exact ⟨k,a,e,.inl t⟩

theorem resolve_iff : resolveStorageOp rs s ws = .ok op ↔ Meaning rs s ws op := by
  constructor
  · intro ok
    unfold resolveStorageOp at ok
    split at ok
    · exact .inl (Sparse.resolve_iff.mp (by simpa only [bind_pure] using ok))
    · simp only [pure_bind] at ok
      obtain ⟨v,buf,rest⟩ := bind_iff.mp ok
      obtain ⟨needed,rfl⟩ := (Buffer.bulk_iff ..).mp rest
      exact .inr ⟨Buffer.resolve_iff.mp buf,needed⟩
  · intro meaning
    rcases meaning with slots | ⟨buf,bulk⟩
    · obtain ⟨_,_,rfl,pre⟩ := Sparse.tagged slots
      exact (Sparse.selected_iff pre).mpr slots
    · obtain ⟨_,_,rfl,pre⟩ := Buffer.tagged buf
      exact (Buffer.selected_iff pre).mpr ⟨buf,bulk⟩

theorem lexical_on (names : NamesOn s ws) (fields : FieldsNamed rs) (h : Meaning rs s ws op) : Form ws :=
  h.elim (Sparse.form_on names fields) (fun b => Buffer.form_on names b.1)

theorem lexical (names : Names s) (fields : FieldsNamed rs) (h : Meaning rs s ws op) : Form ws :=
  lexical_on (names.on _) fields h

end Storage
end ViveProofs.CoreSyntax.StorageOp
