-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Inline
import ViveProofs.CoreSyntax.StorageOp.Compact.Access

/-! Resolve the compaction commands on an owned buffer or
    cursor. The optional starting index defaults to zero. -/
namespace ViveProofs.CoreSyntax.StorageOp.Compact
open Vive.Core
open Check (resolveOp)
open Header (bind_iff)
open SystemOp (typed_iff word_iff)

private theorem input_iff : Buffer.Target s src i ∧ (s.slot i).ty = .buf elem ↔
    SystemOp.Typed s src (.buf elem) i :=
  ⟨fun ⟨⟨_,t⟩,eq⟩ => ⟨t.1,eq⟩,fun h => ⟨⟨_,h⟩,h.2⟩⟩

private theorem selected_iff (no : ¬Deferred k) :
    Check.resolveCompactOp rs s (k::args) = .ok op ↔ Meaning s (k::args) op := by
  conv => lhs; lhs; expose_reader
  delta Meaning Meaning.match_1
  dsimp only
  have refused := Deferred.storage_refused (rs:=rs) (s:=s) (args:=args) (op:=op) no
  generalize Check.resolveStorageOp rs s (k::args) = fallback at refused ⊢
  repeat' (apply Cases.tag <;> intro c <;> try subst k)
  all_goals repeat' (apply Cases.args <;> try (intro hd rest))
  all_goals try exact refused
  all_goals try exact length_iff (rs := rs)
  all_goals try simp only [show ("compact.next" == "compact.keep") = false by decide,
    show ("compact.next_back" == "compact.keep") = false by decide,
    show ("compact.next" == "compact.next_back") = false by decide,
    beq_self_eq_true,Bool.false_eq_true,↓reduceIte,pure_bind]
  all_goals simp only [bind_iff,typed_iff,word_iff,ref_iff,elem_iff,Buffer.elem_iff,Buffer.slot_iff,
    Open,Visit,Args.one,Args.two,pure,Except.pure,Except.ok.injEq,exists_and_right,exists_and_left,exists_eq_left]
  all_goals simp only [←exists_and_left,←and_assoc,input_iff,SystemOp.Typed,SystemOp.Place]

theorem checked_iff (h : Active bufferOps k) :
    resolveOp p s (k::args) = .ok op ↔ Meaning s (k::args) op := by
  rw [h.ordinary]
  simp only [Check.resolveOrdinaryOp,List.headD_cons,h.group (by simp [sections,moreOps]),bufferOps]
  exact selected_iff h.excluded

theorem tagged (h : Meaning s ws op) : Tagged bufferOps ws := by
  prove_tagged Meaning via Meaning.match_1 with h on ws

theorem lexical_on (names : NamesOn s ws) : Meaning s ws op → Form ws := by
  form_cases Meaning via Meaning.match_1 on ws as h
  all_goals simp only [Open,Visit,Args.one,Args.two] at h
  all_goals repeat' rcases h with ⟨_,h⟩
  all_goals repeat' apply And.intro
  all_goals try rfl
  all_goals expose_names names
  all_goals solve_by_elim [Named.typed,Named.word,Named.visible,Named.ref]

theorem lexical (names : Names s) : Meaning s ws op → Form ws :=
  lexical_on (names.on _)

end ViveProofs.CoreSyntax.StorageOp.Compact
