-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Inclusion.Request
import ViveProofs.CoreSyntax.StorageOp.Inclusion.Private
import ViveProofs.CoreSyntax.StorageOp.Resolver.Line
import ViveProofs.CoreSyntax.StorageOp.Data.Nominals

/-! Complete lexical inclusion for physical instruction resolution.
    A source spelling resolved directly in a linked worker derives
    the maintained C0 production, including its continuation. -/
namespace ViveProofs.CoreSyntax.StorageOp.Inclusion
open Vive.Core Authored
open Ebnf (Reference Accepts)
open Ebnf.StorageProc (op instruction shapes)
open Resolver (Meaning)

private theorem emitted (r : Reference md) (h : Accepts r.rules instruction ws) : Accepts r.rules op ws :=
  .ref (r.procedures "storage-instruction" instruction (by simp [shapes])) h

theorem meaning_on (r : Reference md) (env : NominalNames rs) (names : NamesOn (.ofProc d) ws) (w : Words ws)
    (src : Meaning rs (.ofProc d) ws operation) (ends : Targets e) : Accepts r.rules op (ws ++ e.words) := by
  apply emitted r
  rcases src with value | hidden | library | system
  · have form := value.lexical_on names env
    exact .right (.right (.seq (.left (r.valueRules.form_iff.mpr form)) (ends.derives r.edges)))
  · exact (excludes w hidden).elim
  · exact imported_on r library names ends
  · exact bank_on r system names ends

theorem meaning (r : Reference md) (env : NominalNames rs) (good : Valid d) (w : Words ws)
    (src : Meaning rs (.ofProc d) ws operation) (ends : Targets e) : Accepts r.rules op (ws ++ e.words) := by
  exact meaning_on r env ((good.entries w).scope d) w src ends

theorem action_on (r : Reference md) (env : NominalNames rs) (names : NamesOn (.ofProc d) ws) (w : Words ws)
    (act : Resolver.Action rs (.ofProc d) ws operation types none) (ends : Targets e) :
    Accepts r.rules op (ws ++ e.words) := by
  rcases act with ⟨_,ordinary⟩ | ⟨q,out,arg,rfl,_,_,_,_,typed,_,_,_,place,_⟩
  · exact meaning_on r env names w ordinary ends
  · apply emitted r
    apply request r (.layout (by cases q <;> decide) ?_ typed) ends
    exact (names.get out).typed (SystemOp.typed_iff.mp place)

theorem resolved_on (r : Reference md) (env : NominalNames p.records) (names : NamesOn (.ofProc d) ln.words) (l : NamedLabels labels)
    (w : Words ln.words) (plain : ln.literalTable = none)
    (ok : Check.resolveLine p (.ofProc d) labels size pc ln none = .ok ins) : Accepts r.rules op ln.words := by
  rcases Resolver.line_iff.mp ok with simple | ⟨_,ws,operation,e,cut,act,connected⟩
  · exact emitted r (.left (control r.forms l w simple))
  · rw [plain] at act
    rw [cut.source] at names w ⊢
    have args : Words ws := fun _ mem => w _ (List.mem_append_left _ mem)
    have dst : Words e.words := fun _ mem => w _ (List.mem_append_right _ mem)
    have slots : NamesOn (.ofProc d) ws := fun _ mem => names _ (List.mem_append_left _ mem)
    exact action_on r env slots args act (targets l dst connected)

theorem resolved (r : Reference md) (env : NominalNames p.records) (good : Valid d) (l : NamedLabels labels)
    (w : Words ln.words) (plain : ln.literalTable = none)
    (ok : Check.resolveLine p (.ofProc d) labels size pc ln none = .ok ins) : Accepts r.rules op ln.words := by
  exact resolved_on r env ((good.entries w).scope d) l w plain ok

theorem worker (r : Reference md) (run : Vive.Frontend.declarations ms = .ok out) (src : Linked.AuthoredWorker ms v m d p)
    (sentence : Unicode.Sentence chars ln.words) (plain : ln.literalTable = none)
    (ok : Check.resolveLine out.program (.ofProc p) (Decode.index p.labels) size pc ln none = .ok ins) :
    Accepts r.rules op ln.words := by
  obtain ⟨slots,labels⟩ := Authored.worker src
  exact resolved r (nominalNames run) slots (indexed labels) (Authored.sentence sentence) plain ok

end ViveProofs.CoreSyntax.StorageOp.Inclusion
