-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Inclusion.Ordinary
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

theorem meaning (r : Reference md) (env : NominalNames rs) (good : Valid d) (w : Words ws)
    (src : Meaning rs (.ofProc d) ws operation) (ends : Targets e) : Accepts r.rules op (ws ++ e.words) := by
  apply emitted r
  have names := good.entries w
  rcases src with value | hidden | library | system
  · have form := value.lexical_on (names.scope d) env
    exact .right (.right (.seq (r.valueRules.form_iff.mpr form) (ends.derives r.edges)))
  · exact (excludes w hidden).elim
  · exact .left (imported r library names ends)
  · exact .left (bank r system names ends)

theorem resolved (r : Reference md) (env : NominalNames p.records) (good : Valid d) (l : NamedLabels labels)
    (w : Words ln.words) (plain : ln.literalTable = none)
    (ok : Check.resolveLine p (.ofProc d) labels size pc ln none = .ok ins) : Accepts r.rules op ln.words := by
  rcases Resolver.line_iff.mp ok with simple | ⟨_,ws,operation,e,cut,act,connected⟩
  · exact emitted r (.left (control r.forms l w simple))
  · rw [plain] at act
    rw [cut.source] at w ⊢
    have args : Words ws := fun _ mem => w _ (List.mem_append_left _ mem)
    have dst : Words e.words := fun _ mem => w _ (List.mem_append_right _ mem)
    exact meaning r env good args act (targets l dst connected)

theorem worker (r : Reference md) (run : Vive.Frontend.declarations ms = .ok out) (src : Linked.AuthoredWorker ms v m d p)
    (sentence : Unicode.Sentence chars ln.words) (plain : ln.literalTable = none)
    (ok : Check.resolveLine out.program (.ofProc p) (Decode.index p.labels) size pc ln none = .ok ins) :
    Accepts r.rules op ln.words := by
  obtain ⟨slots,labels⟩ := Authored.worker src
  exact resolved r (nominalNames run) slots (indexed labels) (Authored.sentence sentence) plain ok

end ViveProofs.CoreSyntax.StorageOp.Inclusion
