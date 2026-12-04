-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Prepared.Resolution
import ViveProofs.CoreSyntax.StorageOp.Inclusion.Line
import ViveProofs.CoreSyntax.Refusal.Graph

/-! Each successful raw instruction in a prepared body derives
    the paired grammar on its words before refusal expansion.
    The generated label and rewritten suffix stay private. -/
namespace ViveProofs.CoreSyntax.StorageOp.Prepared
open Vive.Core
open Admission (resolution)
open Ebnf (Reference Accepts)

theorem direct (r : Reference md) (env : NominalNames p.records) (decl : Context prep.decl)
    (run : (resolution p s prep).code = .ok code) (at_ : prep.decl.body[pc]? = some ln)
    (text : ln.content = .text ws) (source : Authored.Words ln.words)
    (plain : ln.literalTable = none) (raw : prep.callAt pc = none) : Accepts r.rules Ebnf.StorageProc.op ln.words := by
  obtain ⟨names,labels⟩ := scope p s prep decl
  by_cases request : Refusal.Request ln
  · obtain ⟨args,written,valid⟩ := request.physical text
    obtain ⟨op,meaning,_⟩ := Refusal.raw_request run at_ request written valid raw
    have m := Resolver.action_iff.mp meaning
    rw [plain] at m
    rw [written] at source ⊢
    have operands : Authored.Words args := fun k mem => source k (List.mem_append_left _ mem)
    exact Inclusion.meaning_on (e := .propagate) r env (names.names operands) operands m (.inr trivial)
  · have idx := (Refusal.expanded _).original at_
    rw [Refusal.rewrite_same request] at idx
    obtain ⟨ins,_,rule,_⟩ := (Decode.decoded _ run).at_index idx
    change Decode.Resolution p _ _ prep.decl.body.size pc ln (prep.callAt pc) ins at rule
    rw [raw,←Decode.resolveLine_iff] at rule
    exact Inclusion.resolved_on r env (names.names source) labels source plain rule

end ViveProofs.CoreSyntax.StorageOp.Prepared
