-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Policy.Transport.History

/-! The prelude shifts a call's planned PC and its emitted row
    together. Projected-place normalization retains every policy
    and every other annotation. -/
namespace ViveProofs.CoreSyntax.Policy.Transport
open Vive.Core Check Elaboration

private theorem normalized (d : Proc) (b : PlaceOperands.Builder) {rows : Array Line} {i : Nat}
    (hit : rows[i]? = some ln) (content : ln.content = .invoke inv) :
    (PlaceOperands.finish d b rows).decl.body[i]? = some ln := by
  simp only [PlaceOperands.finish,Id.run,pure]
  split
  · exact hit
  rw [Array.getElem?_map,hit]
  simp only [Option.map,Line.words,content,Vive.Source.Instruction.words]
  repeat' first | rfl | split
  rename_i eq test
  rw [←(List.cons.inj eq).1] at test
  contradiction

private theorem recorded (seen : Recorded (stream b) i src op edge) :
    let done := b.finish d slots starts
    Prepared ⟨done.decl,b.plan,b.calls,b.initializers.size⟩ (b.initializers.size+i) src op edge := by
  obtain ⟨⟨row,at_,same⟩,plan⟩ := seen
  constructor
  · change b.lines[i]? = some row at at_
    have hit : (b.initializers ++ b.lines)[b.initializers.size+i]? = some row := by
      simpa [Array.getElem?_append_right,Nat.add_sub_cancel_left] using at_
    obtain ⟨_,_,_,_,call_,_⟩ := same.payload
    exact ⟨row,normalized _ _ hit call_,same⟩
  · simpa [Body.callAt,stream,Nat.add_sub_cancel_left] using plan

def Offset (p : Program) (scope : ProcedureScope) (methods : MethodTable) (d : Proc)
    (matches_ : MatchResults) (pc i : Nat) :=
  ∃ b starts j, prepareLines p scope methods d matches_.names = .ok (b,starts) ∧
    Span starts b.lines.size pc j ∧ i = b.initializers.size + j

theorem prepared (ok : prepare p scope methods d matches_ = .ok built) {pc : Nat}
    (at_ : d.body[pc]? = some ln) (request : Direct ln) :
    ∃ i op edge, Offset p scope methods d matches_ pc i ∧ Chosen p scope methods d ln op ∧ Prepared built i ln op edge := by
  have enable := request.enabled (names:=matches_) (Array.mem_of_getElem? at_)
  simp only [prepare,enable,if_true,pure_bind] at ok
  obtain ⟨⟨b,starts⟩,lines_,ok⟩ := Result.bind_ok ok
  obtain ⟨op,i,edge,choice,span_,present⟩ := (history lines_).calls pc (Array.getElem?_eq_some_iff.mp at_).1 ln at_ request
  obtain ⟨_,_,ok⟩ := Result.bind_ok ok
  cases Except.ok.inj ok
  exact ⟨_,op,edge,⟨b,starts,i,lines_,span_,rfl⟩,choice,recorded present⟩

end ViveProofs.CoreSyntax.Policy.Transport
