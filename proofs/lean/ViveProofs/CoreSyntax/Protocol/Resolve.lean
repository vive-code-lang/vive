-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Protocol.Dispatch
import ViveProofs.CoreSyntax.Decode.Words

namespace ViveProofs.CoreSyntax.Protocol
open Vive.Core

private theorem not_direct (prefix_ : ws = qualified lib verb :: tail) : ¬Decode.Direct ws := by
  have dot : '.' ∈ (ws.headD "").toList := by rw [prefix_]; simp [qualified]
  rintro ⟨_,d⟩
  have off : '.' ∉ (ws.headD "").toList := by cases d <;> simp only [List.headD_cons] <;> decide
  exact off dot

theorem instruction_iff (cut : CoreSyntax.Cut Decode.operand line.words (qualified lib verb::args) edge.words)
    (source : line.literalTable = none) :
    Check.resolveLine p s labels size pc line none = .ok ins ↔
      ∃ op, Command (s.decl.slots.map (·.name)) (qualified lib verb::args) op ∧ op.library ∈ s.decl.imports ∧
        Decode.Connected labels size pc (.protocol op) edge ins := by
  have plain := not_direct (ws := line.words) cut.source
  rw [Decode.operand_iff plain cut]
  have off : ¬Decode.Layout (qualified lib verb::args) := by
    rintro ⟨q,_,_,eq⟩
    have ns := namespace_ lib verb
    rw [(List.cons.inj eq).1,show (q.op.splitOn ".").head! = _ from Text.splitOn_head _ '.'] at ns
    cases lib <;> cases q <;> exact absurd ns (by decide)
  simp only [source,Decode.Primitive,Decode.ordinary off,resolve_iff]
  constructor
  · rintro ⟨_,⟨_,input,scope,rfl⟩,link⟩
    exact ⟨_,input,scope,link⟩
  · rintro ⟨_,input,scope,link⟩
    exact ⟨_,⟨_,input,scope,rfl⟩,link⟩

end ViveProofs.CoreSyntax.Protocol

