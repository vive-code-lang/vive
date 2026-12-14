-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Registry
import Vive.C.WorkerSource
import Vive.C.Exchange.Parser

/-! Decode a complete transfer at its typed function and label.
The sparse guard consults the membership helper in the supplied header. -/
namespace Vive.C.Exchange

def readAt (unit : TranslationUnit) :=
  WorkerSource.readAt (Parser.packet (Resources.read unit.declarations).types) unit.definitions

theorem origin {label : String} (chosen : readAt unit profile signature label = some b) :
    ∃ text ∈ unit.definitions, ∃ labels tokens, WorkerSource.functionAt profile text signature = some labels ∧
      labels.lookup label = some tokens ∧ Parser.statement tokens (Resources.read unit.declarations).types = some (b,[]) := by
  obtain ⟨text,mem,labels,ts,f,l,h⟩ := WorkerSource.origin chosen
  obtain ⟨⟨block,tail⟩,got,h⟩ := Option.bind_eq_some.mp h
  cases tail <;> cases h
  exact ⟨text,mem,labels,ts,f,l,got⟩

def sparseHas (header : String) : Bool :=
  let actual := Service.Runtime.Parser.chunk (Source.Rows.fields header).toList "static inline bool vv_slots_has("
  let body := "static inline bool vv_slots_has(const vv_slots *s, uint64_t i) { return i < s->cap && s->used[i]; }"
  actual.isSome && actual == Scalar.Lexer.tokenize body

end Vive.C.Exchange
