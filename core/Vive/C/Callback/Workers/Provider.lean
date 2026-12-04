-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Callback.Workers.Symbolic
import Vive.C.Scalar.Foreign.Handler

/-! The generated word adapter is a small C worker. Its fresh output stages are indexed by host operand position, disjoint from the parameter cells. After the actual provider call, the selected sequence of copies executes before the boolean return. The parser resolves each operand and copy against the adapter locals and checks the external prototype. -/
namespace Vive.C.Callback.Workers

open Scalar.Foreign (Handler)

private def formal (v : Scalar.Variable) : Formal := ⟨⟨"uint64_t",false,v.pointer⟩,v.name⟩

def adapter (h : Handler) : Code :=
  let start := h.params.length
  let args := h.operands.zipIdx.map fun (index,j) => Actual.mk ⟨.word,index.isNone⟩ (index.getD (start+j))
  let assign_ := fun ok => (h.writes ok).map fun (dst,src) => (dst,Term.cell (start+src))
  let modes_ := h.params.map fun v => Mode.mk .word v.pointer
  let call_ := Call.mk ⟨h.symbol,args,"yes","no"⟩ none none
  let blocks := [("request",Block.call call_),("yes",.set (assign_ true) "success"),("no",.set (assign_ false) "failure"),
    ("success",.ret .success),("failure",.ret .failure)]
  ⟨{name := h.name,params := h.params.map formal,locals := [],entry := "request",blocks},modes_,start + h.operands.length,false⟩

def parseAdapter (declarations : List String) (source : String) : Option Code := do
  let h ← Scalar.Foreign.Parser.read source
  let prototype ← Scalar.Foreign.declaration declarations h.symbol
  guard (prototype == h.operands.map Option.isNone)
  return adapter h

def linked (u : TranslationUnit) : Program :=
  let l := layout u.declarations
  u.definitions.filterMap fun s => Parser.parse l s <|> parseAdapter u.declarations s

theorem linked_definition {u : TranslationUnit} (h : find (linked u) name = some w) :
    ∃ s ∈ u.definitions, Parser.parse (layout u.declarations) s = some w ∨ parseAdapter u.declarations s = some w := by
  obtain ⟨s,member,eq⟩ := List.mem_filterMap.mp (List.mem_of_find?_eq_some h)
  refine ⟨s,member,?_⟩
  cases same : Parser.parse (layout u.declarations) s <;> simp [same] at eq <;> simp [eq]

end Vive.C.Callback.Workers
