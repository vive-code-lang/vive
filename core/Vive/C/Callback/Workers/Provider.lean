-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Callback.Workers.Symbolic
import Vive.C.Scalar.Foreign.Handler

/-! The generated word adapter is a small C worker. Its fresh output stages are indexed by host operand position, disjoint from the parameter cells. After the actual provider call, the selected sequence of copies executes before the boolean return. The parser resolves each operand and copy against the adapter locals and checks the external prototype. -/
namespace Vive.C.Callback.Workers

open Scalar.Foreign (Handler)

private def formal (v : Scalar.Variable) : Formal := ⟨⟨"uint64_t",false,v.pointer⟩,v.name⟩

/-- An adapter calls the provider, publishes the selected list of
    staged cells, then returns that status. -/
def adapterWorker (name symbol : String) (params locals : List Formal) (args : List Actual)
    (yes no : List Assignment) : Scalar.Worker Block Formal :=
  let call_ := Call.mk ⟨symbol,args,"yes","no"⟩ none none
  let blocks := [("request",Block.call call_),("yes",.set yes "success"),("no",.set no "failure"),
    ("success",.ret .success),("failure",.ret .failure)]
  {name,params,locals,entry := "request",blocks}

def adapter (h : Handler) : Code :=
  let start := h.params.length
  let args := h.operands.zipIdx.map fun (index,j) => Actual.mk ⟨.word,index.isNone⟩ (index.getD (start+j))
  let assign_ := fun ok => (h.writes ok).map fun (dst,src) => (dst,Term.cell (start+src))
  let modes_ := h.params.map fun v => Mode.mk .word v.pointer
  let worker := adapterWorker h.name h.symbol (h.params.map formal) [] args (assign_ true) (assign_ false)
  ⟨worker,modes_,start + h.operands.length,false⟩

def wordAdapter (declarations : List String) (ts : Scalar.Tokens) : Option Code := do
  let h ← Scalar.Foreign.Parser.fromTokens ts
  let prototype ← Scalar.Foreign.declaration declarations h.symbol
  guard (prototype == h.operands.map Option.isNone)
  return adapter h

def parseAdapter (ds : List String) (text : String) : Option Code :=
  (Scalar.Foreign.Parser.tokens text).bind (wordAdapter ds)

/-- Try the worker grammar first. Only an external adapter may erase
    the trusted ABI annotation. Reuse the worker tokens if it is absent. -/
def workerOrAdapter (l : Layout) (extend : Parser.Extension) (provider : Scalar.Tokens → Option Code)
    (text : String) (tokens := Scalar.Lexer.functionTokens text) : Option Code :=
  (tokens.bind fun ts => Parser.fromTokens l ts extend) <|>
    let source := Scalar.Foreign.Parser.unannotated text
    (if source == text then tokens else Scalar.Lexer.functionTokens source).bind provider

theorem workerOrAdapter_eq (l : Layout) (extend : Parser.Extension) (provider : Scalar.Tokens → Option Code) (text : String) :
    workerOrAdapter l extend provider text =
      (((Scalar.Lexer.functionTokens text).bind fun ts => Parser.fromTokens l ts extend) <|>
        (Scalar.Foreign.Parser.tokens text).bind provider) := by
  by_cases e : Scalar.Foreign.Parser.unannotated text = text <;> simp [workerOrAdapter,Scalar.Foreign.Parser.tokens,e]

def linked (u : TranslationUnit) : Program :=
  let l := layout u.declarations
  u.definitions.filterMap fun s => workerOrAdapter l (fun _ _ => none) (wordAdapter u.declarations) s

theorem linked_definition {u : TranslationUnit} (h : find (linked u) name = some w) :
    ∃ s ∈ u.definitions, Parser.parse (layout u.declarations) s = some w ∨ parseAdapter u.declarations s = some w := by
  obtain ⟨s,member,eq⟩ := List.mem_filterMap.mp (List.mem_of_find?_eq_some h)
  rw [workerOrAdapter_eq] at eq
  change (Parser.parse (layout u.declarations) s <|> parseAdapter u.declarations s) = some w at eq
  refine ⟨s,member,?_⟩
  cases same : Parser.parse (layout u.declarations) s <;> simp [same] at eq <;> simp [eq]

end Vive.C.Callback.Workers
