-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Linked.Laws
import Vive.Core.Reference.Library.Collection.Reader

/-! A neighbor read follows the forward link of an occupied node,
    preserving the link owner and the caller’s input handles. -/
namespace Vive.Core.Reference.Library.Collection

namespace Linked
namespace Neighbor
def initial (out : Scalar) := fill [store Code.links,bits Code.current,bits 1,bits out]
def contract : Contract :=
  let src := initial (arg "out")
  ⟨src,.branch (.fits Code.links (Code.address Code.current false) 1)
    (success (initial (Code.near Code.current false))) (refuse src)⟩
def args (a : Arena) (node out : UInt64) := #[some (Value.owner a.id a.links),word node,word 1,word out]
theorem effect (x : Context) (h : x.arena.At l n k) (pos : x.node=n.id) :
    contract.spec x.input = x.toState.call (args x.arena x.node x.arg) true (args x.arena x.node k) := by
  have place : evaluate x.input Code.current=n.id:=pos
  have ready : valid (evaluate x.input Code.current) := by rw [place]; exact h.valid
  have test : Question.test x.input (.fits Code.links (Code.address Code.current false) 1) := by
    rw [Context.bounded _ ready,place,h.after]; rfl
  have hit : evaluate x.input (Code.near Code.current false)=k := by rw [Context.near _ ready,place,h.after]; rfl
  have vals : interpret x.input (initial (Code.near Code.current false))=args x.arena x.node k := by
    simp only [initial,interpret,fill,List.map_cons,List.map_nil,Option.map,Laws.evalBits,hit]; rfl
  simp only [contract,Contract.spec,Contract.answer,Adapter.Diagram.eval,test,↓reduceIte,success,vals]; rfl
abbrev Certificate := Adapter.Implementation contract.spec
def certify? := contract.certify?
theorem run (c : Certificate p q) (a : Arena) (h : a.At l n k) (out : UInt64) :
    Returns p pol c.cost.fixed (Machine.frame q (args a n.id out)) m true (args a n.id k) m := by
  let x : Context := {arena:=a,policy:=pol,mem:=m,node:=n.id,arg:=out}
  have e := c.executes x.input
  rw [effect x h rfl] at e
  exact e
end Neighbor
end Linked

end Vive.Core.Reference.Library.Collection
