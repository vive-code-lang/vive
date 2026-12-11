-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Callback.Borrowed.Operand
import Vive.C.Callback.Image

/-! Validate both sets of worker parameters against the parsed reference aliases and the public C prototype. The receiver points to a struct with a leading word. The weighted profile also receives a referenced row and a slice of uint64_t elements. -/
namespace Vive.C.Callback.Borrowed

open Core.Reference.Library.BorrowedCallback (Kind)
open Workers (Mode)

structure Names where
  state : String
  type_ : String
  ref : String
  element : String
  observed : Workers.Target
  deriving Repr, DecidableEq

def Names.find (sig : Signature) (layout : Workers.Layout) : Option Names := do
  let receiver := sig.receiver.ty.base
  let item := (←sig.params.head?).ty.base
  let referent ← layout.references.lookup item
  return ⟨receiver,←layout.references.lookup receiver,item,referent,layout.target referent⟩

def Names.receiver (n : Names) : Mode := ⟨.ref n.state (.record n.type_),false⟩
def result : Mode := ⟨.word,true⟩
def Names.outer (n : Names) := [n.receiver,result]

def Names.inner (n : Names) : Kind → List Mode
  | .read => [n.receiver,⟨.ref n.ref n.observed,false⟩,result]
  | .weigh => [n.receiver,⟨.ref n.ref (.record n.element),false⟩,⟨.slice,false⟩,result]

def Names.exposed (n : Names) (k : Kind) : List FormalType :=
  ⟨n.element,true,true⟩ :: if k = .read then [] else [⟨"uint64_t",true,true⟩,sizeType]

def profile : Kind → List Bool | .read => [false] | .weigh => [false,true]

structure Fits (k : Kind) (i : Image u sym s t) (n : Names) : Prop where
  owner : s.inputs = []
  params : t.inputs.map Input.view = profile k
  raw : t.raw = n.exposed k
  host : Workers.endpoint (Workers.layout u.declarations) i.adapter.worker = some n.outer
  callback : Workers.endpoint (Workers.layout u.declarations) i.signature = some (n.inner k)

instance : Decidable (Fits k i n) := decidable_of_iff' _
  ⟨fun h => And.intro h.owner <| And.intro h.params <| And.intro h.raw <| And.intro h.host h.callback,
   fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩⟩

structure Port (k : Kind) (u : TranslationUnit) (sym : String) (s t : Profile) where
  image : Image u sym s t
  names : Names
  linked : Fits k image names

def bind (k : Kind) (i : Image u sym s t) : Option (Port k u sym s t) := do
  let names ← Names.find i.signature (Workers.layout u.declarations)
  if h : Fits k i names then return ⟨i,names,h⟩
  none

theorem Port.operands (b : Port k u sym s t) (v : Core.Reference.Library.BorrowedCallback.Packet k) :
    Callback.Fits t.inputs (inputs k v) := by
  rw [Callback.Fits,b.linked.params]
  cases k <;> rfl

theorem Port.invoke (b : Port k u sym s t) (ok : Bounded k v)
    (ran : Workers.invoke u Workers.pure_ fuel t.worker (b.names.inner k) (frame bias (fields k v)) =
      some ⟨⟨.ofBool ans.isSome,frame bias (fields k v) ans⟩,[]⟩) :
    machine u fuel t.worker (inputs k v) bias = some (response ans,bias) := by
  simp only [machine,b.image.worker,b.linked.callback,captured ok,Bind.bind,Option.bind]
  change (do
    let out ← Workers.invoke u Workers.pure_ fuel t.worker (b.names.inner k) (frame bias (fields k v))
    let state ← (←out.returned.slots.head?).word?
    return (Report.mk out.returned.status (←out.returned.slots.getLast?).word?,state)) = _
  rw [ran]
  cases k <;> cases ans <;> rfl

end Vive.C.Callback.Borrowed
