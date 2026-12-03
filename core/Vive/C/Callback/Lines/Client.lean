-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Callback.Lines.Workers

/-! At the call site of a client worker, use the emitted provider adapter and supplied C implementation as the external leaf. The provider initially borrows the receiver and descriptor and is given the caller’s vacant word result. After it returns, all receiver fields and the final status rejoin the suspended C frame. -/
namespace Vive.C.Callback.Lines

open Views (Descriptor Heap)
open Workers (Cell Slots Return Mode Leaf)

def host (text : String) (u : TranslationUnit) (fuel : Nat) (heap : Heap) : Workers.Host UInt64 Descriptor :=
  fun target signature values => do
    let adapter ← resolve u target
    guard (Workers.endpoint (Workers.layout u.declarations) adapter.worker == some signature)
    let out :: .bytes d :: before := values.reverse | none
    let j ← invoke text u target (machine u fuel) heap before.reverse d out.word?
    return ⟨j.output.status,args j.state d j.output.slot⟩

def leaf (name : String) (self next : Slots W V) (data : V) (status : Status) (value : Option W) : Leaf W V :=
  ⟨name,args self data,⟨status,args next data value⟩⟩

def run (text : String) (u : TranslationUnit) (heap : Heap) (fuel : Nat) (sym : String)
    (params : List Mode) (values : State) := Workers.invoke u (host text u fuel heap) fuel sym params values

variable {l : Linked text u sym s t}

theorem Frame.supplies (h : Frame l count)
    (ran : invoke text u s.worker (machine u fuel) heap before d none = some j) :
    host text u fuel heap s.worker (modes l.alias count) (args before d) =
      some ⟨j.output.status,args j.state d j.output.slot⟩ := by
  simp [host,l.image.found,h.enclosing,guard,args,stage,Cell.word?,ran]

def publicModes (limit : Bool) : List Mode :=
  if limit then [⟨.bytes,false⟩,⟨.word,false⟩,⟨.word,true⟩] else [⟨.bytes,false⟩,⟨.word,true⟩]

def publicArgs (data : V) (limit val : Option W) : Slots W V :=
  .bytes data :: (limit.toList.map Cell.word ++ [stage val])

def callPath (key : String) (limit : Option Workers.Term) (request : Workers.Offer)
    (tag : Status) (out : Option Workers.Term) : Workers.Path :=
  ⟨key,publicModes limit.isSome,publicArgs 0 limit none,none,some request,⟨tag,publicArgs 0 limit out⟩⟩

end Vive.C.Callback.Lines
