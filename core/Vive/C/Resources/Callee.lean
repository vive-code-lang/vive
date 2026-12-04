-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Registry
import Vive.C.Resources.Execute
import Vive.C.Resources.Header
import Vive.C.Mapped.Owners.Runtime

/-! Resolve the destructor (if any) named by a worker’s call on the
expected physical argument. The linked operation returns the
consumed descriptor and resulting allocation ledger. -/
namespace Vive.C.Resources

open Mapped.Owners (Ledger Helpers)
abbrev Receiver := Payload → Ledger → Option (Payload × Ledger)

structure Callee where
  cType : String
  symbol : Option String
  deriving DecidableEq,Repr

def Callee.word := Callee.mk "uint64_t" none
def Callee.owner := Callee.mk "vv_owner" (some "vv_owner_drop")

def Callee.parse (type_ : String) (place : Scalar.Actual) (ts : Scalar.Tokens) : Option (Callee × Scalar.Tokens) := do
  let (call,rest) ← Destructors.call ts
  guard (call.arg = place)
  return (⟨type_,some call.target⟩,rest)

def Callee.plan (c : Callee) (r : Registry) :=
  match c.symbol with | some name => r.plan c.cType name | none => some .done

def Callee.invoke (c : Callee) (r : Registry) (owners : Helpers) (stores : Retire) : Receiver := fun v book =>
  (c.plan r).bind fun body => body.execute owners v book stores

def Callee.link (c : Callee) (declarations : List String) (header : String) (observe : Bool) : Receiver := fun v book => do
  let api ← Mapped.Owners.Runtime.Parser.library observe header
  let stores ← Header.read header
  c.invoke (read declarations) api.link stores.link v book

def consume (fn : Receiver) (items : List Payload) (before : Ledger) :=
  items.foldlM (fun l x => (fn x l).map Prod.snd) before

end Vive.C.Resources
