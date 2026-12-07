-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Callback.Adapter
import Vive.C.Callback.Execution

/-! The certificate binds the actual enclosing adapter, callback function, callback worker definition and external prototype. Input projections, the writes on each return and every check of the captured fault flag belong to the certificate. -/
namespace Vive.C.Callback

structure Contract (a : Adapter) (exceptional : Bool) (send take : List Input) : Prop where
  sent : a.inputs = sends send 0
  received : a.callback.inputs = takes take 0
  guarded : a.callback.guardFault = exceptional
  captured : a.callback.catchFault = exceptional
  raised : a.raiseFault = exceptional
  copied : a.callback.publish = .result
  published : a.publish = .result

instance : Decidable (Contract a e from_ to_) :=
  decidable_of_iff' _ ⟨fun h => And.intro h.sent <| And.intro h.received <| And.intro h.guarded <| And.intro h.captured <| And.intro h.raised <| And.intro h.copied <| h.published,
    fun ⟨sent,received,guarded,captured,raised,copied,published⟩ => ⟨sent,received,guarded,captured,raised,copied,published⟩⟩

variable {a : Adapter}

theorem Contract.send (h : Contract a e from_ to_) (fit : Fits from_ inputs) :
    a.send inputs = some (flat inputs) := by
  rw [Adapter.send,h.sent]
  exact sends_load _ _ fit rfl

theorem Contract.pack (h : Contract a e from_ to_) (fit : Fits to_ inputs) :
    a.callback.pack (flat inputs) = some inputs := by
  rw [Trampoline.pack,h.received]
  exact takes_load _ _ fit rfl

def FormalType.stored (ty : FormalType) := if ty.pointer then ty else {ty with immutable := false}

structure Aligned (a : Adapter) (s : Signature) (foreign : String) (wrapper handler : Profile) : Prop where
  name : a.symbol = foreign
  target : a.callback.target = handler.worker
  outer : wrapper.fits a.worker
  inner : handler.fits s
  received : a.callback.raw = handler.raw
  state : a.callback.context.map Formal.ty = wrapper.context.map FormalType.stored
  receiver : wrapper.context = handler.context
  field : a.callback.flag = s.exceptional
  status : a.worker.exceptional = s.exceptional
  contract : Contract a s.exceptional wrapper.inputs handler.inputs

instance : Decidable (Aligned a sig f wrapper handler) :=
  decidable_of_iff' _ ⟨fun h => And.intro h.name <| And.intro h.target <| And.intro h.outer <| And.intro h.inner <| And.intro h.received <| And.intro h.state <| And.intro h.receiver <| And.intro h.field <| And.intro h.status <| h.contract,
    fun ⟨name,target,outer,inner,received,state,receiver,field,status,contract⟩ => ⟨name,target,outer,inner,received,state,receiver,field,status,contract⟩⟩

structure Image (unit : TranslationUnit) (foreign : String) (wrapper handler : Profile) where
  adapter : Adapter
  signature : Signature
  found : resolve unit wrapper.worker = some adapter
  worker : Callback.worker unit.definitions handler.worker = some signature
  declared : declaration unit.declarations foreign = some ⟨handler.raw,wrapper.raw⟩
  aligned : Aligned adapter signature foreign wrapper handler

def inspect (unit : TranslationUnit) (foreign : String) (wrapper handler : Profile) :
    Except String (Image unit foreign wrapper handler) := do
  match found : resolve unit wrapper.worker with
  | none => throw ("missing callback adapter " ++ wrapper.worker)
  | some a =>
    match sig : worker unit.definitions handler.worker with
    | none => throw ("missing callback worker " ++ handler.worker)
    | some s =>
      if h : declaration unit.declarations foreign = some ⟨handler.raw,wrapper.raw⟩ then
        if ok : Aligned a s foreign wrapper handler then return ⟨a,s,found,sig,h,ok⟩
        throw ("callback ABI or control disagrees with the selected worker " ++ handler.worker)
      throw ("incompatible provider prototype " ++ foreign)

def invoke (unit : TranslationUnit) (sym : String) (host : Host α) (worker_ : Machine α σ) (ctx : σ)
    (values : List (Data α)) (old : Slot) : Option (Journal α σ) := do
  (←resolve unit sym).invoke host worker_ ctx values old

end Vive.C.Callback
