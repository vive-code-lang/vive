-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Callback.Image

/-! Refinement of adaptive host dialogues. The logical machine aborts immediately on a callback fault. The C adapter can remain active while the host tries further calls, but has the same worker transcript, edited state, status and visible output. -/
namespace Vive.C.Callback

abbrev Operation (α σ : Type) := List (Data α) → σ → Option (Report × σ)

def outcome (ok : Bool) (old scratch : Slot) : Option Report :=
  if ok then scratch.map fun n => ⟨.success,some n⟩ else some ⟨.failure,old⟩

def update (r : Report) (old : Slot) : Option (Bool × Slot) :=
  match r.status with
  | .success => r.slot.map fun n => (true,some n)
  | .failure => some (false,old)
  | .fault => none

def dialogue (op : Operation α σ) (old : Slot) : Script (Data α) → σ → Option (Journal α σ)
  | .done ok stage,state => do return ⟨[],state,←outcome ok old stage⟩
  | .call args prev k,state => do
    let (r,s) ← op args state
    let event := Event.mk args state r s
    if r.status == .fault then return ⟨[event],s,⟨.fault,old⟩⟩
    let (tag,val) ← update r prev
    let rest ← dialogue op old (k tag val) s
    return rest.add event

/-- The value shapes and worker status are constrained only at calls
    actually reached by the logical execution. -/
def Allowed (slots : List Input) (faults : Bool) (op : Operation α σ) : Script (Data α) → σ → Prop
  | .done ..,_ => True
  | .call args prev k,ctx => Fits slots args ∧
    ∀ r s, op args ctx = some (r,s) → (r.status = .fault → faults = true) ∧
      ∀ tag val, update r prev = some (tag,val) → Allowed slots faults op (k tag val) s

variable {a : Adapter}

theorem Contract.finish (h : Contract a exceptional from_ to_) :
    a.finish false ok stage old = outcome ok old stage := by
  cases ok <;> cases stage <;> simp [Adapter.finish,h.published,Publish.result,Publish.copy,Publish.when,Status.ofBool,outcome]

theorem Contract.normal (h : Contract a exceptional from_ to_) (ordinary : r.status ≠ .fault) :
    a.callback.return_ false r old = (update r old).map (fun v => ⟨false,v.1,v.2⟩) := by
  rcases r with ⟨s,v⟩
  cases s <;> cases v <;> simp_all [Trampoline.return_,Status.code,h.copied,Publish.result,Publish.copy,Publish.when,update]

theorem Contract.fault (h : Contract a true from_ to_) (fault : r.status = .fault) :
    a.callback.return_ false r old = some ⟨true,false,old⟩ := by
  simp [Trampoline.return_,h.captured,fault,Status.code]

theorem Contract.run (h : Contract a exceptional from_ to_) (calls : Script (Data α))
    (m : Machine α σ) (safe : Allowed to_ exceptional (m a.callback.target) calls state) :
    a.run m old calls.encode state false = dialogue (m a.callback.target) old calls state := by
  induction calls generalizing state with
  | done ok stage => simp [Script.encode,Adapter.run,h.finish,dialogue]
  | call args prev k ih =>
    obtain ⟨fit,safe⟩ := safe
    simp only [Script.encode,Adapter.run,Trampoline.enter,Bool.and_false,Bool.false_eq_true,↓reduceIte,h.pack fit,dialogue]
    cases ev : m a.callback.target args state with
    | none => simp [ev]
    | some pair =>
      rcases pair with ⟨r,s⟩
      obtain ⟨permit,follow⟩ := safe _ _ ev
      by_cases fault : r.status = .fault
      · cases permit fault
        simp [ev,fault,h.fault fault,Adapter.silenced a h.guarded h.raised,Journal.add]
      · cases pub : update r prev with
        | none => simp [ev,fault,h.normal fault,pub]
        | some p =>
          rcases p with ⟨tag,val⟩
          simp [ev,fault,h.normal fault,pub,ih tag val (follow _ _ pub)]

theorem Image.invoke (i : Image unit symbol wrapper handler) (script : Script (Data α)) (m : Machine α σ) (host : Host α) (fit : Fits wrapper.inputs args)
    (calls : host symbol (flat args) = some script.encode)
    (safe : Allowed handler.inputs i.signature.exceptional (m handler.worker) script state) :
    Callback.invoke unit wrapper.worker host m state args old = dialogue (m handler.worker) old script state := by
  have c := i.aligned.contract
  have eq := c.run (m := m) (old := old) script (i.aligned.target ▸ safe)
  simp [Callback.invoke,i.found,Adapter.invoke,c.send fit,i.aligned.name,calls,eq,i.aligned.target]

/-- After the first fault, even a hostile provider that requests
    more callbacks and reports success cannot cause another call
    of the selected worker, or publish a result. -/
theorem Image.first_fault (i : Image unit symbol wrapper handler) (m : Machine α σ)
    (fit : Fits handler.inputs args) (enabled : i.signature.exceptional = true)
    (response : m handler.worker args state = some (r,after_)) (fault_ : r.status = .fault)
    (retry : Bool → Slot → Script (Raw α)) :
    i.adapter.run m result (.call (flat args) previous retry) state false =
      some ⟨[⟨args,state,r,after_⟩],after_,⟨.fault,result⟩⟩ := by
  have c := enabled ▸ i.aligned.contract
  simp [Adapter.run,Trampoline.enter,c.pack fit,i.aligned.target,response,c.fault fault_,Adapter.silenced i.adapter c.guarded c.raised,Journal.add]

end Vive.C.Callback
