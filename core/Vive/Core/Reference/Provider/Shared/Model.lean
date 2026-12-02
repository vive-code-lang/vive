-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Provider.Shared.Schedule

/-! A possible host for the Reference scheduler. An external script
    supplies scalar results, waits and refusals. Only the bank supplies
    the shared descriptor, through its four typed transfer operations. -/
namespace Vive.Core.Reference.Provider.Shared
open Interleaving

private theorem Port.key_unchanged (port : Port d) (args : Slots) (out : Effect) (v : Option Value) :
    port.key? args {out with slots := out.slots.set! port.position v} = port.key? args out := by
  have same : (out.slots.set! port.position v)[port.handle]! = out.slots[port.handle]! := by
    simp [CallInventory.value_eq_join,port.different]
  simp only [Port.key?,Provider.observe,port.resource,Option.map,same]

/-- A successful transfer never takes the value of a staged buffer on
    trust. Other fields follow the usual branch-dependent C staging. -/
def deliver (d : Proc) (args : Slots) (out : Effect) (bank : Bank) :
    Result {result : Effect × Bank // accepts d args result.1 bank result.2} :=
  if ok : out.ok then
    match selected : port? d with
    | none => .ok ⟨(out,bank),by simp [accepts,ok,selected]⟩
    | some port =>
      let prepared := {out with slots := commit d args out.slots true}
      match identified : port.key? args prepared with
      | none => .error "missing shared resource identity"
      | some key =>
        match moved : takeStep port.element port.role (bank key) args[port.position]! with
        | none => .error "the provider cannot transfer this buffer"
        | some (cell,value) =>
          let next := {prepared with slots := prepared.slots.set! port.position value}
          .ok ⟨(next,install bank key cell),by
            have ready : next.ok = true := ok
            simp only [accepts,ready,if_true,selected]
            refine ⟨key, (port.key_unchanged args prepared value).trans identified,cell,?_,rfl⟩
            have inside : port.position < prepared.slots.size := by
              simp only [prepared,commit,Array.size_ofFn]
              exact (List.getElem?_eq_some_iff.mp port.formal).1
            have posted : next.slots[port.position]! = value := by
              rw [CallInventory.value_eq_join]
              simp [next,inside]
            simpa only [Port.post,posted] using moved⟩
  else .ok ⟨(out,bank),by simp [accepts,ok]⟩

/-- Independent host state is optional. A waiting driver leaves the
    bank unchanged and may be scheduled again. -/
def withBank (raw : Hosted.Driver σ) : Hosted.Driver (σ × Bank) := fun d args mem host => do
  let (reply,s) ← raw d args mem host.1
  match reply with
  | none => return (none,s,host.2)
  | some out =>
    let result ← deliver d args out host.2
    return (some result.val.1,s,result.val.2)

theorem law (raw : Hosted.Driver σ) : Law p (withBank raw) Prod.snd := by
  constructor
  · intro d args mem host after waiting
    obtain ⟨⟨result,s⟩,_,process⟩ := Result.bind_ok waiting
    cases result
    · cases process; rfl
    · obtain ⟨_,_,bad⟩ := Result.bind_ok process
      cases bad
  · intro d args mem host out after _ ran
    obtain ⟨⟨result,s⟩,_,process⟩ := Result.bind_ok ran
    cases result
    · cases process
    · obtain ⟨delivered,_,done⟩ := Result.bind_ok process
      cases done
      exact delivered.property

end Vive.Core.Reference.Provider.Shared
