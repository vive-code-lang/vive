-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Batch
import Vive.Core.Reference.Library.Collection.Derive.Graph
import Vive.Core.Reference.Library.Collection.Decode.Frame

/-! A closed contract is derived from the checked named procedure
    before selecting the specialized graph. Both procedures must
    satisfy that contract for every assignment of its named inputs. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Closed
open Reference.Library
variable {lib : Inventory files} {q : Query lib}

def original (q : Query lib) := lib.checked.procedure q.proc.name
def infer (q : Query lib) (proc : CheckedProc) := Collection.Derive.candidate lib.checked proc
  (Collection.Derive.inputs lib.checked proc q.types)

structure Certificate (s : Selected q) where
  named : CheckedProc
  original_ : original q=.ok named
  arity : s.proc.decl.args.length=named.decl.args.length
  contract : Collection.Contract
  derived : infer q named=.ok contract
  before : Adapter.Implementation contract.spec lib.checked named
  after : Adapter.Implementation contract.spec s.graph s.proc

def certify (s : Selected q) : Result (Certificate s) :=
  match src : original q with
  | .error why => .error why
  | .ok proc => match h : infer q proc with
    | .error why => .error why
    | .ok c => do
      if same : s.proc.decl.args.length=proc.decl.args.length then
        let some before := c.certify? lib.checked proc | throw "named graph rejected the candidate"
        let some after := c.certify? s.graph s.proc | throw "specialized graph rejected the candidate"
        return ⟨proc,src,same,c,h,before,after⟩
      else throw "specialization changed the public frame width"

variable {s : Selected q}
theorem Certificate.run (c : Certificate s) (x : Collection.Input) :
    let call := c.contract.spec x
    call.runs lib.checked c.named (c.before.cost.bound call.units) ∧
      call.runs s.graph s.proc (c.after.cost.bound call.units) :=
  ⟨c.before.executes x,c.after.executes x⟩
theorem Certificate.input (c : Certificate s) :
    c.contract.input=Collection.Derive.inputs lib.checked c.named q.types :=
  (Collection.Derive.shape c.derived).1
theorem Certificate.width (c : Certificate s) (x : Collection.Input) :
    (c.contract.spec x).args.size=c.named.decl.args.length ∧ (c.contract.spec x).out.size=c.named.decl.args.length := by
  have h := Collection.Derive.shape c.derived
  simp [Collection.Contract.spec,Collection.interpret,h.1,h.2 x,Collection.Derive.inputs]

open Reference
def published (p : Checked) (proc : CheckedProc) (call : Adapter.Call) (fuel : Nat) :=
  match Machine.exec p call.policy fuel (Machine.frame proc call.args) [] call.initial with
  | .ok (.returned ok slots,m) => some (ok,slots.toList.take proc.decl.args.length,m)
  | _ => none
def response (call : Adapter.Call) := some (call.ok,call.out.toList,call.final)
private theorem observes (h : call.out.size=proc.decl.args.length) (executes : Adapter.Call.runs call p proc n)
    (enough : n≤fuel) : published p proc call fuel=response call := by
  obtain ⟨f,done,frame⟩ := Returns.extend executes enough
  unfold published
  rw [done,←h]
  unfold Prefix at frame
  simp only [frame]; rfl

theorem Certificate.preserved (c : Certificate s) (x : Collection.Input)
    (a : c.before.cost.fixed ≤ sourceFuel) (b : c.after.cost.fixed ≤ targetFuel) :
    let call := c.contract.spec x
    published lib.checked c.named call sourceFuel=response call ∧
    published s.graph s.proc call targetFuel=response call := by
  have width := (c.width x).2
  exact ⟨observes width (c.run x).1 a,observes (width.trans c.arity.symm) (c.run x).2 b⟩
def Certificate.realizes (c : Certificate s) (policy : RunPolicy) (m : Memory) (args : Slots) (out : Reference.Effect) :=
  out.slots.size=s.proc.decl.args.length ∧
  Returns lib.checked policy c.before.cost.fixed (Machine.frame c.named args) m out.ok out.slots out.mem ∧
  Returns s.graph policy c.after.cost.fixed (Machine.frame s.proc args) m out.ok out.slots out.mem

def Certificate.evaluate? (c : Certificate s) (policy : RunPolicy) (m : Memory) (args : Slots) :
    Option {out // c.realizes policy m args out} := do
  let ⟨x,h⟩ ← c.contract.decode? policy m args
  let call := c.contract.spec x
  return ⟨⟨call.ok,call.out,call.final⟩,by
    obtain ⟨rfl,rfl,rfl⟩ := h
    exact ⟨(c.width x).2.trans c.arity.symm,c.run x⟩⟩
end Closed

end ViveProofs.Libraries.Authored
