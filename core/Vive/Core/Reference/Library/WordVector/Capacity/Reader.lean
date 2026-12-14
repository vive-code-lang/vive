-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordVector.Model
import Vive.Core.Reference.Library.Collection.Capacity.Laws
import Vive.Core.Reference.Library.Collection.Reader
import Vive.Core.Reference.Library.Collection.Dense.Edit.Reply

/-! Project the selected vector capacity operation onto the caller's
    retained vector, scalar inputs, result tag and unit. -/
namespace Vive.Core.Reference.Library.WordVector.Capacity
open Adapter
open Collection.Dense.Edit (Format)
open Collection.Capacity (Mode State)

inductive Operation where
  | reserve | reserveExact | shrinkTo | shrinkToFit
  deriving DecidableEq

namespace Operation
def name : Operation → String
  | .reserve => "reserve" | .reserveExact => "reserve_exact"
  | .shrinkTo => "shrink_to" | .shrinkToFit => "shrink_to_fit"

def public : List Operation := [.reserve,.reserveExact,.shrinkTo,.shrinkToFit]

def mode : Operation → Mode
  | .reserve => .reserve false | .reserveExact => .reserve true
  | .shrinkTo => .shrink false | .shrinkToFit => .shrink true

def args : Operation → Nat | .shrinkToFit => 0 | _ => 1
def raw (q : Operation) := Collection.Capacity.spec .vector q.mode
def spec (q : Operation) (format : Format) := format.returned (flow:=.status) ∘ q.raw

theorem preserves (q : Operation) (r : Collection.Capacity.Request .vector) :
    let v := Collection.Capacity.result r q.mode
    ({r.source with cap:=v.cap} : State).valid .vector ∧
      (v.ok = false → v.cap = r.source.cap ∧ v.mem.held = r.mem.held) := by
  refine ⟨Collection.Capacity.invariant r q.mode,?_⟩
  intro no
  obtain ⟨cap,mem⟩ := Collection.Capacity.denied r no
  exact ⟨cap,by rw [mem]⟩

end Operation

structure Certificate (p : Checked) (proc : CheckedProc) (q : Operation) where
  form : Collection.Dense.Edit.ReplyKind
  shape : form ∈ Collection.Dense.Edit.replyShapes proc q.args false
  worker : Implementation (q.spec form.format) p proc

def certify? (p : Checked) (proc : CheckedProc) (q : Operation) : Option (Certificate p proc q) :=
  (Collection.Dense.Edit.replyShapes proc q.args false).attach.findSome? fun ⟨form,h⟩ => do
    let paths := (Collection.Capacity.resize .vector q.mode).paths p
    let tagged ← form.format.read? (flow:=.status) paths (fun _ _ => ⟨_,rfl⟩) proc
    return ⟨form,h,tagged.cost,fun r => by
      have checked := tagged.executes r.input
      simpa only [Operation.spec,Operation.raw,Function.comp_apply,
        Collection.Capacity.exact .vector q.mode (by intro z;contradiction)] using checked⟩

end Vive.Core.Reference.Library.WordVector.Capacity
