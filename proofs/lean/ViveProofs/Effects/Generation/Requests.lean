-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Elaboration.Problem
import ViveProofs.Effects.Generation.Flow

namespace ViveProofs.Effects.Generation

open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)

/-- The specialization queue grows while a body is inferred. A request
    keeps its position even when its callee generates further requests. -/
structure Queue (q z : Problem) : Prop where
  templates : z.templates = q.templates
  ordered : q.templateCalls.toList <+: z.templateCalls.toList

theorem Queue.same (ts : z.templates = q.templates) (reqs : z.templateCalls = q.templateCalls) : Queue q z :=
  ⟨ts,by simp [reqs]⟩

theorem Queue.then (a : Queue q z) (b : Queue z u) : Queue q u :=
  ⟨b.templates.trans a.templates,a.ordered.trans b.ordered⟩

instance : Std.Refl Queue := ⟨fun _ => .same rfl rfl⟩
instance : Trans Queue Queue Queue := ⟨Queue.then⟩

theorem Queue.index (h : Queue q z) (lt : i < q.templateCalls.size) :
    z.templateCalls[i]? = q.templateCalls[i]? := by
  obtain ⟨more,eq⟩ := h.ordered
  rw [← Array.getElem?_toList, ← eq, List.getElem?_append_left (by simpa using lt)]
  simp

def Request (requests : Array TemplateCall) (owner : String) (key : Nat × Nat) (name : String) :=
  ∃ r ∈ requests, r.functionName = owner ∧ r.site.key = key ∧ r.template.text = name

theorem Request.grow (h : Request xs owner key name) (prefix_ : xs.toList <+: ys.toList) :
    Request ys owner key name := by
  obtain ⟨req,mem,data⟩ := h
  exact ⟨req,Array.mem_toList.mp (prefix_.subset (Array.mem_toList.mpr mem)),data⟩

/-- Each resolved template reference has a pending request from its owner
    for the same name at the same site. -/
def Requested (ts : Std.HashMap String NumericTemplate) (owner : String)
    (sites : SiteMap (Var × Option CallTarget)) (queue : Array TemplateCall) :=
  ∀ (k : Nat × Nat) v n, sites[k]? = some (v,some (.procedure n)) → n ∈ ts → Request queue owner k n

theorem Requested.grow (h : Requested t f sites xs) (prefix_ : xs.toList <+: ys.toList) :
    Requested t f sites ys := fun k v n found hit => (h k v n found hit).grow prefix_

def Queued (q : Problem) := Requested q.templates q.functionName q.exprs q.templateCalls

end ViveProofs.Effects.Generation
