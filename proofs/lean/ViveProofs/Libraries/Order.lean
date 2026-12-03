-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Module
import ViveProofs.Libraries.Contract
import Vive.Core.Reference.Library.Order.Reader

/-! Specialize the five functions of std.order at a nominal integer
    domain and prove the semantics of the selected application. -/
namespace ViveProofs.Libraries.Order
open Vive.Core Reference Library.Order
variable {o : Supplied.Origin} {s : Supplied.Snapshot o}

def signature (q : Operation) (ty : Vive.Surface.Ty) : Contract where
  parameters := List.replicate q.arity (.value,ty)
  result := if q.boolean then .named "Bool" else ty

structure Certificate (s : Supplied.Snapshot o) (root : String) (q : Operation) where
  entry : Entry s root
  ty : Vive.Surface.Ty
  domain : Domain
  range : entry.interval ty = some (domain.lo,domain.hi)
  nominal : (signature q ty).matches entry
  worker : Library.Order.Certificate entry.graph entry.proc q domain

def inspect (t : Supplied.Translation s root) (q : Operation) : Result (Certificate s root q) := do
  let e ← Entry.ofSelection t
  let some (_,ty) := e.source.fn.params[0]? | throw "order query needs a numeric domain"
  let some (lo,hi) := e.interval ty | throw "order query needs a declared nominal range"
  let some dom := Domain.get? lo hi | throw "unsupported order domain"
  if h : e.interval ty = some (dom.lo,dom.hi) ∧ (signature q ty).matches e then
    let some c := Library.Order.certify? e.graph e.proc q dom | throw s!"'{root}' does not implement {q.name}"
    return ⟨e,ty,dom,h.1,h.2,c⟩
  else throw s!"'{root}' has a different signature from std.order.{q.name}"

def certify (s : Supplied.Snapshot o) (root : String) (q : Operation) : Result (Certificate s root q) :=
  Supplied.certify s root >>= fun t => inspect t q

theorem Certificate.ordered (c : Certificate s root q) (r : Request) (h : admissible q c.domain r) :
    let d := c.domain
    let out := answer q d r
    ResultAt c.entry r.policy c.worker.worker.cost.fixed (frame q r none) r.mem true (frame q r (some out)) r.mem ∧
    readOut q d out = meaning q (d.read r.x) (d.read r.y) (d.read r.z) := by
  have run := c.entry.resultAt (c.worker.worker.executes r)
  exact ⟨by simpa [Library.Order.spec,Library.Adapter.Cost.bound,h] using run,exact_value ..⟩

theorem Certificate.refusal (c : Certificate s root q) (r : Request) (h : ¬admissible q c.domain r) :
    ResultAt c.entry r.policy c.worker.worker.cost.fixed (frame q r none) r.mem false (frame q r none) r.mem := by
  have run := c.entry.resultAt (c.worker.worker.executes r)
  simpa [Library.Order.spec,Library.Adapter.Cost.bound,h] using run

theorem Certificate.reversed (c : Certificate s root .within) (r : Request) (h : admissible .within c.domain r)
    (lt : c.domain.read r.z < c.domain.read r.y) :
    ResultAt c.entry r.policy c.worker.worker.cost.fixed (frame .within r none) r.mem true (frame .within r (some 0)) r.mem := by
  rw [←Library.Order.reversed _ _ lt]; exact (c.ordered r h).1

def moduleSpec (o : Supplied.Origin) (range : Int × Int) : Interface Operation o where
  name := "std.order"
  forwarding := true
  range := range
  operations := Operation.all
  covers := by intro q; cases q <;> decide
  root := Operation.name
  Claim s q := {c : Certificate s q.name q // (c.domain.lo,c.domain.hi) = range}
  select q t := do
    let c ← inspect t q
    if h : (c.domain.lo,c.domain.hi) = range then return ⟨c,h⟩
    else throw "order specialization has different bounds"

def certifyModule (s : Supplied.Snapshot o) (range := Forwarding.fullWord) := (moduleSpec o range).certify s
end ViveProofs.Libraries.Order
