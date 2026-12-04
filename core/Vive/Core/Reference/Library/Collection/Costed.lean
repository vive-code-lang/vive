-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Reachable

/-! A caller with a variable-length worker needs a budget in
    the units of that worker. Reusing the collection instruction
    reader preserves all its slot and memory proofs. -/
namespace Vive.Core.Reference.Library.Collection

namespace Costed
abbrev Measure := Input → Nat
variable {c : Contract} {measure : Measure}
def spec (measure : Measure) (c : Contract) (r : Input) := {c.spec r with units:=measure r}
def env (measure : Measure) (b : Branch c) (x : Given b) := {(world b x) with units:=measure x.val}
abbrev Service (measure : Measure) (c : Contract) (p : Checked) := (b : Branch c) → Adapter.Summarize (env measure b) p
def reader (fn : Service measure c p) (b : Branch c) : Adapter.Reader (env measure b) p :=
  let old := Collection.reader p b
  { compare := old.compare, calculate := old.calculate,
    primitive := fun op f m => (old.primitive op f m).map fun h => ⟨h.ok,h.out,h.final,h.sound⟩
    worker := fn b }
theorem meaning (measure : Measure) (x : Given (c:=c) b) :
    (c.pattern b.out).eval (env measure b x)=spec measure c x.val := by
  change { (c.pattern b.out).eval (world b x) with units:=measure x.val }=_
  rw [Collection.meaning]; rfl
def cases_ (fn : Service measure c p) : Adapter.Cases (spec measure c) (Branch c) Scalar Term p where
  all := c.result.leaves.attach
  covers := by intro k; simp
  classify := classify c
  world := env measure
  pattern k := c.pattern k.out
  meaning _ x := meaning measure x
  reader := reader fn
def reachable (fn : Service measure c p) :
    Adapter.Family (fun x : Reachable.Domain c => spec measure c x.val) (Reachable.Choice c) Scalar Term p :=
  let all := Reachable.family c p
  { all := all.all, covers:=all.covers, input:=all.input, request:=all.request, complete:=all.complete
    pattern := all.pattern, world := fun b => env measure b.val
    meaning := fun _ x => meaning measure x
    reader := fun b => reader fn b.val }
def lift? (fn : Service measure c p) (encode : I → Input) (out : I → Adapter.Call)
    (same : ∀ x,spec measure c (encode x)=out x) (full : ∀ x,Reachable.full (out x)) (q : CheckedProc) :
    Option (Adapter.Implementation out p q) := do
  let h ← (reachable fn).certify? q
  return ⟨h.cost,fun x => by
    rw [←same]
    have ok : Reachable.full (spec measure c (encode x)) := by rw [same]; exact full x
    exact h.executes (Reachable.point c (encode x) ok)⟩
end Costed

end Vive.Core.Reference.Library.Collection
