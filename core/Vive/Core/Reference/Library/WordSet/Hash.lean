-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Digest
import Vive.Core.Reference.Library.WordDeque.Image
import Vive.Core.Reference.Library.Adapter.Formula.Reader
import Vive.Core.Reference.Library.Adapter.Structure

/-! Every chain lookup and rehash borrows its key. Word placement
    uses the final mixer directly. -/
namespace Vive.Core.Reference.Library.WordSet

abbrev hash := Vive.Collections.mixKey

class Key (K : Type) extends WordDeque.Resident K where
  digest : K → UInt64
  work : K → Nat

instance : Key UInt64 where
  toResident := inferInstance
  digest := hash
  work _ := 0

@[simp] theorem word_digest (w : UInt64) : Key.digest w=hash w := rfl

namespace Hash
open Adapter
abbrev Term := Formula Unit
def key : Term := .var ()
def result : Term := Digest.finish key
theorem formula (w : UInt64) : result.eval (fun _ => w)=hash w := rfl

structure Input (K : Type := UInt64) where
  w : K
  m : Memory
  policy : RunPolicy
variable {K : Type} [Key K]
def spec (x : Input K) : Call :=
  let arg := some (.reference (WordDeque.Resident.value x.w))
  ⟨#[arg,none],x.m,x.policy,Key.work x.w,true,#[arg,word (Key.digest x.w)],x.m⟩

private def pat : Pattern Term (Payload Term Unit) :=
  let arg := Symbol.object (.ref (.word (.ref key)))
  ⟨#[arg,.vacant],true,#[arg,.word (.ref result)],0⟩
private def values (x : Input) : Env Unit Unit where
  scalar _ := x.w
  object _ := .word 0
  policy := x.policy
  memory _ := x.m
private def env (x : Input) := Formula.adapt (values x)
private def worker (p : Checked) : Reader (World.structured env) p where
  primitive := structured? env
  calculate := Formula.calculate values

abbrev Certificate (p : Checked) (q : CheckedProc) (K : Type := UInt64) [Key K] :=
  Implementation (spec (K:=K)) p q
class Select (K : Type) [Key K] where
  read? : ∀ p q, Option (Certificate p q K)

instance : Select UInt64 where
  read? p q := do
    let c ← (worker p).check q pat.args pat.out true
    return ⟨c.cost,fun x => c.executes x⟩

end Hash

end Vive.Core.Reference.Library.WordSet
