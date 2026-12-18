-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Mapped.Worker.Execution
import Vive.C.Scalar.Effects.Writes

/-! Identify C cells that keep their entry value. Each label leaves
the cell alone and no nested call receives its address. This allows
several value parameters to originate in the same caller cell. -/
namespace Vive.C.Mapped.Body

def Block.keeps (vs : Vars) (i : Nat) : Block → Bool
  | .owner op => i != op.destination && some i != op.second
  | .guarded _ cold hot => cold.keeps vs i && hot.keeps vs i
  | .ordered r _ => decide (i ∉ destinations r.iteration)
  | .extract _ _ ids .. => decide (i ∉ ids)
  | .product op _ => decide (i ∉ op.writes)
  | .fragment f => decide (Scalar.Effects.Stable vs.address i (.transfer f))
  | .inject d .. | .assign d .. | .get d .. => i != d
  | .call site => (site.referent i).isNone
  | _ => true

def constant (w : Function) (i : Nat) := w.blocks.all (·.2.keeps w.vars i)

def Same (w : Function) (before after_ : Cells) := ∀ i, constant w i → after_ i = before i

theorem Same.refl (w : Function) (s : Cells) : Same w s s := fun _ _ => rfl

theorem Same.trans (x : Same w a b) (y : Same w b c) : Same w a c :=
  fun i h => (y i h).trans (x i h)

end Vive.C.Mapped.Body
