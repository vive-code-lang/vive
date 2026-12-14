-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Blend.Edit
import Vive.Core.Reference.Library.Adapter.Formula.Reader

namespace Vive.Core.Reference.Library.PackedKey.Blend
open Adapter
structure Input where
  key : Key
  slot : Nat
  start : Nat
  count : Nat
  wire : UInt64
  valid : slot < key.data.cells.size
  nonempty : 0<count
  inside : start+count≤8
  policy : RunPolicy
  mem : Memory
namespace Input
variable (x : Input)
def old := x.key.data.cells[x.slot]!
def value := replace x.old x.wire x.start x.count
def new := x.key.blend x.slot x.start x.count x.wire
def args (k : Key) := #[some k.data.owner,word x.slot.toUInt64,word x.start.toUInt64,word x.count.toUInt64,word x.wire]
def spec : Call := ⟨x.args x.key,x.mem,x.policy,0,true,x.args x.new,x.mem⟩
theorem fit : x.slot<UInt64.size := Nat.lt_trans x.valid x.key.data.fits
end Input

inductive Mark where | slot | start | count | wire | old deriving DecidableEq
abbrev Term := Formula Mark
abbrev Slot := Symbol Term Bool
def reg (m : Mark) : Slot := .word (.ref (.var m))
def row (b : Bool) : Template Term Bool := #[.object b,reg .slot,reg .start,reg .count,reg .wire]
def env (x : Input) : Env Mark Bool where
  scalar
    | .slot => x.slot.toUInt64 | .start => x.start.toUInt64 | .count => x.count.toUInt64
    | .wire => x.wire | .old => x.old
  object b := (if b then x.new else x.key).data.owner
  memory _ := x.mem
  policy := x.policy
abbrev world (x : Input) := Formula.adapt (env x)

def formula : Term :=
  let ones := Formula.lit Endian.maxWord
  let shift := Formula.binary .mul 8 (.var .start)
  let range := (ones <<< Formula.binary .mul 8 (8-.var .count)) >>> shift
  (.var .old &&& (range ^^^ ones)) ||| ((.var .wire >>> shift) &&& range)

theorem small (h : i<8) : (Endian.bits i).toUInt64 % 64 = (Endian.bits i).toUInt64 := by
  have lt : Endian.bits i<64 := by unfold Endian.bits;omega
  apply UInt64.mod_eq_of_lt
  rw [UInt64.lt_iff_toNat_lt,UInt64.toNat_ofNat_of_lt' (show Endian.bits i<2^64 by omega)];exact lt

theorem formula_eq (x : Input) : (world x).scalar formula=x.value := by
  have hi := x.inside
  have sub : 8-x.count.toUInt64=(8-x.count).toUInt64 := (UInt64.ofNat_sub (show x.count≤8 by omega)).symm
  have mul (n : Nat) : 8*n.toUInt64=(Endian.bits n).toUInt64 := (UInt64.ofNat_mul 8 n).symm
  let shifted := 8*x.start.toUInt64%64
  let window := (Endian.maxWord <<< ((8*(8-x.count.toUInt64))%64)) >>> shifted
  change formula.eval (env x).scalar = _
  simp only [formula,Formula.eval_band,Formula.eval_bor,Formula.eval_xor,Formula.eval_shr,Formula.eval_shl,Formula.eval_apply,Formula.eval_sub,Formula.eval_lit,Formula.eval_num,IR.Bin.eval]
  change (x.old &&& (window ^^^ Endian.maxWord)) ||| ((x.wire >>> shifted) &&& window) = x.value
  unfold window shifted
  have nz := x.nonempty
  rw [sub,mul,mul,small (show 8-x.count<8 by omega),small (show x.start<8 by omega)];rfl

end Vive.Core.Reference.Library.PackedKey.Blend
