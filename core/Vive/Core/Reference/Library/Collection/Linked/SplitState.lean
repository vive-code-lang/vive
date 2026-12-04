-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Linked.Split
import Vive.Core.Reference.Library.Collection.Linked.Common

/-! The split wrapper distinguishes invalid cuts, allocation
    refusal and the direction selected for its shorter side. -/
namespace Vive.Core.Reference.Library.Collection

namespace Linked
namespace Split
open Adapter
inductive Mark where | len | cut | rest deriving DecidableEq
inductive Object where | source | fresh | kept | moved deriving DecidableEq
abbrev Sym := Common.Slot Mark Object
abbrev Slots := Template Mark (Payload Mark Object)
abbrev Plan := Pattern Mark (Payload Mark Object)
structure Checks where
  valid : Bool
  grant : Bool
  back : Bool
  deriving DecidableEq
def classify (s : Request) := Checks.mk (decide (inside s)) (issued s) (backward s)
abbrev Input (k : Checks) := Sample classify k
def all := [true,false].flatMap fun v => [true,false].flatMap fun x => [true,false].map (Checks.mk v x)
theorem covers (k : Checks) : k∈all := by rcases k with ⟨a,b,c⟩; cases a <;> cases b <;> cases c <;> decide
variable {k : Checks}
def left (x : Input k) := move x.val k.back
def size (s : Request) : Mark → UInt64
  | .len => (length s).toUInt64 | .cut => s.cut | .rest => (tail s).toUInt64
def env (x : Input k) : Env Mark Object where
  scalar := size x.val
  object
    | .source => x.val.src.arena.pack | .fresh => (fresh x.val).arena.pack
    | .kept => (left x).src.arena.pack | .moved => (left x).dst.arena.pack
  policy := x.val.src.policy
  memory i := if i=0 then x.val.src.mem else (allocation x.val).final
  units := amount x.val
abbrev world (k : Checks) := World.structured (@env k)
def qty (k : Checks) := if k.back then Mark.rest else Mark.cut
abbrev num (x : Mark) : Sym := Common.number x
abbrev obj (x : Object) : Sym := Common.atom x
def fields : Slots := #[obj .source,num .cut,.vacant]
def keep (b : Bool) : Slots :=
  if b then #[obj .kept,num .cut,obj .moved] else #[obj .moved,num .cut,obj .kept]
def pattern (k : Checks) : Plan :=
  let ok := k.valid && k.grant
  ⟨fields,ok,if ok then keep k.back else fields,if k.valid then 1 else 0⟩
theorem valid (x : Input k) : decide (inside x.val)=k.valid := congrArg Checks.valid x.property
theorem grant (x : Input k) : issued x.val=k.grant := congrArg Checks.grant x.property
theorem back (x : Input k) : backward x.val=k.back := congrArg Checks.back x.property
theorem inside_ (x : Input k) : inside x.val ↔ k.valid := by rw [←valid x]; simp
theorem capacity (x : Input k) : size x.val (qty k)=(amount x.val).toUInt64 := by
  rw [qty,←back x,backward]
  unfold amount
  by_cases h : tail x.val≤count x.val
  · simp [h,Nat.min_eq_right h,size]
  · simp only [h,decide_false,Bool.false_eq_true,↓reduceIte,Nat.min_eq_left (Nat.le_of_not_ge h),size]
    simp [count]
theorem result_eq (x : Input k) : result x.val=Append.side (left x) k.back := by rw [result,back x]; rfl
private theorem out_eq (x : Input k) : (world k x).slots (keep k.back) = out x.val (result x.val) := by
  rw [result_eq]
  unfold keep Append.side
  split <;> rfl
theorem meaning (k : Checks) (x : Input k) : (pattern k).eval (world k x)=spec x.val := by
  have v := inside_ x
  simp only [pattern,Pattern.eval,spec,accepted,valid x,grant x,v]
  cases k.valid <;> cases k.grant <;> first | rfl | (simp only [Bool.true_and,↓reduceIte,out_eq]; rfl)
end Split
end Linked

end Vive.Core.Reference.Library.Collection
