-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Linked.Common

/-! Partition the append caller by the two initial lengths, the
    direction of transfer and whether the reservation succeeded. -/
namespace Vive.Core.Reference.Library.Collection

namespace Linked
namespace Append
open Transfer (Pair)
open Adapter
open Common (atom view number bit)
inductive Mark where | len (original : Bool) | total deriving DecidableEq
inductive Data where | orig (original : Bool) | reserved | sent | receiver deriving DecidableEq
abbrev Sym := Common.Slot Mark Data
abbrev Slots := Template Mark (Payload Mark Data)
abbrev Plan := Pattern Mark (Payload Mark Data)
structure Checks where
  emptyA : Bool
  emptyB : Bool
  rev : Bool
  pass : Bool
  deriving DecidableEq
def classify (x : Pair) := Checks.mk (decide (x.src.length=0)) (decide (x.dst.length=0)) (reverse x) (ok (side x (reverse x)))
abbrev Input (k : Checks) := Sample classify k
def every := [true,false].flatMap fun a => [true,false].flatMap fun b => [true,false].flatMap fun v => [true,false].map (Checks.mk a b v)
theorem covers (k : Checks) : k∈every := by rcases k with ⟨a,b,c,d⟩; cases a <;> cases b <;> cases c <;> cases d <;> decide

variable {k : Checks}
def current (x : Input k) := side x.val k.rev
def part (x : Input k) (b : Bool) := (side x.val b).src
def after (x : Input k) := prepare (current x)
def done (x : Input k) := finish (current x) k.rev
def env (x : Input k) : Env Mark Data where
  scalar | .len a => (part x a).length.toUInt64 | .total => (total (current x)).toUInt64
  object | .orig a => (part x a).arena.pack | .reserved => (after x).dst.arena.pack
         | .sent => (done x).src.arena.pack | .receiver => (done x).dst.arena.pack
  policy := x.val.src.policy
  memory i := if i=0 then x.val.src.mem else (after x).src.mem
  units := amount x.val
abbrev world (k : Checks) := World.structured (@env k)
def data (b : Bool) : Sym := atom (.orig b)
def size (b : Bool) : Sym := Common.number (.len b)
def input : Slots := #[data true,data false]
def path (k : Checks) : Route := if k.emptyB then .keep else if k.emptyA then .swap else Route.send k.rev k.pass
def outcome (path : Route) : Plan := match path with
  | .keep => ⟨input,true,input,0⟩
  | .swap => ⟨input,true,#[data false,data true],0⟩
  | .send rev pass =>
    if pass then ⟨input,true,#[atom .receiver,atom .sent],1⟩
    else if rev then ⟨input,false,#[data true,atom .reserved],1⟩ else ⟨input,false,#[atom .reserved,data false],1⟩
def pattern (k : Checks) := outcome (path k)
theorem reverseSide (x : Input k) : reverse x.val=k.rev := congrArg Checks.rev x.property
theorem tag (x : Input k) : ok (current x)=k.pass := by
  unfold current; rw [←reverseSide x]; exact congrArg Checks.pass x.property
theorem taken (x : Input k) : route x.val=path k := by
  have h : route x.val=path (classify x.val) := by simp [route,path,classify,sending,reverse]
  rw [h,x.property]
theorem lesser (x : Input k) : (current x).src.length=amount x.val := by
  unfold current; rw [←reverseSide x]; simp only [side,reverse,decide_eq_true_eq,amount]
  split <;> first | omega | (simp only [Pair.flip]; omega)
theorem sum (x : Input k) : total (current x)=total x.val := by unfold total current side; split <;> first | rfl | exact Nat.add_comm ..
theorem origPolicy (x : Input k) (b : Bool) : (part x b).policy=x.val.src.policy := by cases b <;> first | rfl | exact x.val.policy
theorem origMem (x : Input k) (b : Bool) : (part x b).mem=x.val.src.mem := by cases b <;> first | rfl | exact x.val.memory
theorem other (x : Input k) : (current x).dst=part x (!k.rev) := by unfold current part; cases k.rev <;> rfl
theorem used (x : Input k) : (done x).dst.mem=(after x).src.mem :=
  (done x).memory.trans (Pair.step_mem ..)
theorem meaning (k : Checks) (x : Input k) : (pattern k).eval (world k x)=spec x.val := by
  simp only [spec,result,taken x,pattern,path]
  by_cases e : k.emptyB
  · simp only [e,↓reduceIte]; rfl
  simp only [e,Bool.false_eq_true,↓reduceIte]
  by_cases j : k.emptyA
  · simp only [j,↓reduceIte]
    have h := x.val.memory
    change Call.mk _ _ _ _ _ _ x.val.src.mem = Call.mk _ _ _ _ _ _ x.val.dst.mem
    rw [h]; rfl
  simp only [j,Bool.false_eq_true,↓reduceIte]
  cases k.pass
  · cases k with | mk _ _ b _ => cases b <;> rfl
  · change Call.mk _ _ _ _ _ _ (after x).src.mem=Call.mk _ _ _ _ _ _ (done x).dst.mem
    rw [used]; rfl
end Append
end Linked

end Vive.Core.Reference.Library.Collection
