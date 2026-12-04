-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Managed.Demand
import Vive.C.Objects.Managed.Values

namespace Vive.Core.Native.ObjectC.Managed
open Reference
open C.Objects.Managed (Contents Members Output)
namespace Source

mutual
def value : Contents → Value
  | .word n => .word n
  | .product xs => .record (values xs)
  | .buffer n xs => .buffer n (values xs).toArray

def values : Members → List Value
  | .nil => []
  | .cons x xs => value x :: values xs
end

private def collect (each : (v : Value) → Option {x : Contents // value x = v}) :
    (xs : List Value) → Option {result : Members // values result = xs}
  | [] => some ⟨.nil,rfl⟩
  | v::vs => do
    let ⟨item,same⟩ ← each v
    let ⟨rest,ok⟩ ← collect each vs
    return ⟨.cons item rest,by rw [values,same,ok]⟩

def read : Nat → (v : Value) → Option {x : Contents // value x = v}
  | 0,_ => none
  | _+1,.word n => some ⟨.word n,rfl⟩
  | k+1,.record xs => do
    let ⟨items,same⟩ ← collect (read k) xs
    return ⟨.product items,by rw [value,same]⟩
  | k+1,.buffer cap xs => do
    let ⟨items,same⟩ ← collect (read k) xs.toList
    return ⟨.buffer cap items,by rw [value,same,Array.toArray_toList]⟩
  | _+1,_ => none

abbrev Final := Bool × Slots × Memory

def Agrees (idx : Nat) (s : Final) (o : Output) :=
  s.1 = o.value.isSome ∧ s.2.1[idx]? = some (o.value.map value) ∧
    s.2.2.attempts = o.attempts ∧ s.2.2.held = o.held

def report (depth idx : Nat) (out : Final) : Option {o : Output // Agrees idx out o} :=
  match v : out.2.1[idx]? with
  | none => none
  | some none =>
    if fail_ : out.1 = false then some ⟨⟨none,out.2.2.attempts,out.2.2.held⟩,fail_,v,rfl,rfl⟩ else none
  | some (some x) => do
    let y ← read depth x
    if ok : out.1 = true then
      return ⟨⟨some y.val,out.2.2.attempts,out.2.2.held⟩,ok,by simp [y.property,v],rfl,rfl⟩
    none

end Source

end Vive.Core.Native.ObjectC.Managed
