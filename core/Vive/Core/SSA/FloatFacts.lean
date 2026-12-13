-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.IR
import Vive.IEEE.Bits

namespace Vive.Core.SSA.FloatFacts

/-- No ordered negative result. Zeros of either sign and NaNs are allowed.
    This fact licenses an IEEE square root, never a reassociation or the
    removal of an operation that can set floating exception flags. -/
private partial def inDomain (g : Graph) (v : Value) : StateM (Std.HashMap Value Bool) Bool := do
  if let some answer := (← get)[v]? then return answer
  modify (·.insert v false)
  let read := fun (b : Binding) => match b with
    | .value _ (some x) .. => inDomain g x
    | _ => pure false
  let same := fun (a b : Binding) => match a,b with
    | .value _ (some x) .., .value _ (some y) .. => x == y && x != .vacant
    | _,_ => false
  let answer ← match v with
    | .result pc _ true => do
      let .step (.scalar _ op) .. := g.sites[pc]!.instruction | pure false
      match op with
      | .ofInt _ r _ => pure (!r.signed)
      | .sqrt .. => pure true
      | .fromBits p (.literal n) => pure (decide (n.toNat ≤ 2^(p.width-1)))
      | .convert _ _ a => read a
      | .binary _ .add a b => pure ((← read a) && (← read b))
      | .binary _ .mul a b => pure (same a b || ((← read a) && (← read b)))
      | .fma _ a b c => pure ((same a b || ((← read a) && (← read b))) && (← read c))
      | _ => pure false
    | _ => pure false
  modify (·.insert v answer)
  return answer

def roots (g : Graph) : Std.HashSet Nat := Id.run do
  let mut memo := {}
  let mut sites := {}
  for h : pc in [:g.sites.size] do
    let .step (.scalar _ (.sqrt _ (.value _ (some a) ..))) .. := g.sites[pc].instruction | continue
    let (proved,cache) := (inDomain g a).run memo
    memo := cache
    if proved then sites := sites.insert pc
  return sites

end Vive.Core.SSA.FloatFacts
