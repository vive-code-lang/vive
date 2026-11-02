-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std

namespace Vive.Core.IR.ValueIdentity

/-- Each class contains distinct, currently equal word slots. The first slot
    names the value for reads. Singletons are implicit. -/
structure Facts where
  private mk ::
  private classes : List (List Nat)
  deriving BEq, Inhabited

def empty : Facts := ⟨[]⟩

private def classOf (facts : Facts) (slot : Nat) := facts.classes.find? (·.contains slot)

@[inline] def representative (facts : Facts) (slot : Nat) : Nat :=
  ((classOf facts slot).bind List.head?).getD slot

def members (facts : Facts) (slot : Nat) : List Nat :=
  (classOf facts slot).getD [slot]

def equivalent (facts : Facts) (a b : Nat) : Bool :=
  a == b || (classOf facts a).any (·.contains b)

private def class? : List Nat → Option (List Nat)
  | xs@(_ :: _ :: _) => some xs
  | _ => none

/-- Killing the original source can leave its surviving copies equal. -/
def forget (facts : Facts) (writes : List Nat) : Facts :=
  if facts.classes.isEmpty || writes.isEmpty then facts else
    ⟨facts.classes.filterMap fun xs => class? (xs.filter fun slot => !writes.contains slot)⟩

def copy (facts : Facts) (dst src : Nat) : Facts :=
  if equivalent facts dst src then facts else
    let kept := forget facts [dst]
    match classOf kept src with
    | none => ⟨[src, dst] :: kept.classes⟩
    | some xs => ⟨(xs ++ [dst]) :: kept.classes.filter (· != xs)⟩

/-- Intersect the equivalence relations, preserving the left representative
    when it survives. Index the right side so unrelated classes never meet. -/
def meet (left right : Facts) : Facts := Id.run do
  if left.classes.isEmpty || right.classes.isEmpty then return empty
  if left == right then return left
  let mut index : Std.HashMap Nat Nat := {}
  for ys in right.classes do
    if let root :: _ := ys then
      for slot in ys do index := index.insert slot root
  let mut fragments := #[]
  for xs in left.classes do
    let mut buckets : Std.HashMap Nat Nat := {}
    for slot in xs do
      if let some root := index[slot]? then
        match buckets[root]? with
        | some i => fragments := fragments.modify i (slot :: ·)
        | none =>
          buckets := buckets.insert root fragments.size
          fragments := fragments.push [slot]
  return ⟨fragments.toList.filterMap fun xs => (class? xs).map List.reverse⟩

end Vive.Core.IR.ValueIdentity
