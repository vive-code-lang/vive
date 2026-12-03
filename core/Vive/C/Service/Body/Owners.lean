-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scalars
import Vive.C.Service.Body.Effect

/-!
# Owners in the C service

The runtime admits by bank and epoch, checks the LP64 allocation
extent and issues the owner only on success. The helper contract
provides storage for in-range, admitted requests. Reads from an
uninitialized overwrite allocation have no defined value. A copied
descriptor keeps its allocation identity across transfers.
-/
namespace Vive.C.Service.Body
open Mapped.Owners (Operation)

def drop (w : World) (f : Frame) (i : Nat) : Option World := do
  let .owner where_ ← get w f i | none
  let some addr := where_ | return w
  let b ← w.heap[addr]?.join
  let released := b.stamp.elim w.released w.released.push
  set {w with heap := w.heap.set! addr none,released} f i (.owner none)

private def insert (w : World) (f : Frame) (dst : Nat) (b : Buffer) :=
  set {w with heap := w.heap.push (some b)} f dst (.owner (some w.heap.size))

private def grow (w : World) (f : Frame) (dst count : Nat) : Option World := do
  let b ← buffer w f dst
  if count ≤ b.count then return w
  let .owner ptr ← get w f dst | none
  let old := ptr.elim w.heap (fun addr => w.heap.set! addr none)
  let initial (i : Fin count) := if h : i.val < b.count then b.initial ⟨i.val,h⟩ else some 0
  insert {w with heap := old} f dst {b with count,initial}

private def fresh (kind : Allocation) (f : Frame) (w : World) (count : Nat) : Option Buffer :=
  match kind with
  | .grow => none
  | .fresh flavor segments => do
    guard (segments.all (fun (p,n) => p+n ≤ count))
    let zeroed := fun i => flavor == .zeroed || segments.any (fun (p,n) => p ≤ i && i < p+n)
    return {count,initial := fun i => if zeroed i.val then some 0 else none}
  | .values xs => do
    guard (xs.length == count)
    let values ← xs.mapM (eval f w)
    return {count,words := Std.HashMap.ofList (values.zipIdx.map Prod.swap)}

private def perform (a : Active) (i dest : Nat) (size : UInt64) (kind : Allocation)
    (row : Row) (yes no : String) (allowed : Bool) : Option Status := do
  let w := a.world
  let f := a.frame
  if !allowed || size.toNat > Mapped.Owners.limit then return a.jump w no
  if kind == .grow then return a.jump (← grow w f dest size.toNat) yes
  if row.next.toNat == 2^64-1 then return a.jump w no
  let b ← fresh kind f w size.toNat
  let allocated ← insert w f dest {b with stamp := some (row.bank,row.next)}
  let issued ← setBank allocated f i {row with next := row.next+1}
  return a.jump issued yes

def allocation (a : Active) (i dest : Nat) (n : Scalar.Expr) (kind : Allocation)
    (yes no : String) : Effect (Option Status) :=
  match eval a.frame a.world n,bankAt a.world a.frame i with
  | some size,some row => .allocate (some (row.bank,row.next)) (perform a i dest size kind row yes no)
  | _,_ => .fixed none

def access (a : Active) : Operation → Option Status
  | .load dst src index next bad => do
    let b ← buffer a.world a.frame src
    let i ← arg a.frame a.world index
    if i.toNat ≥ b.count then return a.jump a.world (← bad)
    let w ← set a.world a.frame dst (.word (← b.get i.toNat))
    return a.jump w next
  | .store src index value next bad => do
    let b ← buffer a.world a.frame src
    let i ← arg a.frame a.world index
    if i.toNat ≥ b.count then return a.jump a.world (← bad)
    let x ← arg a.frame a.world value
    let w ← storeBuffer a.world a.frame src {b with words := b.words.insert i.toNat x}
    return a.jump w next
  | .drop dst next => do return a.jump (← drop a.world a.frame dst) next
  | .allocate .. => none

/-- An overlapping memmove reads the complete pre-copy source.
The disjoint memcpy requires separate byte ranges. -/
def Copy.run (a : Active) (op : Copy) (yes no : String) : Option Status := do
  let f := a.frame
  let w := a.world
  let i := (← eval f w op.to_).toNat
  let j := (← eval f w op.from_).toNat
  let n := (← eval f w op.count).toNat
  let dst ← buffer w f op.dst
  let src ← buffer w f op.src
  if i+n > dst.count || j+n > src.count then return a.jump w no
  if n == 0 then return a.jump w yes
  let .owner d ← get w f op.dst | none
  let .owner s ← get w f op.src | none
  guard (!op.disjoint || d != s || i+n ≤ j || j+n ≤ i)
  let initial := fun p => if i ≤ p && p < i+n then src.get (p-i+j) else dst.get p
  return a.jump (← storeBuffer w f op.dst {dst with initial := fun p => initial p.val,words := {}}) yes

end Vive.C.Service.Body
