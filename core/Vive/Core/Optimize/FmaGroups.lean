-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program

namespace Vive.Core.FmaGroups

/-- Follow real success edges. No effect, branch or call can be skipped. -/
inductive Path (f : CheckedProc) : Nat → List Op → Nat → Prop where
  | nil : Path f pc [] pc
  | step (hit : f.code[pc]? = some (.step op yes no)) (rest : Path f yes ops last) :
      Path f pc (op :: ops) last

private structure Trace (f : CheckedProc) (pc : Nat) where
  ops : List Op
  last : Nat
  path : Path f pc ops last

private def trace (f : CheckedProc) (pc : Nat) : Nat → Option (Trace f pc)
  | 0 => some ⟨[],pc,.nil⟩
  | n+1 => do
    match hit : f.code[pc]? with
    | some (.step op yes _) =>
      let tail ← trace f yes n
      return ⟨op :: tail.ops, tail.last, .step hit tail.path⟩
    | _ => none

/-- Discover argument roles from their uses. The caller can put the two input
    views, the offset and the accumulator in any formal order. -/
structure Operands where
  left : Nat
  right : Nat
  index : Nat
  acc : Nat

private def operands? : List Op → Option Operands
  | [.byteLoad u left (.reg i) .u32le, .byteLoad v right (.reg j) .u32le,
     .scalar x (.fromBits .binary32 (.reg u')), .scalar y (.fromBits .binary32 (.reg v')),
     .scalar acc (.fma .binary32 x' y' previous)] => do
    guard (i == j && acc == previous && u == u' && v == v' && x == x' && y == y')
    guard (4 ≤ u && 4 ≤ v && 4 ≤ x && 4 ≤ y && u != v && x != y)
    guard ([left,right,i,acc].Nodup)
    return ⟨left,right,i,acc⟩
  | _ => none

structure Leaf (f : CheckedProc) where
  operands : Operands
  ops : List Op
  last : Nat
  path : Path f 0 ops last
  shape : operands? ops = some operands
  terminal : f.code[last]? = some (.ret true)

private def leaf? (f : CheckedProc) : Option (Leaf f) := do
  guard (f.decl.nativeLeaf.isNone && f.decl.args.length == 4 && f.decl.args.all (·.live))
  let t ← trace f 0 5
  match shape : operands? t.ops with
  | some roles =>
    let args ← [roles.left,roles.right,roles.index,roles.acc].mapM fun i => f.decl.args[i]?
    guard (args.map (·.ty.byteCarrier) == [.bytes,.bytes,.word,.fp .binary32])
    match endAt : f.code[t.last]? with
    | some (.ret true) => return ⟨roles,t.ops,t.last,t.path,shape,endAt⟩
    | _ => none
  | none => none

structure Lane where
  left : Nat
  right : Nat
  index : Nat
  acc : Nat
  offset : Nat

private def decode (name : String) (roles : Operands) : List Op → Option Lane
  | [.set index (.lit offset), .call target [] args []] => do
    guard (name == target && args.length == 4 && args[roles.index]? == some index)
    return ⟨← args[roles.left]?, ← args[roles.right]?, index, ← args[roles.acc]?, offset.toNat⟩
  | _ => none

private def decodeAll (name : String) (roles : Operands) : Nat → List Op → Option (List Lane)
  | 0, [] => some []
  | n+1, a :: b :: rest => do return (← decode name roles [a,b]) :: (← decodeAll name roles n rest)
  | _, _ => none

private theorem decoded_count {n : Nat} {ops : List Op} {lanes : List Lane}
    (decoded : decodeAll name roles n ops = some lanes) : lanes.length = n := by
  induction n generalizing ops lanes with
  | zero =>
    cases ops <;> simp [decodeAll] at decoded
    subst lanes; rfl
  | succ n ih =>
    cases ops with
    | nil => simp [decodeAll] at decoded
    | cons a rest =>
      cases rest with
      | nil => simp [decodeAll] at decoded
      | cons b tail =>
        cases head : decode name roles [a,b] with
        | none => simp [decodeAll,head] at decoded
        | some lane =>
          cases more : decodeAll name roles n tail with
          | none => simp [decodeAll,head,more] at decoded
          | some ls =>
            simp [decodeAll,head,more] at decoded
            subst lanes
            simp [ih more]

/-- The jump back enters the original continuation. If either input is short,
    the original sequence executes from its first instruction. -/
structure Group (p : Checked) (f : CheckedProc) (pc : Nat) where
  name : String
  worker : CheckedProc
  resolved : p.procs.find? (·.decl.name == name) = some worker
  leaf : Leaf worker
  first : Lane
  lanes : List Lane
  last : Nat
  ops : List Op
  path : Path f pc ops last
  decoded : decodeAll name leaf.operands 8 ops = some lanes
  distinct : (lanes.map (·.acc)).Nodup
  ordered : ∀ pair ∈ lanes.zipIdx, pair.1.offset = first.offset + 4 * pair.2

def find? (p : Checked) (f : CheckedProc) (pc : Nat) : Option (Group p f pc) := do
  let t ← trace f pc 16
  let _ :: .call name .. :: _ := t.ops | none
  match resolved : p.procs.find? (·.decl.name == name) with
  | some worker =>
    let leaf ← leaf? worker
    match decoded : decodeAll name leaf.operands 8 t.ops with
    | some lanes =>
      let first ← lanes.head?
      guard (first.offset + 32 ≤ 2^64 - 1)
      guard (lanes.all fun l => l.left == first.left && l.right == first.right &&
        l.index == first.index && l.acc != l.index && l.acc != l.left && l.acc != l.right)
      if ordered : ∀ pair ∈ lanes.zipIdx, pair.1.offset = first.offset + 4 * pair.2 then
        if distinct : (lanes.map (·.acc)).Nodup then
          return ⟨name,worker,resolved,leaf,first,lanes,t.last,t.ops,t.path,decoded,distinct,ordered⟩
        else none
      else none
    | none => none
  | none => none

theorem lane_in_bounds {start len i : Nat} (whole : start + 32 ≤ len) (lane : i < 8) :
    start + 4 * i + 4 ≤ len := by omega

theorem Group.lane_fits (g : Group p f pc) {lane : Lane} {i len : Nat}
    (member : (lane,i) ∈ g.lanes.zipIdx) (whole : g.first.offset + 32 ≤ len) :
    lane.offset + 4 ≤ len := by
  have index := List.snd_lt_of_mem_zipIdx member
  simp [decoded_count g.decoded] at index
  have atLane := g.ordered (lane,i) member
  rw [show lane.offset = g.first.offset + 4*i from atLane]
  exact lane_in_bounds whole index

end Vive.Core.FmaGroups
