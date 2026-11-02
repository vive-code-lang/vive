import Vive.System
import Vive.Functions

/-! Two clients of the same checked procedures, dynamic heap operations and
    interpreter. All inputs are installed by instructions in their closed entry
    procedures. The reference functions do not use machine slots or byte offsets. -/
namespace Vive.Programs

open Vive.Language
open Vive.System (Op Kind Ctx State Arg)

abbrev Instr := Language.Instr Op Nat
abbrev Proc := Language.Proc Ctx Op Nat
abbrev Program := Language.Program Ctx Op Nat

private def width := 7
private def vacant : Ctx := List.replicate width .vacant
private def live : Ctx := .owner :: List.replicate 6 .word
private def released : Ctx := .vacant :: List.replicate 6 .word

private def num (n : Nat) : Arg := .lit n.toUInt64

/-- A closed caller acquires an array, initializes its cells, calls procedure 1,
    releases the array and returns its scalar registers. Every failing access
    transfers control to cleanup. Slot zero owns the array throughout the call. -/
private def mainProc (cells : List UInt64) (first : UInt64) : Proc :=
  let invoke := 7 + cells.length
  let leave := invoke + 1
  let done_ := invoke + 2
  let drop_ := invoke + 3
  let failed := invoke + 4
  let regs : List (Ctx × Instr) := (List.range 6).map fun i =>
    let ctx := .owner :: (List.replicate i Kind.word ++ List.replicate (6 - i) .vacant)
    (ctx, .prim (.set (i+1) (.lit (if i = 0 then first else 0))) (i+2) failed)
  let fill : List (Ctx × Instr) := cells.zipIdx.map fun (v, i) =>
    (live, .prim (.store 0 (num i) (.lit v)) (8+i) drop_)
  ⟨vacant, (released, vacant),
    [(vacant, .prim (.allocate 0 (num cells.length)) 1 failed)] ++ regs ++ fill ++
    [(live, .call width 1 leave failed), (live, .prim (.release 0) done_ drop_),
     (released, .ret true), (live, .prim .cleanup failed failed), (vacant, .ret false)]⟩

inductive Answer where
  | ok (first second : UInt64)
  | failed
  deriving DecidableEq, Repr

def observe : Machine State Nat → Option Answer
  | .returned false _ => some .failed
  | .returned true rows => do
    let a ← rows[2]?
    let b ← rows[3]?
    let .word x := a.val | none
    let .word y := b.val | none
    return .ok x y
  | _ => none

def runCode (p : Program) (fuel : Nat) (allocationSucceeds := true) : Option (Machine State Nat) := do
  let m := Machine.active 0 0 (System.initial width)
  let turns := List.replicate fuel ({env := allocationSucceeds} : Turn Bool)
  let (out, _) ← run System.runtime (erase p) m () turns
  return out

def execute (p : Program) (fuel : Nat) (allocationSucceeds := true) : Option Answer :=
  (runCode p fuel allocationSucceeds).bind observe

structure Node where
  next : UInt64
  payload : UInt64
  deriving DecidableEq, Repr

/-- Nodes are numbered from one. The oracle remembers the path outside the
    graph, whereas the systems program marks words inside the graph itself. -/
def walkSpec (nodes : List Node) (root : UInt64) : Answer := Id.run do
  let mut seen := []
  let mut cursor := root
  let mut acc : UInt64 := 0
  for _ in [0:nodes.length+1] do
    if cursor = 0 || seen.contains cursor then return .ok acc seen.length.toUInt64
    let some node := nodes[cursor.toNat-1]? | return .failed
    seen := cursor :: seen
    acc := 3 * acc + node.payload
    cursor := node.next
  return .failed

/-- Each three-word record holds a successor, payload and visited bit. The
    zero cursor terminates the walk. A recursive call follows the successor,
    and its return continuation counts one visit while unwinding. -/
def walker : Proc :=
  let reg := Vive.Core.IR.Arg.reg
  ⟨live, (live, vacant), [
    (live, .prim (.test .eq (reg 1) (num 0)) 13 16),
    (live, .prim (.bin .mul 4 (reg 1) (num 3)) 2 14),
    (live, .prim (.bin .add 5 (reg 4) (num 2)) 3 14),
    (live, .prim (.load 6 0 (reg 5)) 4 14),
    (live, .prim (.test .eq (reg 6) (num 0)) 5 13),
    (live, .prim (.store 0 (reg 5) (num 1)) 6 14),
    (live, .prim (.bin .add 5 (reg 4) (num 1)) 7 14),
    (live, .prim (.load 6 0 (reg 5)) 8 14),
    (live, .prim (.bin .mul 2 (reg 2) (num 3)) 9 14),
    (live, .prim (.bin .add 2 (reg 2) (reg 6)) 10 14),
    (live, .prim (.load 1 0 (reg 4)) 11 14),
    (live, .call width 1 12 15),
    (live, .prim (.bin .add 3 (reg 3) (num 1)) 13 14),
    (live, .ret true),
    (live, .prim .cleanup 15 15),
    (vacant, .ret false),
    (live, .prim (.load 6 0 (num 0)) 17 14),
    (live, .prim (.test .lt (reg 1) (reg 6)) 1 14)]⟩

def graph (nodes : List Node) (root : UInt64) : Program :=
  let cells := [(nodes.length+1).toUInt64, 0, 0] ++ nodes.flatMap fun n => [n.next, n.payload, 0]
  [mainProc cells root, walker]

/-- The ID check justifies the actual wrapping machine arithmetic for every
    field, assuming the allocated array length is representable. -/
theorem record_offset (id stride field : UInt64) (count : Nat) (valid : id.toNat < count)
    (inside : field.toNat < stride.toNat) (fits : count * stride.toNat ≤ 2^64) :
    (id * stride + field).toNat = id.toNat * stride.toNat + field.toNat ∧
      (id * stride + field).toNat < count * stride.toNat := by
  have lt : id.toNat * stride.toNat + field.toNat < count * stride.toNat := calc
    _ < id.toNat * stride.toNat + stride.toNat := Nat.add_lt_add_left inside _
    _ = (id.toNat + 1) * stride.toNat := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ count * stride.toNat := Nat.mul_le_mul_right _ valid
  have prod : id.toNat * stride.toNat < 2^64 := by omega
  rw [UInt64.toNat_add, UInt64.toNat_mul, Nat.mod_eq_of_lt prod,
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le lt fits)]
  exact ⟨rfl, lt⟩

structure Branch where
  left : UInt64
  right : UInt64
  payload : UInt64
  deriving Repr

/-- A left-first depth-first traversal. Keeping visited state in the caller's
    mathematical list makes shared subtrees and backedges observable. -/
def treeSpec (nodes : List Branch) (root : UInt64) : Answer :=
  let rec visit (fuel : Nat) (cursor : UInt64) (seen : List UInt64) : Option (UInt64 × List UInt64) := do
    if cursor = 0 || seen.contains cursor then return (0, seen)
    match fuel with
    | 0 => none
    | n+1 =>
      let node ← nodes[cursor.toNat-1]?
      let (l, visited) ← visit n node.left (cursor :: seen)
      let (r, visited) ← visit n node.right visited
      return (node.payload + 7*l + 11*r, visited)
  match visit nodes.length root [] with
  | some (v, seen) => .ok v seen.length.toUInt64
  | none => .failed

/-- Save the node payload and right-child index before the left call. Save
    its return value before the right call. The numeric stack belongs to
    bank three and follows the call's frame. Neither call is in tail position. -/
def treeWalker : Proc :=
  let reg := Vive.Core.IR.Arg.reg
  ⟨live, (live, vacant), [
    (live, .prim (.test .eq (reg 1) (num 0)) 25 28),
    (live, .prim (.bin .mul 4 (reg 1) (num 4)) 2 26),
    (live, .prim (.bin .add 5 (reg 4) (num 3)) 3 26),
    (live, .prim (.load 6 0 (reg 5)) 4 26),
    (live, .prim (.test .eq (reg 6) (num 0)) 5 25),
    (live, .prim (.store 0 (reg 5) (num 1)) 6 26),
    (live, .prim (.bin .add 5 (reg 4) (num 2)) 7 26),
    (live, .prim (.load 6 0 (reg 5)) 8 26),
    (live, .prim (.save 3 (reg 6)) 9 26),
    (live, .prim (.bin .add 5 (reg 4) (num 1)) 10 26),
    (live, .prim (.load 6 0 (reg 5)) 11 26),
    (live, .prim (.save 3 (reg 6)) 12 26),
    (live, .prim (.load 1 0 (reg 4)) 13 26),
    (live, .call width 1 14 27),
    (live, .prim (.restore 1 3) 15 26),
    (live, .prim (.save 3 (reg 2)) 16 26),
    (live, .call width 1 17 27),
    (live, .prim (.restore 5 3) 18 26),
    (live, .prim (.restore 6 3) 19 26),
    (live, .prim (.bin .mul 5 (reg 5) (num 7)) 20 26),
    (live, .prim (.bin .mul 2 (reg 2) (num 11)) 21 26),
    (live, .prim (.bin .add 2 (reg 2) (reg 5)) 22 26),
    (live, .prim (.bin .add 2 (reg 2) (reg 6)) 23 26),
    (live, .prim (.bin .add 3 (reg 3) (num 1)) 24 26),
    (live, .ret true),
    (live, .prim (.set 2 (num 0)) 24 26),
    (live, .prim .cleanup 27 27), (vacant, .ret false),
    (live, .prim (.load 6 0 (num 0)) 29 26),
    (live, .prim (.test .lt (reg 1) (reg 6)) 1 26)]⟩

def tree (nodes : List Branch) (root : UInt64) : Program :=
  let cells := [(nodes.length+1).toUInt64, 0, 0, 0] ++ nodes.flatMap fun n =>
    [n.left, n.right, n.payload, 0]
  [mainProc cells root, treeWalker]

/-- A descriptor stored in the array selects one of two functions and one
    environment cell. Both calls go through the descriptor and mutate the
    same captured cell. Input words live at offsets four and five. -/
private def callTwice : Proc :=
  ⟨live, (live, vacant), [
    (live, .prim (.load 5 0 (num 4)) 1 7),
    (live, .call width 2 2 8),
    (live, .prim (.set 2 (.reg 6)) 3 7),
    (live, .prim (.load 5 0 (num 5)) 4 7),
    (live, .call width 2 5 8),
    (live, .prim (.set 3 (.reg 6)) 6 7),
    (live, .ret true),
    (live, .prim .cleanup 8 8),
    (vacant, .ret false)]⟩

private def dispatch : Proc :=
  let code : List Instr := Functions.lower (Functions.wordTest 6) .tail 8 1 3 [3,4]
  ⟨live, (live, vacant),
    [(live, .prim (.load 6 0 (.reg 1)) 1 8),
     (live, .prim (.bin .add 4 (.reg 1) (num 1)) 2 8),
     (live, .prim (.load 4 0 (.reg 4)) 3 8)] ++ code.map (live, ·) ++
    [(live, .prim .cleanup 9 9), (vacant, .ret false)]⟩

private def handler (factor : Nat) : Proc :=
  ⟨live, (live, vacant), [
    (live, .prim (.load 6 0 (.reg 4)) 1 5),
    (live, .prim (.bin .mul 6 (.reg 6) (num factor)) 2 5),
    (live, .prim (.bin .add 6 (.reg 6) (.reg 5)) 3 5),
    (live, .prim (.store 0 (.reg 4) (.reg 6)) 4 5),
    (live, .ret true),
    (live, .prim .cleanup 6 6), (vacant, .ret false)]⟩

/-- The left descriptor doubles its old state. The right descriptor adds to
    its old state. Each captures a different cell of the same store. -/
def callbacks (right : Bool) (oldLeft oldRight a b : UInt64) : Program :=
  let cells := [2, 6, 1, 7, a, b, oldLeft, oldRight]
  [mainProc cells (if right then 2 else 0), callTwice, dispatch, handler 1, handler 2]

theorem callbacks_compatible (right : Bool) (oldLeft oldRight a b : UInt64) :
    Functions.compatible (callbacks right oldLeft oldRight a b) live (live,vacant) [3,4] = true :=
  rfl

def callbackSpec (right : Bool) (oldLeft oldRight a b : UInt64) : Answer :=
  let f : UInt64 → UInt64 → UInt64 := if right then (· + ·) else fun s x => 2*s + x
  let first := f (if right then oldRight else oldLeft) a
  .ok first (f first b)

/-- Replace the graph's return with an attempted read after release. The
    address was in bounds while the array was live. -/
def danglingRead (nodes : List Node) (root : UInt64) : Program :=
  (graph nodes root).modify 0 fun main =>
    let label := main.blocks.length - 3
    { main with blocks := main.blocks.set label (released, .prim (.load 2 0 (num 0)) label label) }

/-- A scalar environment index, by itself, carries no allocation identity.
    The very same index is in bounds on both lifetimes of the row. -/
def reboundIndex : Program :=
  let replace : Proc := ⟨live, (live, vacant), [
    (live, .prim (.set 4 (num 0)) 1 7),
    (live, .prim (.load 2 0 (.reg 4)) 2 7),
    (live, .prim (.release 0) 3 7),
    (released, .prim (.allocate 0 (num 1)) 4 8),
    (live, .prim (.store 0 (num 0) (num 99)) 5 7),
    (live, .prim (.load 3 0 (.reg 4)) 6 7),
    (live, .ret true),
    (live, .prim .cleanup 9 9), (released, .prim .cleanup 9 9), (vacant, .ret false)]⟩
  [mainProc [41] 0, replace]

namespace Examples

def chain : List Node := [⟨4,7⟩, ⟨3,13⟩, ⟨4,11⟩, ⟨2,5⟩, ⟨0,97⟩]
def sharedTree : List Branch := [⟨2,3,10⟩, ⟨4,0,20⟩, ⟨4,0,30⟩, ⟨0,1,40⟩]

private def agrees (p : Program) (fuel : Nat) (expected : Answer) : Bool :=
  check System.rules p && execute p fuel == some expected

/-- Scaled-word overflow can turn an invalid ID into an in-bounds load before
    or between records. Removing just the domain check exposes both failures. -/
private def skipIDCheck (p : Program) (doneLabel : Nat) : Program :=
  p.modify 1 fun walk =>
    let entry := (live, Instr.prim (.test .eq (.reg 1) (num 0)) doneLabel 1)
    { walk with blocks := walk.blocks.set 0 entry }

private def overflowChain := graph [⟨0,17⟩] 12297829382473034411
private def overflowTree := tree [⟨0,0,17⟩] ((2^62+1 : Nat).toUInt64)

-- Every pair of successors and root for two slots, including null, a cycle,
-- and the out-of-range key 3. The count of 64 is 4 × 4 × 4.
def chainGrid : Bool := (List.range 4).all fun a => (List.range 4).all fun b =>
  (List.range 4).all fun root =>
    let nodes := [Node.mk a.toUInt64 0xfffffffffffffffd, ⟨b.toUInt64, 13⟩]
    agrees (graph nodes root.toUInt64) 128 (walkSpec nodes root.toUInt64)

-- All 81 two-node directed graphs with two ordered edges (null/1/2) and
-- three roots. A shared descendant is claimed by the first parent to visit.
def treeGrid : Bool := (List.range 3).all fun a => (List.range 3).all fun b =>
  (List.range 3).all fun c => (List.range 3).all fun d => (List.range 3).all fun root =>
    let nodes := [Branch.mk a.toUInt64 b.toUInt64 12, ⟨c.toUInt64, d.toUInt64, 0xfffffffffffffffd⟩]
    agrees (tree nodes root.toUInt64) 180 (treeSpec nodes root.toUInt64)

#guard chainGrid
#guard treeGrid
#guard agrees (graph chain 1) 192 (.ok 284 4)
#guard agrees (tree sharedTree 1) 288 (.ok 2440 4)
#guard agrees (tree [⟨2,0,5⟩] 1) 96 .failed
#guard agrees (skipIDCheck overflowChain 13) 96 (.ok 0 1)
#guard agrees overflowChain 96 .failed
#guard agrees (skipIDCheck overflowTree 25) 96 (.ok 17 1)
#guard agrees overflowTree 96 .failed
#guard (runCode (danglingRead chain 1) 192).isNone
#guard !check System.rules (danglingRead chain 1)
#guard agrees reboundIndex 80 (.ok 41 99)
#guard [false, true].all fun side =>
  agrees (callbacks side 11 23 5 3) 96 (callbackSpec side 11 23 5 3)
#guard execute (tree sharedTree 1) 32 false == some .failed

end Examples

end Vive.Programs
