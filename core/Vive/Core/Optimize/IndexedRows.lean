-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Elision.Certificate
import Vive.Core.Optimize.Loops.Lap

namespace Vive.Core.IndexedRows

/-- On the successful path of one lap, the slot is at most
    `row * stride + offset`. A lane can vary independently inside its row. -/
structure Bound where
  stride : Nat
  offset : Nat
  lane : Bool := false
  deriving Inhabited

def Bound.limit (b : Bound) (row : Nat) := row*b.stride+b.offset

private def Bound.keep (b : Bound) : Option Bound :=
  if b.stride < UInt64.size && b.offset < UInt64.size then some b else none

def Bound.add (a b : Bound) : Bound :=
  ⟨a.stride+b.stride, a.offset+b.offset, a.lane || b.lane⟩

def Bound.scale (b : Bound) (k : Nat) : Bound :=
  ⟨b.stride*k, b.offset*k, b.lane⟩

theorem addWord (a b : Bound) (x y : UInt64)
    (hx : x.toNat ≤ a.limit row) (hy : y.toNat ≤ b.limit row) :
    (x+y).toNat ≤ (a.add b).limit row := by
  rw [UInt64.toNat_add]
  refine Nat.le_trans (Nat.mod_le ..) ?_
  simpa [Bound.limit, Bound.add, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    using Nat.add_le_add hx hy

theorem scaleWord (b : Bound) (x k : UInt64) (hx : x.toNat ≤ b.limit row) :
    (x*k).toNat ≤ (b.scale k.toNat).limit row := by
  rw [UInt64.toNat_mul]
  refine Nat.le_trans (Nat.mod_le ..) ?_
  simpa [Bound.limit, Bound.scale, Nat.add_mul, Nat.mul_assoc] using Nat.mul_le_mul_right k.toNat hx

theorem shiftWord (b : Bound) (x k : UInt64) (hx : x.toNat ≤ b.limit row) :
    ((.shl : Bin).eval x k).toNat ≤ (b.scale (2^(k.toNat%64))).limit row := by
  simp only [IR.Bin.eval, UInt64.toNat_shiftLeft, UInt64.toNat_mod, UInt64.reduceToNat,
    Nat.mod_mod, Nat.shiftLeft_eq]
  refine Nat.le_trans (Nat.mod_le ..) ?_
  simpa [Bound.limit, Bound.scale, Nat.add_mul, Nat.mul_assoc] using
    Nat.mul_le_mul_right (2^(k.toNat%64)) hx

theorem maskWord (x mask : UInt64) : ((.band : Bin).eval x mask).toNat ≤ mask.toNat := by
  simp only [IR.Bin.eval, UInt64.toNat_and]
  exact Nat.and_le_right

/-- Checking the number of whole rows suffices for any field contained
    inside one row. This uses division, so the guard never multiplies words. -/
theorem fieldFits (b : Bound) (idx row stop size width : Nat)
    (value : idx ≤ b.limit row) (active : row < stop) (lane : b.offset+width ≤ b.stride)
    (stride : 0 < b.stride) (whole : stop ≤ size/b.stride) : idx+width ≤ size := by
  have room := (Nat.le_div_iff_mul_le stride).mp whole
  have lap := Nat.mul_le_mul_right b.stride (Nat.succ_le_of_lt active)
  rw [Nat.succ_mul] at lap
  unfold Bound.limit at value
  omega

inductive Capacity where
  | bytes (view : Nat)
  | word (bound : Arg)
  deriving BEq

structure Need where
  capacity : Capacity
  stride : Nat
  deriving BEq

structure Plan where
  needs : List Need := []
  reads : List Nat := []
  tests : List Nat := []
  narrow : List Nat := []
  derivesIndex : Bool := false
  deriving Inhabited

private abbrev Facts := Array (Option Bound)

private def bound (facts : Facts) : Arg → Option Bound
  | .lit n => some ⟨0,n.toNat,false⟩
  | .reg i => (facts[i]?).join

private def product (facts : Facts) (x : Arg) (n : UInt64) : Option Bound := do
  (← bound facts x).scale n.toNat |>.keep

private def arithmetic (facts : Facts) : Bin → Arg → Arg → Option Bound
  | .add, x, y => do ((← bound facts x).add (← bound facts y)).keep
  | .mul, x, .lit n | .mul, .lit n, x => product facts x n
  | .shl, x, .lit n => do ((← bound facts x).scale (2^(n.toNat%64))).keep
  | .band, _, .lit n | .band, .lit n, _ => some ⟨0,n.toNat,true⟩
  | _, _, _ => none

private def actual (slots : Nat → UInt64) : Arg → UInt64
  | .lit n => n
  | .reg i => slots i

private def Valid (facts : Facts) (slots : Nat → UInt64) (row : Nat) :=
  ∀ x b, bound facts x = some b → (actual slots x).toNat ≤ b.limit row

private theorem Bound.kept {a b : Bound} (h : a.keep = some b) : b = a := by
  unfold Bound.keep at h
  split at h <;> simp_all

private theorem product_sound (valid : Valid facts slots row)
    (hit : product facts x k = some out) :
    (actual slots x * k).toNat ≤ out.limit row := by
  cases found : bound facts x with
  | none => simp [product,found] at hit
  | some a =>
    have kept : (a.scale k.toNat).keep = some out := by simpa [product,found] using hit
    rw [Bound.kept kept]
    exact scaleWord a _ _ (valid x a found)

/-- The transfer actually selected by the analyzer is an upper bound for
    the Core word operation, including arithmetic that wraps. -/
theorem arithmetic_sound (valid : Valid facts slots row)
    (hit : arithmetic facts op x y = some out) :
    (op.eval (actual slots x) (actual slots y)).toNat ≤ out.limit row := by
  cases op with
  | add =>
    cases a : bound facts x with
    | none => simp [arithmetic,a] at hit
    | some bx =>
      cases b : bound facts y with
      | none => simp [arithmetic,a,b] at hit
      | some by' =>
        have kept : (bx.add by').keep = some out := by simpa [arithmetic,a,b] using hit
        rw [Bound.kept kept]
        exact addWord bx by' _ _ (valid x bx a) (valid y by' b)
  | mul =>
    cases y with
    | lit k =>
      cases x <;> exact product_sound (k := k) valid (by simpa [arithmetic] using hit)
    | reg j =>
      cases x with
      | reg i => simp [arithmetic] at hit
      | lit k =>
        simpa [IR.Bin.eval,actual,UInt64.mul_comm] using
          (product_sound (x := .reg j) (k := k) valid (by simpa [arithmetic] using hit))
  | shl =>
    cases y with
    | reg _ => simp [arithmetic] at hit
    | lit k =>
      cases a : bound facts x with
      | none => simp [arithmetic,a] at hit
      | some bx =>
        have kept : (bx.scale (2^(k.toNat%64))).keep = some out := by
          simpa [arithmetic,a] using hit
        rw [Bound.kept kept]
        exact shiftWord bx _ k (valid x bx a)
  | band =>
    cases y with
    | lit mask =>
      cases x <;> simp [arithmetic] at hit <;> subst out <;>
        simpa [Bound.limit] using maskWord _ mask
    | reg j =>
      cases x with
      | reg _ => simp [arithmetic] at hit
      | lit mask =>
        simp [arithmetic] at hit
        subst out
        simpa [IR.Bin.eval,actual,Bound.limit,UInt64.and_comm] using maskWord (slots j) mask
  | sub | mulHi | xor | shr | bor | order | ashr _ | lanes _ _ =>
    cases x <;> cases y <;> simp [arithmetic] at hit

private def cover (b : Bound) (width : Nat) (cap : Capacity) : Option Need :=
  if 0 < b.stride ∧ b.offset+width ≤ b.stride then some ⟨cap,b.stride⟩ else none

theorem coveredField (coverage : cover b width cap = some need)
    (value : idx ≤ b.limit row) (active : row < stop) (room : stop ≤ size/need.stride) :
    idx+width ≤ size := by
  unfold cover at coverage
  split at coverage
  · rename_i inside
    cases coverage
    exact fieldFits b idx row stop size width value active inside.2 inside.1 room
  · contradiction

/-- Follow the fallthrough path already checked by the counted loop. Each
    skipped comparison and byte read has a whole-row entry condition. A
    failed condition enters the original code with all its partial effects. -/
def analyze (p : CheckedProc) (head control : Nat) (body : List Nat) : Option Plan := do
  let mut facts : Facts := (Array.replicate p.decl.slots.length none).set! control (some ⟨1,0,false⟩)
  let mut plan : Plan := {}
  for pc in body do
    let ins ← p.code[pc]?
    if ins matches .jump _ then continue
    let .step op _ _ := ins | none
    match op with
    | .byteLoad dst view index layout =>
      guard (Loops.keeps p view head body)
      let b ← bound facts index
      let need ← cover b layout.bytes (.bytes view)
      plan := { plan with
        needs := need :: plan.needs
        reads := pc :: plan.reads
        derivesIndex := plan.derivesIndex || b.lane }
      facts := facts.set! dst (some ⟨0,layout.maxValue.toNat,true⟩)
    | .cmp .lt index cap | .cmp .le index cap =>
      guard (Loops.keepsArg p head body cap)
      let b ← bound facts index
      let need ← cover b 1 (.word cap)
      plan := {plan with needs := need :: plan.needs, tests := pc :: plan.tests}
    | .set dst x => facts := facts.set! dst (bound facts x)
    | .bin op dst x y => facts := facts.set! dst (arithmetic facts op x y)
    | .scalar dst instr =>
      if let .fromBits .binary32 x := instr then
        if (bound facts x).any (fun b => b.stride == 0 && b.offset < 2^32) then
          plan := {plan with narrow := pc :: plan.narrow}
      facts := facts.set! dst none
    | .select _ dst .. | .countZeros _ dst _ => facts := facts.set! dst none
    | _ => return ← none
  guard plan.derivesIndex
  return {plan with needs := plan.needs.reverse.eraseDups}

open Optimizer Optimizer.Elision

def Need.condition (limit : Arg) (n : Need) : Form :=
  let size := match n.capacity with
    | .bytes i => Form.term (.size i)
    | .word x => .arg x
  size.plus (.arg limit) (-(n.stride : Int))

def Plan.scope (r : Plan) (s : Loops.Spine p) : Scope :=
  ⟨s.head,r.needs.map (Need.condition s.limit),(Std.HashSet.ofList (s.head :: s.body)).contains⟩

def predicate : Instr → Option Form
  | .step (.cmp .lt i j) .. => some (Rule.order i j 1).before
  | .step (.cmp .le i j) .. => some (Rule.order i j 0).before
  | _ => none

/-- The row preflight is only a proposal. Every load and removed
    comparison must follow from the gate on the actual loop edges. -/
abbrev Plan.Covers (r : Plan) (s : Loops.Spine p) (c : Certificate p .opaque (r.scope s)) : Prop :=
  (r.reads.all fun pc => (p.code[pc]?.bind Access.atInstr).any (c.admits pc)) ∧
  (r.tests.all fun pc => (p.code[pc]?.bind predicate).any (c.rows.getD pc []).entails)

def Plan.Checked (r : Plan) (s : Loops.Spine p) : Prop :=
  ∃ c, r.Covers s c

end Vive.Core.IndexedRows
