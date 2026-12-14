-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Elision.Certificate
import Vive.Core.Optimize.Loops.Iteration
import Vive.Core.Optimize.Loops.Ordered.Guards

/-! Check modular recurrences against the original loop and its entry guards. -/
namespace Vive.Core.Optimizer.Elision.Stream
open Loops

/-- A modular equality for the original instruction, relative to the
    first entry frame and the number of header backedges taken. -/
structure Equation where
  now : Form
  initial : Form
  stride : Int
  deriving Inhabited

/-- Unchanged edges forward the same equation through the trace. -/
instance : DecidableEq Equation := fun a b =>
  withPtrEqDecEq a b fun _ =>
    decidable_of_iff (a.stride = b.stride ∧ a.now = b.now ∧ a.initial = b.initial)
      (by cases a; cases b; simp [and_assoc,and_comm,and_left_comm])

def equation (now initial : Form) (stride : Int) : Equation :=
  ⟨{now with offset := 0},{initial with offset := (initial.offset - now.offset) % IntegerBounds.pow2 64},stride⟩

def atField (s : Span) (a : Access) :=
  equation (.arg a.index) ((Form.literal s.offset).plus (.arg s.base) s.scale) s.step

def result? (slots : Nat) : Op → Option (Nat × Form)
  | .set d a => if d < slots then some (d,.arg a) else none
  | .bin fn d x y => do
    guard (d < slots)
    match fn with
    | .add => some (d,(Form.arg x).plus (.arg y))
    | .sub => some (d,(Form.arg x).plus (.arg y) (-1))
    | .mul => match x,y with
      | .lit k,a | a,.lit k => some (d,(Form.literal 0).plus (.arg a) k.toNat)
      | _,_ => none
    | .shl => match y with
      | .lit k => some (d,(Form.literal 0).plus (.arg x) (2^(k.toNat%64) : Nat))
      | _ => none
    | _ => none
  | _ => none

structure Arc where
  changes : Option (List Nat)
  assign : Option (Nat × Form)
  deriving Inhabited

@[inline] def Arc.ofOp (slots : Nat) (op : Op) (ok : Bool) (inputs : Frames) : Arc :=
  ⟨writes inputs op ok,result? slots op⟩

@[inline] def arcs (slots : Nat) (ins : Instr) (inputs : Frames) : List (Nat × Arc) :=
  ins.mapEdges ⟨some [],none⟩ fun ok op => .ofOp slots op ok inputs

/-- Both exits use the same assignment. If they also have the same
    target and write set, one transition supplies both obligations. -/
def distinctArcs (slots : Nat) (ins : Instr) (inputs : Frames) : List (Nat × Arc) :=
  coalesceEdges (arcs slots ins inputs) fun a b => a.changes == b.changes

def Equation.before? (g : Equation) (e : Arc) (back : Bool) : Option Equation := do
  let changed ← e.changes
  let initial := if back then g.initial.plus (.literal g.stride) else g.initial
  if g.now.Untouched changed then
    return if back then equation g.now initial g.stride else g
  let (d,f) ← e.assign
  let k := g.now.coeff (.word d)
  let rest := g.now.plus (.term (.word d)) (-k)
  guard (decide (rest.Untouched changed))
  return equation (rest.plus f k) initial g.stride

/-- Only named, exit-specific local formals can exempt an actual from
    the write set. Empty requirements give the original opaque analysis. -/
def frame (claims : List CallFrame.Claim) : Frames :=
  let plan := deferredIndex fun _ => Std.HashSet.ofList claims
  ⟨{},fun _ => plan.get⟩

abbrev Guards := List (Nat × UInt64)

def Guards.value (given : Guards) : Arg → Option UInt64
  | .reg i => given.lookup i
  | .lit w => some w

def Guards.destination (given : Guards) : Instr → Option Nat
  | .step (.cmp cmp a b) yes no => do
    return if cmp.eval (← given.value a) (← given.value b) then yes else no
  | _ => none

/-- Exclude a comparison edge only in a copy whose fixed words are
    checked for preservation on every internal transition. -/
def guardedArcs (slots : Nat) (ins : Instr) (fixed : Guards) (inputs : Frames) :=
  let all := distinctArcs slots ins inputs
  if fixed.isEmpty then all else
  match fixed.destination ins with
  | none => all
  | some dst => all.filter (·.1 == dst)

def known? (given : Guards) : Terms → Option Int
  | [] => some 0
  | (.word i,k) :: xs => do
    let v ← given.lookup i
    return k*v.toNat + (← known? given xs)
  | _ => none

def Equation.enters (g : Equation) (given : Guards) :=
  let diff := g.now.plus g.initial (-1)
  (known? given diff.terms).any fun n => (diff.offset+n) % IntegerBounds.pow2 64 == 0

/-- The array begins at the loop header and has one entry per member.
    A sparse map covers any original PCs outside that interval. -/
structure SiteRows (α : Type) where
  private head : Nat
  private body : Array (List α)
  private rest : Std.HashMap Nat (List α) := {}

def SiteRows.empty (head count : Nat) : SiteRows α :=
  {head, body := Array.replicate count []}

def SiteRows.at (t : SiteRows α) (pc : Nat) :=
  if h : t.head ≤ pc ∧ pc - t.head < t.body.size then t.body[pc - t.head]
  else t.rest.getD pc []

def SiteRows.insert (t : SiteRows α) (pc : Nat) (row : List α) : SiteRows α :=
  if h : t.head ≤ pc ∧ pc - t.head < t.body.size then
    { t with body := t.body.set (pc - t.head) row h.2 }
  else { t with rest := t.rest.insert pc row }

abbrev Table := SiteRows Equation
abbrev PCs := Std.HashSet Nat

/-- Check both physical outcomes without computing their effects. -/
@[inline] def allTargets (accept : Nat → Bool) (ins : Instr) : Bool :=
  allEdges ins accept fun d _ _ => accept d

/-- A flag lives in the scalar worker. Any jump into its body from
    outside must first refresh it at the header, even on a refusal. -/
abbrev SingleEntry (p : CheckedProc) (head : Nat) (members : PCs) : Prop :=
  let enters := fun pc => !members.contains pc || pc == head
  enters 0 ∧ Certification.Every p.code fun pc ins =>
    members.contains pc = false → allTargets enters ins

/-- A requested equation must exist and occur in the row at its site. -/
def Recorded (row : List Equation) (requested : Option Equation) : Prop :=
  ∃ eq ∈ requested, eq ∈ row

@[inline] instance : Decidable (Recorded row requested) :=
  decidable_of_iff (requested.any row.contains) (by cases requested <;> simp [Recorded,List.contains_iff_mem])

/-- A transition preserves the protected slots and supplies a predecessor
    equation for every fact required at its target. -/
def Arc.Carries (e : Arc) (back : Bool) (kept : Std.HashSet Nat) (source target : List Equation) : Prop :=
  (∃ ds ∈ e.changes, ∀ i ∈ ds, i ∉ kept) ∧
  ∀ eq ∈ target, Recorded source (eq.before? e back)

attribute [local instance high] Certification.decideAll in
instance {e : Arc} : Decidable (e.Carries back kept source target) := by
  unfold Arc.Carries
  infer_instance

def Transfers (slots : Nat) (code : Array Instr) (head : Nat) (members : PCs)
    (fixed : Guards) (kept : Std.HashSet Nat) (table : Table) (inputs : Frames) : Prop :=
  ∀ pc ∈ members.toList, ∃ ins ∈ code[pc]?,
    ∀ edge ∈ guardedArcs slots ins fixed inputs, members.contains edge.1 →
      edge.2.Carries (edge.1 == head) kept (table.at pc) (table.at edge.1)

attribute [local instance high] instDecidableForall Certification.decideAll in
@[inline] instance : Decidable (Transfers slots code head members fixed kept table inputs) := by
  unfold Transfers
  infer_instance

abbrev Closed (p : CheckedProc) (head : Nat) (members : PCs) (given : Guards)
    (table : Table) (views : List Nat) (narrow : Bool) (inputs : Frames) : Prop :=
  let fixed := if narrow then given else []
  let kept := Std.HashSet.ofList (fixed.map (·.1) ++ views)
  (∀ g ∈ table.at head, g.enters given) ∧
    Transfers p.decl.slots.length p.code head members fixed kept table inputs

structure Trace (p : CheckedProc) (head : Nat) (members : PCs) (given : Guards) (views : List Nat) (inputs : Frames) where
  rows : Table
  narrow : Bool
  checked : Closed p head members given rows views narrow inputs

structure Test (p : CheckedProc) (t : Trip) where
  cmp : Cmp
  a : Arg
  b : Arg
  yes : Nat
  no : Nat
  taken : Bool
  flip : Bool
  site : p.code[t.test]? = some (.step (.cmp cmp a b) yes no)
  targets : (if taken then (yes,no) else (no,yes)) = (t.body,t.exit)
  relation : (if flip then (cmp.edge taken).flip else cmp.edge taken) = t.relation

def Test.left (test : Test p t) := if test.flip then test.b else test.a
def Test.right (test : Test p t) := if test.flip then test.a else test.b
def Test.counter (test : Test p t) :=
  equation (.arg test.left) ((Form.term (.word t.counter)).plus (.literal t.phase)) t.step
def Test.limit (test : Test p t) := equation (.arg test.right) (.arg t.limit) 0

/-- The active comparison authorizes the body. For post-tested loops
    check every actual internal edge to the header. -/
abbrev Controls (p : CheckedProc) (t : Trip) (h : Nat) (members : PCs) : Prop :=
  members.contains t.exit = false ∧ t.body ≠ t.exit ∧
    if t.postTest then
      ∀ pc ∈ members.toList, pc = t.test ∨ ∃ ins ∈ p.code[pc]?, allTargets (· != h) ins
    else t.test = h ∧ t.body ≠ h

def fieldAt (p : CheckedProc) (s : Span) : Option Equation := do
  let a ← Access.streamAt p s.pc
  guard (a.owner == s.view && a.width == s.width)
  return atField s a

abbrev Indexed (p : CheckedProc) (rows : Table) (spans : List Span) : Prop :=
  ∀ s ∈ spans, Recorded (rows.at s.pc) (fieldAt p s)

def Fitted.input? (q : Fitted) (a b : Arg) : Option Arg :=
  match a, b with
  | .lit k, .reg i | .reg i, .lit k => if k.toNat ≤ q.unit then some (.reg i) else none
  | _, _ => none

def unscaled (arg base : Arg) (scale step : Nat) :=
  equation (.arg arg) ((Form.literal 0).plus (.arg base) scale) step

/-- Read the original inputs at the producer or comparison. The scaled
    address alone does not determine the high bits of either operand. -/
def Fitted.terms? (q : Fitted) (op : Op) (base : Arg) (scale step : Nat) : Option (List Equation) :=
  match q.kind, op with
  | .high, .bin .mulHi _ x y => (q.input? x y).map fun a => [unscaled a base scale step]
  | .aboveBase, .cmp .le x y => some [unscaled x base scale 0, unscaled y base scale step]
  | .aboveLap, .cmp .le x y => some [unscaled x base 0 step, unscaled y base scale step]
  | .scaled, .cmp .le x (.lit n) =>
    if Loops.Arithmetic.wordMax / q.unit ≤ n.toNat then some [unscaled x base scale step] else none
  | _, _ => none

def Fitted.at? (q : Fitted) (p : CheckedProc) (pc : Nat) (spans : Array Span) : Option (List Equation) := do
  let s ← spans[q.field]?
  let .step op .. ← p.code[pc]? | none
  let scale := s.scale.toNat / q.unit
  let step := s.step.toNat / q.unit
  if 0 < q.unit ∧ s.scale = ↑(scale*q.unit) ∧ s.step = ↑(step*q.unit) ∧ s.offset = 0 then
    q.terms? op s.base scale step
  else none

abbrev Arithmetic := List (Nat × Fitted)

abbrev RecordedFactors (p : CheckedProc) (test : Nat) (spans : Array Span) (rows : Table)
    (fitted : Arithmetic) : Prop :=
  ∀ item ∈ fitted, item.1 ≠ test ∧
    ∃ es ∈ item.2.at? p item.1 spans, ∀ eq ∈ es, eq ∈ rows.at item.1

structure Schedule (p : CheckedProc) (head : Nat) (members : PCs) (t : Trip) (given : Guards) (spans : List Span)
    (inputs : Frames) (fitted : Arithmetic := []) where
  test : Test p t
  control : Controls p t head members
  trace : Trace p head members given (spans.map (·.view)) inputs
  tested : test.counter ∈ trace.rows.at t.test ∧ test.limit ∈ trace.rows.at t.test
  indexed : Indexed p trace.rows spans
  factors : RecordedFactors p t.test spans.toArray trace.rows fitted

/-- A translated address can use the loop counter's external zero.
    It is checked separately from the recurrence on internal edges. -/
def zeroAt (slot : Nat) := (Form.literal 0).plus (.term (.word slot)) (-1)

def Certified (p : CheckedProc) (head : Nat) (members : PCs) (t : Trip) (given : Guards)
    (spans : List Span) (inputs : Frames := .opaque) (fitted : Arithmetic := []) : Prop :=
  (spans = [] ∧ fitted = []) ∨ Nonempty (Schedule p head members t given spans inputs fitted) ∨
    AtEntry p head members [zeroAt t.counter] ∧
    Nonempty (Schedule p head members t ((t.counter,0) :: given) spans inputs fitted)

end Vive.Core.Optimizer.Elision.Stream
