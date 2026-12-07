-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Elision.Flow
import Vive.Core.Optimize.Loops.Iteration

namespace Vive.Core.Optimizer.Elision.Stream
open Loops

/-- A modular equality for the original instruction, relative to the
    first entry frame and the number of header backedges taken. -/
structure Equation where
  now : Form
  initial : Form
  stride : Int
  deriving DecidableEq, Inhabited

def equation (now initial : Form) (stride : Int) : Equation :=
  ⟨{now with offset := 0},{initial with offset := (initial.offset - now.offset) % 2^64},stride⟩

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

def Arc.ofOp (slots : Nat) (op : Op) (ok : Bool) (inputs : Frames) : Arc :=
  ⟨writes inputs op ok,result? slots op⟩

def arcs (slots : Nat) (ins : Instr) (inputs : Frames) : List (Nat × Arc) :=
  match ins with
  | .step op yes no => [(yes,.ofOp slots op true inputs),(no,.ofOp slots op false inputs)]
  | .jump dst => [(dst,⟨some [],none⟩)]
  | _ => []

def Equation.before? (g : Equation) (e : Arc) (back : Bool) : Option Equation := do
  let changed ← e.changes
  let initial := if back then g.initial.plus (.literal g.stride) else g.initial
  if g.now.untouched changed then return equation g.now initial g.stride
  let (d,f) ← e.assign
  let k := g.now.coeff (.word d)
  let rest := g.now.plus (.term (.word d)) (-k)
  guard (rest.untouched changed)
  return equation (rest.plus f k) initial g.stride

/-- Only named, exit-specific local formals can exempt an actual from
    the write set. Empty requirements give the original opaque analysis. -/
def frame (claims : List CallFrame.Claim) : Frames :=
  ⟨{},Thunk.mk fun _ => .ofList claims⟩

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
  let all := arcs slots ins inputs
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
  (known? given diff.terms).any fun n => (diff.offset+n) % 2^64 == 0

abbrev Table := Std.TreeMap Nat (List Equation)
abbrev PCs := Std.HashSet Nat

/-- A flag lives in the scalar worker. Any jump into its body from
    outside must first refresh it at the header, even on a refusal. -/
def singleEntry (p : CheckedProc) (head : Nat) (members : PCs) :=
  let enters := fun pc => !members.contains pc || pc == head
  enters 0 && p.code.toList.zipIdx.all fun (ins,pc) =>
    members.contains pc || match ins with
      | .jump dst => enters dst
      | .step _ yes no => enters yes && enters no
      | _ => true

def closed (p : CheckedProc) (head : Nat) (members : PCs) (given : Guards)
    (table : Table) (views : List Nat) (narrow : Bool) (inputs : Frames) :=
  let fixed := if narrow then given else []
  let kept := if narrow then (given.map (·.1)) ++ views else views
  let slots := p.decl.slots.length
  (table.getD head []).all (·.enters given) &&
    members.toList.all fun pc => (p.code[pc]?).any fun ins =>
      (guardedArcs slots ins fixed inputs).all fun (dst,e) => !members.contains dst ||
        (e.changes.any (fun ds => kept.all (!ds.contains ·)) &&
          (table.getD dst []).all fun eq =>
            (eq.before? e (dst == head)).any ((table.getD pc []).contains ·))

structure Trace (p : CheckedProc) (head : Nat) (members : PCs) (given : Guards) (views : List Nat) (inputs : Frames) where
  rows : Table
  narrow : Bool
  checked : closed p head members given rows views narrow inputs

private abbrev Incoming := Std.HashMap Nat (List (Nat × Arc))

private def incoming (p : CheckedProc) (members : PCs) (fixed : Guards) (inputs : Frames) : Incoming :=
  members.toList.foldl (init := {}) fun out pc =>
    (guardedArcs p.decl.slots.length p.code[pc]! fixed inputs).foldl (init := out) fun acc (dst,e) =>
      if members.contains dst then acc.insert dst ((pc,e) :: acc.getD dst []) else acc

private partial def trace (edges : Incoming) (head : Nat) (active : List Nat) (given : Guards)
    (rows : Table) (pc : Nat) (g : Equation) : Option Table := do
  let row := rows.getD pc []
  if row.contains g then return rows
  guard (!active.contains pc && (pc != head || g.enters given))
  let mut rows := rows.insert pc (g :: row)
  for (src,e) in edges.getD pc [] do
    let earlier ← g.before? e (pc == head)
    rows ← trace edges head (if src ≥ pc then pc :: active else active) given rows src earlier
  return rows

def certify (p : CheckedProc) (head : Nat) (members : PCs) (given : Guards) (views : List Nat)
    (demands : List (Nat × Equation)) (inputs : Frames) : Option (Trace p head members given views inputs) := do
  let candidate := fun (narrow : Bool) => do
    let edges := incoming p members (if narrow then given else []) inputs
    let rows ← demands.foldlM (fun rows (pc,g) => trace edges head [] given rows pc g) {}
    if h : closed p head members given rows views narrow inputs then some (Trace.mk rows narrow h) else none
  (candidate false).orElse fun _ => if given.isEmpty then none else candidate true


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

def Test.read? (p : CheckedProc) (t : Trip) (flip : Bool) : Option (Test p t) :=
  match here : p.code[t.test]? with
  | some (.step (.cmp cmp a b) yes no) =>
    let taken := yes == t.body
    if sides : (if taken then (yes,no) else (no,yes)) = (t.body,t.exit) ∧
        (if flip then (cmp.edge taken).flip else cmp.edge taken) = t.relation then
      some ⟨cmp,a,b,yes,no,taken,flip,here,sides.1,sides.2⟩ else none
  | _ => none

def Test.left (test : Test p t) := if test.flip then test.b else test.a
def Test.right (test : Test p t) := if test.flip then test.a else test.b
def Test.counter (test : Test p t) :=
  equation (.arg test.left) ((Form.term (.word t.counter)).plus (.literal t.phase)) t.step
def Test.limit (test : Test p t) := equation (.arg test.right) (.arg t.limit) 0

/-- The active comparison authorizes the body. For post-tested loops
    check every actual internal edge to the header. -/
def controls (p : CheckedProc) (t : Trip) (h : Nat) (members : PCs) : Bool :=
  !members.contains t.exit && t.body != t.exit &&
  if t.postTest then
    members.toList.all fun pc => pc == t.test ||
      (p.code[pc]?).any (fun ins => (arcs p.decl.slots.length ins .opaque).all (·.1 != h))
  else t.test == h && t.body != h

def fieldAt (p : CheckedProc) (s : Span) : Option Equation := do
  let a ← p.code[s.pc]?.bind Access.atInstr
  guard (a.owner == s.view && a.width == s.width)
  return atField s a

def records (p : CheckedProc) (rows : Table) (s : Span) :=
  (fieldAt p s).any (fun g => (rows.getD s.pc []).contains g)

inductive FittedKind where
  | high | aboveBase | aboveLap
  deriving BEq, DecidableEq

/-- Identify the fitted span and the factor applied to an unscaled sum. -/
structure Fitted where
  field : Nat
  unit : Nat
  kind : FittedKind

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

def Fitted.recorded (p : CheckedProc) (test : Nat) (spans : Array Span) (rows : Table) (item : Nat × Fitted) :=
  item.1 != test && (item.2.at? p item.1 spans).any fun es => es.all ((rows.getD item.1 []).contains ·)

structure Schedule (p : CheckedProc) (head : Nat) (members : PCs) (t : Trip) (given : Guards) (spans : List Span)
    (inputs : Frames) (fitted : Arithmetic := []) where
  test : Test p t
  control : controls p t head members
  trace : Trace p head members given (spans.map (·.view)) inputs
  tested : test.counter ∈ trace.rows.getD t.test [] ∧ test.limit ∈ trace.rows.getD t.test []
  indexed : spans.all (records p trace.rows)
  factors : fitted.all (Fitted.recorded p t.test spans.toArray trace.rows)

private def schedule (p : CheckedProc) (head : Nat) (members : PCs) (t : Trip) (given : Guards)
    (spans : List Span) (inputs : Frames) (control : controls p t head members) (fitted : Arithmetic) (flip : Bool) :
    Option (Schedule p head members t given spans inputs fitted) := do
  let test ← Test.read? p t flip
  let fields ← spans.mapM fun s => (fieldAt p s).map (s.pc,·)
  let indexed := if fitted.isEmpty then #[] else spans.toArray
  let demands ← fitted.foldlM (fun prior (pc,q) => do
    let terms ← q.at? p pc indexed
    return terms.foldl (fun ds g => (pc,g) :: ds) prior) fields
  let cert ← certify p head members given (spans.map (·.view))
    ((t.test,test.counter) :: (t.test,test.limit) :: demands) inputs
  if hit : test.counter ∈ cert.rows.getD t.test [] ∧ test.limit ∈ cert.rows.getD t.test [] ∧
      spans.all (records p cert.rows) ∧ fitted.all (Fitted.recorded p t.test indexed cert.rows) then
    return ⟨test,control,cert,⟨hit.1,hit.2.1⟩,hit.2.2.1,by
      cases fitted with
      | nil => rfl
      | cons _ _ => exact hit.2.2.2⟩
  none

def check (p : CheckedProc) (head : Nat) (members : PCs) (t : Trip) (given : Guards)
    (spans : List Span) (inputs : Frames) (fitted : Arithmetic := []) :
    Option (Schedule p head members t given spans inputs fitted) :=
  if control : controls p t head members then
    let tryOrder := schedule p head members t given spans inputs control fitted
    (tryOrder false).orElse fun _ => tryOrder true
  else none


/-- A translated address can use the loop counter's external zero.
    It is checked separately from the recurrence on internal edges. -/
def zeroAt (slot : Nat) := (Form.literal 0).plus (.term (.word slot)) (-1)

def Certified (p : CheckedProc) (head : Nat) (members : PCs) (t : Trip) (given : Guards)
    (spans : List Span) (inputs : Frames := .opaque) (fitted : Arithmetic := []) : Prop :=
  (spans = [] ∧ fitted = []) ∨ Nonempty (Schedule p head members t given spans inputs fitted) ∨
    AtEntry p head members [zeroAt t.counter] ∧
    Nonempty (Schedule p head members t ((t.counter,0) :: given) spans inputs fitted)

def validate (p : CheckedProc) (head : Nat) (members : PCs) (t : Trip) (given : Guards)
    (spans : List Span) (inputs : Frames := .opaque) (fitted : Arithmetic := []) :
    Option (PLift (Certified p head members t given spans inputs fitted)) := do
  if empty : spans.isEmpty ∧ fitted.isEmpty then return ⟨.inl (by simpa using empty)⟩
  if let some c := check p head members t given spans inputs fitted then return ⟨.inr (.inl ⟨c⟩)⟩
  let c ← check p head members t ((t.counter,0) :: given) spans inputs fitted
  let proof ← verifyEntry p head members [zeroAt t.counter]
  return ⟨.inr (.inr ⟨proof.down,⟨c⟩⟩)⟩

end Vive.Core.Optimizer.Elision.Stream
