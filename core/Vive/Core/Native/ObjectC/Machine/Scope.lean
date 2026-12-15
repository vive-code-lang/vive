-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Machine.Blocks
import Vive.Core.Native.ObjectC.Command

namespace Vive.Core.Native.ObjectC.Machine
open C.Objects (Storage Variable)
open C.Objects.Machine (Code Vars ctype index numeric)
open ScalarC (Homes)
open C.Scalar (Place Expr)

abbrev wide := Storage.integer IntDomain.word.rep

abbrev half := Storage.integer {signed := false,width := .u32}

/-- A logical word may use a 32-bit unsigned local. Its reads and
    writes must then satisfy the narrower representation invariant. -/
def representedAs (k : Storage) (name : String) :=
  if k = wide ∧ name = "uint32_t" then half else k

inductive Kind where
  | number (kind : Storage)
  | view (width : Nat)
  | object (shape : ObjectShape)
  | slice (shape : ObjectShape)
  | external (origin : Nat) (shape : ObjectShape)
  | «section» (shape : ObjectShape)
  | element (shape : ObjectShape)
  | reference (shape : ObjectShape)
  | incoming (shape : ObjectShape) (pointer : Bool)
  | words (count : Nat)
  | other
  deriving DecidableEq, Repr

def kind (rs : List Record) (t : Ty) := match t with
  | .bytes | .mutbytes | .packedBytes .. => Kind.view 1
  | .view _ ty => match ObjectShape.ofType rs ty with
    | .ok shape => .view shape.layout.size
    | _ => .other
  | .array .. => ((ObjectShape.ofType rs t).toOption.map Kind.object).getD .other
  | .named .. => match ObjectShape.ofType rs t with
    | .ok shape => .object shape
    | .error _ =>
      match Reference.FrameOccupancy.Composition.layout rs t with
      | .product (.word :: fields) => if fields.all (· == Ty.word) then .words (fields.length+1) else .other
      | _ => .other
  | .slice elem => ((ObjectShape.ofType rs elem).toOption.map Kind.slice).getD .other
  | .ref elem => ((ObjectShape.ofType rs elem).toOption.map Kind.reference).getD .other
  | _ => ((stage (.scalar t)).map Kind.number).getD .other

def Kind.flat : Kind → Bool
  | .view .. | .number .. => true
  | _ => false

abbrev sized (t : ObjectShape) (n : Nat) := n < 2^64 ∧ n*t.layout.size < 2^64

def Kind.points : Kind → Bool
  | .slice _ | .reference _ => true
  | _ => false

def Kind.descriptor : Kind → Bool
  | .view .. => true
  | _ => false

/-- Each borrowed input has a dedicated read-only region at its parameter
    index. Suspended callers and callees share the same region policy. -/
structure Requirements where
  align : List Nat
  borrowed : List Nat

def borrowed (q : CheckedProc) : List Nat :=
  q.decl.args.zipIdx.filterMap fun (s,i) => match s.ty with
    | .slice _ => some i
    | _ => none

structure Scope where
  vars : Vars
  kinds : Array Kind
  alignments : Requirements
  sources : Array (Option Nat)
  slots : List Slot

def alignment : Instr → Option Nat
  | .step (.object (.view _ _ _ _ l)) .. => if l.byElement then none else some l.layout.alignment
  | _ => none

/-- Classify a window or element by its source slot. The instruction
    rules check the actual source and destination kinds at every site. -/
private def sources (q : CheckedProc) : Array (Option Nat) :=
  q.code.foldl (fun acc ins => match ins with
    | .step (.openSlice dst src ..) .. | .step (.borrowCell dst src _) .. => acc.setIfInBounds dst (some src)
    | _ => acc) (Array.replicate q.decl.slots.length none)

/-- Word temporaries past the last C declaration have no address.
    An enclosing object can still hold the bytes of its omitted members. -/
abbrev Scope.discarded (s : Scope) (i : Nat) :=
  s.vars.length ≤ i ∧ s.slots[i]?.any (fun v => v.ty == .word && v.placeHome.isNone)

/-- Group calls supply their own alignments. Inlining lets them skip
    the scan of `q.code` for the unused local list. -/
@[inline] def scope (q : CheckedProc) (rs : List Record) (w : Code) : Scope :=
  let inputs := borrowed q
  ⟨w.worker.vars,(q.decl.slots.map (fun v => kind rs v.ty)).toArray,⟨q.code.toList.filterMap alignment,inputs⟩,
    if inputs.isEmpty then #[] else sources q, q.decl.slots⟩

private def Scope.incoming (s : Scope) (i : Nat) :=
  s.alignments.borrowed.contains i || s.sources[i]?.join.any s.alignments.borrowed.contains

def Scope.kind (s : Scope) (i : Nat) :=
  if i < s.vars.length then
    match s.kinds[i]?.getD .other with
    | .slice t =>
      if s.alignments.borrowed.contains i then Kind.external i t
      else if s.incoming i then Kind.section t else Kind.slice t
    | .reference t =>
      if s.sources[i]?.join.any s.incoming then Kind.element t else Kind.reference t
    | .number k => Kind.number (representedAs k (((s.vars[i]?).map Variable.ty).getD ""))
    | k => k
  else .other

theorem Scope.visible {s : Scope} (h : s.kind i ≠ .other) : i < s.vars.length := by
  by_cases ok : i < s.vars.length
  · exact ok
  · exact (h (if_neg ok)).elim

theorem Scope.named {s : Scope} (h : s.kind i = k) (proper : k ≠ .other := by intro h; cases h) : i < s.vars.length :=
  visible (fun eq => proper (h.symm.trans eq))

def Kind.passes (i : Nat) : Kind → Bool
  | .words _ => true
  | .external origin _ => i == origin
  | k => k.flat

def Scope.passable (s : Scope) (arity : Nat) := ∀ i ∈ List.range arity, (s.kind i).passes i
instance : Decidable (Scope.passable s arity) := by unfold Scope.passable; infer_instance

def Scope.home (s : Scope) (i : Nat) : Option Place :=
  ((s.vars[i]?).map Variable.place).filter (fun p => index s.vars p == some i)

theorem Scope.index {s : Scope} (h : s.home i = some p) : C.Objects.Machine.index s.vars p = some i :=
  eq_of_beq (Option.filter_eq_some.mp h).2

theorem Scope.bound {s : Scope} (h : s.home i = some p) : i < s.vars.length := by
  obtain ⟨v,hit,_⟩ := Option.map_eq_some'.mp (Option.filter_eq_some.mp h).1
  exact (List.getElem?_eq_some_iff.mp hit).1

theorem Scope.direct {s : Scope} (h : s.home i = some p) : ¬(p matches .field ..) := by
  obtain ⟨v,_,rfl⟩ := Option.map_eq_some'.mp (Option.filter_eq_some.mp h).1
  cases h : v.pointer <;> simp [Variable.place,Place.declared,h]

def Scope.cell (s : Scope) (k : Storage) (i : Nat) :=
  s.kind i = .number k ∧ (s.home i).bind (numeric s.vars) = some (ctype k)

instance : Decidable (Scope.cell s k i) := by unfold Scope.cell; infer_instance

def Scope.address (s : Scope) (i : Nat) := (s.home i).filter fun _ => decide (s.cell wide i)

def Scope.homes (s : Scope) : Homes := ⟨s.home,fun _ => false⟩
def Scope.words (s : Scope) : Homes := ⟨s.address,fun _ => false⟩

def Scope.mixedAddress (s : Scope) (i : Nat) :=
  if s.cell half i then s.home i else s.address i

/-- A word operation consumes a widened slot or its original C value
    when the expression itself performs the conversion. -/
def Scope.mixedWords (s : Scope) (widen := true) : Homes :=
  ⟨s.mixedAddress,fun i => widen && decide (s.cell half i)⟩

def Scope.destination (s : Scope) (i : Nat) (layout : ByteLayout) :=
  if s.cell half i then
    if layout.maxValue.toNat < 2^32 then s.home i else none
  else s.address i

def Scope.len (s : Scope) (a : Nat) (e : Expr) :=
  (s.kind a matches .view .. | .external ..) ∧ (s.home a).map (fun p => Expr.load (.outer (.field p "len"))) = some e

instance : Decidable (Scope.len s a x) := by unfold Scope.len; infer_instance

def Scope.word (s : Scope) : Arg → Prop
  | .lit _ => True
  | .reg i => s.cell wide i

instance : Decidable (Scope.word s arg) := by unfold Scope.word; split <;> infer_instance

def Scope.scalar (s : Scope) (i : Nat) (ty : Ty) :=
  match stage (.scalar ty) with
  | some k => s.cell k i
  | none => False

instance : Decidable (Scope.scalar s i ty) := by unfold Scope.scalar; split <;> infer_instance

def Scope.data (s : Scope) (i : Nat) : ObjectShape → Prop
  | .scalar ty => s.scalar i ty
  | shape => s.kind i = .object shape ∧ (s.home i).bind (numeric s.vars) = none

instance : Decidable (Scope.data s i t) := by unfold Scope.data; split <;> infer_instance

def Scope.object (s : Scope) : ObjectC.Op → Prop
  | .reborrow d a => s.kind d = s.kind a ∧ (s.kind a).descriptor
  | .view d a o c l => s.kind a = .view l.parentStride ∧ s.kind d = .view l.childStride ∧
      s.word o ∧ s.word c ∧ (l.byElement = false → l.layout.alignment ∈ s.alignments.align)
  | .project d a idx pr => s.kind a = .view pr.parent.layout.size ∧ s.kind d = .view pr.layout.size ∧ s.word idx
  | .read d a i t => s.kind a = .view t.layout.size ∧ s.data d t ∧ s.word i
  | .write d i a t => s.kind d = .view t.layout.size ∧ s.data a t ∧ s.word i
  | _ => False

instance : Decidable (Scope.object s op) := by unfold Scope.object; split <;> infer_instance

end Vive.Core.Native.ObjectC.Machine
