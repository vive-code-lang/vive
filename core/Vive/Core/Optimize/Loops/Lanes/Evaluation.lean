-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Lanes.Terms
import Vive.Core.Reference.FrameOccupancy.Projections
import Vive.Core.CopyBytes.Writes

/-! Evaluate a single lane and prepare its writes before publishing any of them. -/
namespace Vive.Core.Loops.Lanes

open Reference

/-- Values for one lane at group entry. Address arithmetic for a cursor is
    evaluated in mathematical integers before conversion to a Core word. -/
structure Inputs where
  slots : Slots
  mem : Memory
  cursors : Array Nat
  ordinal : Nat
  images : String → Array UInt64 := fun _ => #[]

def Inputs.word (input : Inputs) (slot : Nat) : Option UInt64 := do
  let actual ← (liveAt input.slots slot).toOption
  let word ← match actual with
    | .word w => some w
    | .octet b => some b.toUInt64
    | .fp _ raw => some raw.toNat.toUInt64
    | _ => none
  if !input.cursors.contains slot then return word
  let index := word.toNat + input.ordinal
  guard (index < UInt64.size)
  return index.toUInt64

def cellBits? : Reference.Value → Option UInt64
  | .word n => some n
  | .octet n => some n.toUInt64
  | _ => none

def Inputs.image? (input : Inputs) (source : ImageSource) (i : Nat) : Option UInt64 := do
  match source with
  | .worker name => (input.images name)[i]?
  | .cells slot =>
    let store ← (liveAt input.slots slot).toOption
    cellBits? (← FrameOccupancy.Composition.resident store i)

def Inputs.extent (input : Inputs) (slot : Nat) : Option UInt64 := do
  return (← (readByteView input.slots slot).toOption).length.toUInt64

def Inputs.origin? (input : Inputs) (origin : Origin) : Option UInt64 :=
  origin.resolve (fun t => Capture.read? t input.word) input.extent fun i width => do
    let x ← input.word i
    if x.toNat * width.toNat < UInt64.size then some (x * width) else none

def Span.address? (span : Span) (input : Inputs) : Option (ByteView × UInt64) := do
  let view ← (readByteView input.slots span.view).toOption
  let origin ← span.base.elim (some 0) input.origin?
  let index := span.indexAt origin.toNat (← input.word span.cursor).toNat
  guard (index < UInt64.size && index + span.layout.bytes ≤ view.length)
  return (view, index.toUInt64)

def Value.eval? (input : Inputs) (terms : Array UInt64) : Value → Option UInt64
  | .literal word => some word
  | .input slot => input.word slot
  | .term index => terms[index]?

def Test.eval? (test : Test) (input : Inputs) (terms : Array UInt64) : Option Bool := do
  return test.cmp.eval (← test.left.eval? input terms) (← test.right.eval? input terms) == test.takeTrue

namespace Evaluation

def raw (p : IEEE.Precision) (word : UInt64) := BitVec.ofNat p.width word.toNat

/-- Evaluate the checked scalar vocabulary on its ABI bit representation.
    The frame checker establishes operand kinds. The builder handles checked
    narrow conversions before inserting a scalar node. -/
def scalarBits : ScalarOp UInt64 UInt64 → Option UInt64
  | .integer op a b => op.eval a b
  | .copy x | .wordOfBool x | .wordOfOctet x | .bits _ x => some x
  | .boolSet b => some (if b then 1 else 0)
  | .boolXor x y => some (if x != y then 1 else 0)
  | .octetOfWord x => if x ≤ 255 then some x else none
  | .fromBits p x => if x.toNat < 2^p.width then some x else none
  | .project .. | .tag .. | .toInt .. => none
  | .ofInt p r x => some (IEEE.ofInt p (r.decode x)).toNat.toUInt64
  | .convert p q x => some (IEEE.convert p q (raw p x)).toNat.toUInt64
  | .neg p x => some (IEEE.negate p (raw p x)).toNat.toUInt64
  | .sqrt p x => some (IEEE.sqrt p (raw p x)).toNat.toUInt64
  | .binary p op x y => some (op.apply p (raw p x) (raw p y)).toNat.toUInt64
  | .fma p x y z => some (IEEE.fma p (raw p x) (raw p y) (raw p z)).toNat.toUInt64

end Evaluation

open Evaluation

def gatherAddress? (input : Inputs) (terms : Array UInt64) (slot : Nat)
    (layout : ByteLayout) (index : Value) : Option (ByteView × UInt64) := do
  let view ← (readByteView input.slots slot).toOption
  let offset ← index.eval? input terms
  guard (offset.toNat + layout.bytes ≤ view.length)
  return (view, offset)

def Term.eval? (input : Inputs) (terms : Array UInt64) : Term → Option UInt64
  | .imageRead source count dst index => do
    let ordinal ← index.eval? input terms
    let row ← input.image? source ordinal.toNat
    if ordinal.toNat < count ∧ row.toNat ≤ dst.upper.toNat then some row else none
  | .gather slot layout index => do
    let (view, offset) ← gatherAddress? input terms slot layout index
    return view.wordAt input.mem offset.toNat layout
  | .read span => do
    let (view, index) ← span.address? input
    return view.wordAt input.mem index.toNat span.layout
  | .scalar op => do
    scalarBits (← op.traverse (Value.eval? input terms) (Value.eval? input terms))
  | .fromInt32 p signed x => do
    return (← IEEE.fromInt32? p signed (← x.eval? input terms)).toNat.toUInt64
  | .trunc p k x => do IEEE.Ambient.truncate? p k (raw p (← x.eval? input terms))
  | .extent slot => input.extent slot
  | .zeros side x => do return side.count (← x.eval? input terms)
  | .magnitude x => do return wordMagnitude (← x.eval? input terms)
  | .binary op x y => do return op.eval (← x.eval? input terms) (← y.eval? input terms)
  | .select test a b => do
    let v := if ← test.eval? input terms then a else b
    v.eval? input terms

/-- The same expression DAG and predicates carried by the selected plan.
    Preparation returns no publishable value at the first failed predicate. -/
def Body.values? (body : Body) (input : Inputs) : Option (Array UInt64) :=
  body.terms.foldlM (fun values term => (term.eval? input values).map values.push) #[]

def Body.prepare? (body : Body) (input : Inputs) : Option (Array UInt64) :=
  (body.values? input).filter fun values =>
    body.windows.all (fun last => (last.address? input).isSome) &&
    body.tests.allM (·.eval? input values) == some true

structure ByteWrite where
  slot : Nat
  index : UInt64
  value : UInt64
  layout : ByteLayout := .u8

structure PreparedWrite where
  view : ByteView
  index : Nat
  value : UInt64
  layout : ByteLayout := .u8

def ByteWrite.prepare (slots : Slots) (w : ByteWrite) : Option PreparedWrite :=
  match readByteView slots w.slot with
  | .error _ => none
  | .ok view =>
    if w.index.toNat + w.layout.bytes ≤ view.length ∧ w.value ≤ w.layout.maxValue ∧ view.external then
      some ⟨view, w.index.toNat, w.value, w.layout⟩
    else none

def Body.prepareWrites? (body : Body) (input : Inputs) : Option (List PreparedWrite) := do
  let terms ← body.prepare? input
  body.fields.toList.mapM fun (span,value) => do
    let (_, index) ← span.address? input
    let write : ByteWrite := ⟨span.view,index,← value.eval? input terms,span.layout⟩
    write.prepare input.slots

def PreparedWrite.apply (w : PreparedWrite) (m : Memory) : Memory :=
  RepeatedStores.writeField w.view m w.index w.value w.layout

end Vive.Core.Loops.Lanes
