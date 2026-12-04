-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Ambient.Region.Reader
import Vive.C.Views.Region.Entry
import Vive.Compiler.Correspondence.Equality
import Vive.Core.Native.FloatingC.Ambient.Formula.Reader

/-!
# Match a parsed arithmetic region to a checked Core procedure

Parameter indices bind the C guard and its data helper to the
same source values. The source recipe uses the exact multiplicative
offsets, byte orders, expression and output kind read from C.
Validation follows the source instructions, checks the leaf's
region policy and proves that its formula agrees with the parsed
expression. A raw seed must fit before the helper is entered.
-/

namespace Vive.Core.Native.ViewC.Region

open C.Views.Region
open Reference.Ambient.Region (Plan Seed Code Lane PortKind)

def port : C.Views.Region.Kind → PortKind
  | .data | .length => .view
  | .word => .word
  | .scalar _ => .scalar
  | .output _ => .empty

def arg : C.Views.Region.Integer → Arg
  | .literal n => .lit n
  | .port i => .reg i

def initial (d : C.Views.Region.Data) : Seed :=
  match d.seed with
  | .literal n => .bits (.lit n)
  | .port i => if (.scalar d.p,i) ∈ d.params then .scalar i else .bits (.reg i)

def lane (p : IEEE.Precision) (r : Sample) : Lane :=
  ⟨r.stream,C.Views.Region.layout p r.big,r.offset,r.raw,r.value,.ofShift r.shift⟩

def recipe (d : Data) : Plan :=
  ⟨d.p,d.expr,d.params.map (port ·.1),d.samples.map (lane d.p),d.captured,initial d,arg d.initial,d.limit,
    d.rank,d.accumulator,d.nextValue,d.output,d.typed,none⟩

def validParam (d : Data) : Kind × Nat → Bool
  | (.data,_) | (.word,_) => true
  | (.scalar p,_) => p == d.p
  | (.output p,i) => i == d.output && p == (if d.typed then d.p else .binary64)
  | _ => false

def Covered (k : Kernel) : Prop := match k.data.seed with
  | .literal n => n.toNat < 2^k.data.p.width
  | .port i => (C.Views.Region.Kind.scalar k.data.p,i) ∈ k.data.params ∨ k.data.p = IEEE.Precision.binary64 ∨
      ∃ c ∈ k.shape.tests, c.1 = C.Views.Region.Integer.port i ∧ c.2.toNat < 2^k.data.p.width

instance : Decidable (Covered k) := by unfold Covered; split <;> infer_instance

def shapeArgs (params : Params) := params.filterMap fun
  | (.data,i) => some (Kind.length,i)
  | (.word,i) => some (.word,i)
  | _ => none

def Ordered (k : Kernel) :=
  k.data.params.map Prod.snd = List.range k.data.params.length ∧
  k.data.params.all (validParam k.data) ∧ k.shape.params = shapeArgs k.data.params

instance : Decidable (Ordered k) := by unfold Ordered; infer_instance

structure Accelerated (p : Checked) (q : CheckedProc) (k : Kernel) where
  ordered : Ordered k
  ready : Covered k
  code : Code (recipe k.data) p q

def validate (p : Checked) (q : CheckedProc) (k : Kernel) : Option (Accelerated p q k) := do
  if compatible : Ordered k ∧ Covered k then
    return ⟨compatible.1,compatible.2,← Reference.Ambient.Region.certify (recipe k.data) p q⟩
  else none

structure Selection (p : Checked) (key symbol : String) (u : C.TranslationUnit) where
  proc : CheckedProc
  selected : p.findProc? key = some proc
  entry : C.Views.Region.Entry u symbol
  reduction : Accelerated p proc entry.kernel

def inspect (p : Checked) (key symbol : String) (u : C.TranslationUnit) : Result (Selection p key symbol u) := do
  match h : p.findProc? key with
  | some proc =>
    let some e := C.Views.Region.locate u symbol | throw s!"{symbol}: unrecognized arithmetic reduction"
    let some code := validate p proc e.kernel | throw s!"{key}: different source reduction"
    return ⟨proc,h,e,code⟩
  | none => throw s!"{key}: missing source procedure"

end Vive.Core.Native.ViewC.Region
