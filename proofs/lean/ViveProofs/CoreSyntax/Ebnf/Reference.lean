-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Reader
import ViveProofs.CoreSyntax.Ebnf.Storage
import ViveProofs.CoreSyntax.Ebnf.Instructions
import ViveProofs.CoreSyntax.Ebnf.Slots
import ViveProofs.CoreSyntax.Ebnf.ByteFields
import ViveProofs.CoreSyntax.Ebnf.Frame
import ViveProofs.CoreSyntax.File.Source

/-! A successful link supplies the maintained productions together
    with the hypotheses of the parser correspondence theorems. -/
namespace ViveProofs.CoreSyntax.Ebnf

structure Reference (markdown : String) where
  rules : Grammar.Rules
  document : Document markdown rules
  views : Views rules
  edges : Edges rules
  storage : Storage rules
  forms : Grammar.Supplies rules instructions
  numbers : Numbers rules
  types : Grammar.Supplies rules constructors
  fields : Grammar.Supplies rules slots
  bytes : ByteRules rules
  frames : FrameRules rules

private def witness (part : String) (p : Prop) [Decidable p] : Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error ("unrecognized Core " ++ part)

def link (markdown : String) : Except String (Reference markdown) := do
  match result : read markdown with
  | .error e => throw e
  | .ok rules =>
    let v ← witness "view program or access mode" (Views rules)
    let e ← witness "continuation syntax" (Edges rules)
    let s ← witness "foreign mode or table width" (Storage rules)
    let f ← Grammar.supply rules instructions
    let n ← witness "signed bound or fixed integer" (Numbers rules)
    let t ← Grammar.supply rules constructors
    let slots ← Grammar.supply rules slots
    let b ← witness "bytefields" (ByteRules rules)
    let schemas ← witness "frame declarations" (FrameRules rules)
    return ⟨rules,read_iff.mp result,v.down,e.down,s.down,f.down,n.down,t.down,slots.down,b.down,schemas.down⟩

namespace Reference
open Vive.Core

/-- The production reader returns a syntax tree. With the reference
    linked, its canonical spelling has a storage-type derivation.
    Angle-bracket input also has one for its compact source spelling. -/
def readType (r : Reference md) (source : String) : Result {t : TypeExpr //
    Types.Form source t ∧ Packed r.rules storageType t.render ∧
      ('.' ∉ source.toList → Packed r.rules storageType (Text.compact source))} :=
  match h : TypeExpr.read source with
  | .error msg => .error msg
  | .ok t =>
    have term := Types.read_iff.mp h
    .ok ⟨t,term,rendered_type r.types r.numbers term,source_type r.types r.numbers term⟩

def readSlot (r : Reference md) (scope : TypeScope) (params : List String) (location word : String) :
    Result {slot : Slot // Resolved.TypedSlot scope params location word slot ∧
      ('.' ∉ word.toList → Packed r.rules (.ref "typed-slot") (Text.compact word))} :=
  match h : Vive.Frontend.Header.slot scope.resolve params location word with
  | .error msg => .error msg
  | .ok slot =>
    .ok ⟨slot,(Resolved.slot_iff _).mp h,typed_slot r.fields r.types r.numbers scope h⟩

/-- Recover the physical words and their packed EBNF field derivations,
    with the bounds and separation guaranteed by the production parser. -/
def readByteFields (r : Reference md) (source : String) :
    Result {out : ByteFields // ∃ words, Unicode.Sentence source.toList words ∧ ByteRules.Checked r.rules words out} :=
  match h : ByteFields.parse (Vive.Source.tokens source) with
  | .error msg => .error msg
  | .ok out => .ok ⟨out,_,(Unicode.tokens_iff source).mp rfl,(r.bytes.bytefields_iff).mp h⟩

/-- Certify the frame declarations in a physical Core file with
    their ordered schema semantics and maintained EBNF productions. -/
def readFrames (r : Reference md) (source : String) (file : Option String := none) :
    Result {out : List Vive.FrameSyntax.Frame // ∃ m, File.Physical source file m ∧
      Schemas.Collection [m] out ∧ FrameRules.Conforms r.rules [m]} := do
  let m ← File.certify source file
  match h : Vive.Frontend.Layouts.frames [m.val] with
  | .error msg => .error msg
  | .ok out =>
    have ok := Schemas.frames_iff.mp h
    .ok ⟨out,m.val,m.property.1,ok,r.frames.conforms ok⟩

end Reference
end ViveProofs.CoreSyntax.Ebnf
