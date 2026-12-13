-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Reader
import ViveProofs.CoreSyntax.Ebnf.Provider.Shapes
import ViveProofs.CoreSyntax.Ebnf.Assembly.Shapes
import ViveProofs.CoreSyntax.Ebnf.Tables.Shapes
import ViveProofs.CoreSyntax.Ebnf.Maps.Shapes
import ViveProofs.CoreSyntax.Ebnf.System
import ViveProofs.CoreSyntax.Ebnf.StorageProc.Shapes
import ViveProofs.CoreSyntax.Ebnf.Invocation.Derivation
import ViveProofs.CoreSyntax.Ebnf.Documents.Reader
import ViveProofs.CoreSyntax.Ebnf.Slots
import ViveProofs.CoreSyntax.Ebnf.Instructions
import ViveProofs.CoreSyntax.Ebnf.Nominal.Words
import ViveProofs.CoreSyntax.Ebnf.ByteFields
import ViveProofs.CoreSyntax.Ebnf.Methods
import ViveProofs.CoreSyntax.Ebnf.Bindings
import ViveProofs.CoreSyntax.Ebnf.Frame
import ViveProofs.CoreSyntax.File.Source

/-! A successful link supplies the maintained productions together
    with the hypotheses of the parser correspondence theorems. -/
namespace ViveProofs.CoreSyntax.Ebnf

structure Reference (markdown : String) where
  rules : Grammar.Rules
  document : Document markdown rules
  documents : Documents.Ruleset rules
  views : Views rules
  edges : Edges rules
  storage : Storage rules
  tables : Tables.Forms rules
  maps : Maps.Forms rules
  assembly : Assembly.Forms rules
  providers : Grammar.Supplies rules Provider.shapes
  calls : Grammar.Supplies rules Invocation.productions
  forms : Grammar.Supplies rules instructions
  numbers : Numbers rules
  types : Grammar.Supplies rules constructors
  fields : Grammar.Supplies rules slots
  records : Grammar.Supplies rules Nominal.shapes
  bytes : ByteRules rules
  system : SystemRules rules
  values : StorageOp.Forms rules
  procedures : StorageProc.Forms rules
  library : LibraryRule rules
  capability : Capability rules
  ordinary : OrdinaryRules rules
  permit : PermitRule rules
  cut : CutRule rules
  frames : FrameRules rules
  methods : MethodRules rules

private def witness (part : String) (p : Prop) [Decidable p] : Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error ("unrecognized Core " ++ part)

def link (markdown : String) : Except String (Reference markdown) := do
  match result : read markdown with
  | .error e => throw e
  | .ok rules =>
    let documents ← witness "ordinary document and imports" (Documents.Ruleset rules)
    let v ← witness "view program or access mode" (Views rules)
    let e ← witness "continuation syntax" (Edges rules)
    let s ← witness "foreign mode or table width" (Storage rules)
    let tbl ← witness "literal tables" (Tables.Forms rules)
    let maps ← witness "byte-map headers" (Maps.Forms rules)
    let asm ← witness "assembly blocks" (Assembly.Forms rules)
    let prov ← Grammar.supply rules Provider.shapes
    let calls ← Grammar.supply rules Invocation.productions
    let f ← Grammar.supply rules instructions
    let n ← witness "signed bound or fixed integer" (Numbers rules)
    let t ← Grammar.supply rules constructors
    let slots ← Grammar.supply rules slots
    let records ← Grammar.supply rules Nominal.shapes
    let b ← witness "bytefields" (ByteRules rules)
    let system ← witness "System operands" (SystemRules rules)
    let values ← witness "typed value operands" (StorageOp.Forms rules)
    let procedures ← witness "typed procedure bodies" (StorageProc.Forms rules)
    let library ← witness "qualified library operations" (LibraryRule rules)
    let capability ← witness "protocol capabilities" (Capability rules)
    let ordinary ← witness "ordinary procedure syntax" (OrdinaryRules rules)
    let permit ← witness "effect and field paths" (PermitRule rules)
    let cut ← witness "named argument and capability cuts" (CutRule rules)
    let schemas ← witness "frame declarations" (FrameRules rules)
    let methods ← witness "procedure headers and method bindings" (MethodRules rules)
    return ⟨rules,read_iff.mp result,documents.down,v.down,e.down,s.down,tbl.down,maps.down,asm.down,prov.down,calls.down,f.down,n.down,t.down,slots.down,records.down,b.down,system.down,values.down,procedures.down,library.down,capability.down,ordinary.down,permit.down,cut.down,schemas.down,methods.down⟩

namespace Reference
open Vive.Core

/-- Read the complete ordinary grammar on the supplied physical text. -/
def readDocument (r : Reference md) (text : String) : Result (PLift (Documents.Source r.rules text)) :=
  Documents.certify r.documents text

theorem readDocument_iff (r : Reference md) :
    (r.readDocument text).isOk ↔ Documents.Source r.rules text := Documents.certify_iff r.documents

theorem invocations (r : Reference md) : Invocation.Ruleset r.rules :=
  ⟨r.permit,r.cut,r.frames,r.edges,r.calls⟩

/-- Resolve a restricted call's operand paths. Both its physical
    opcode and its canonical numeric rendering derive from C0. -/
def readLimit (r : Reference md) (op : String) (args : List String) :
    Result {ps : List Effects.Permit // Call.Permissions.Limits args op ps ∧
      Packed r.rules Restricted.form op ∧ Packed r.rules Restricted.form (Effects.callSpelling ps)} :=
  match ok : Effects.parseLimit op args with
  | .error e => .error e
  | .ok ps =>
    if lex : Accepts r.rules Restricted.form (Restricted.terminals op) then
      .ok ⟨ps,Call.Permissions.limit_iff.mp ok,⟨_,lex,(Restricted.preserves _).symm⟩,
        ⟨_,Restricted.canonical r.permit ok,(Restricted.preserves _).symm⟩⟩
    else .error "expected a named operand or decimal permit index"

def valueRules (r : Reference md) : StorageOp.Link r.rules := ⟨r.values,r.bytes⟩

/-- Certify the typed value opcode and the exact roles of all its operands. -/
def readStorageValue (r : Reference md) (ws : List String) :
    Result (PLift (CoreSyntax.StorageOp.Form ws ∧ Accepts r.rules (.ref "storage-value") ws)) :=
  if h : CoreSyntax.StorageOp.Form ws then .ok ⟨h,r.valueRules.form_iff.mpr h⟩ else
    .error "expected a typed storage operation and its operands"

/-- Recover the syntactic roles and checked meaning of a System operation. -/
def readSystem (r : Reference md) (p : Program) (decl : Proc) (words : List String) :
    Result {op : Op // ∃ cmd : SystemOp.Command, words = cmd.words ∧ cmd.valid ∧ SystemOp.Meaning (.ofProc decl) cmd op} :=
  if form : Accepts r.rules (.ref "system-op") words then
    match checked : Check.resolveOp p (.ofProc decl) words with
    | .ok op => .ok ⟨op,r.system.resolved_iff.mp ⟨form,checked⟩⟩
    | .error why => .error why
  else .error "expected a System instruction"

def ordinarySyntax (r : Reference md) : Ordinary.Syntax r.rules := ⟨r.ordinary,r.frames,r.capability⟩

def readProcedure (r : Reference md) (d : Vive.Source.Declaration) :
    Result (PLift (Written r.rules (.ref "procedure") (Ordinary.words d))) :=
  (Ordinary.certify r.rules d).elim (.error s!"{d.header.location}: outside the ordinary procedure grammar") .ok

/-- The source spelling and canonical rendering both derive from
    the linked storage-type production. -/
def readType (r : Reference md) (source : String) : Result {t : TypeExpr //
    Types.Form source t ∧ Packed r.rules storageType t.render ∧
      Packed r.rules storageType (Text.compact source)} :=
  match h : TypeExpr.read source with
  | .error msg => .error msg
  | .ok t =>
    have term := Types.read_iff.mp h
    .ok ⟨t,term,rendered_type r.types r.numbers term,source_type r.types r.numbers term⟩

def readSlot (r : Reference md) (scope : TypeScope) (params : List String) (location word : String) :
    Result {slot : Slot // Resolved.TypedSlot scope params location word slot ∧
      Packed r.rules (.ref "typed-slot") (Text.compact word)} :=
  match h : Vive.Frontend.Header.slot scope.resolve params location word with
  | .error msg => .error msg
  | .ok slot =>
    .ok ⟨slot,(Resolved.slot_iff _).mp h,typed_slot r.fields r.types r.numbers scope h⟩

/-- Recover the physical words and their packed EBNF field derivations,
    with the bounds and separation guaranteed by the production parser. -/
def readByteFields (r : Reference md) (source : String) :
    Result {out : ByteFields // ∃ words, Unicode.Sentence source.toList words ∧
      ByteRules.Checked r.rules (Vive.Source.nominalHeader words).2 out} :=
  match h : ByteFields.parse (Vive.Source.nominalHeader (Vive.Source.tokens source)).2 with
  | .error msg => .error msg
  | .ok out => .ok ⟨out,_,(Unicode.tokens_iff source).mp rfl,(r.bytes.bytefields_iff).mp h⟩

/-- Certify the frame declarations in a physical Core file with
    their ordered schema semantics and maintained EBNF productions. -/
def readFrames (r : Reference md) (source : String) (file : Option String := none) :
    Result {out : List Vive.FrameSyntax.Frame // ∃ m, File.Rendered source file m ∧
      Schemas.Collection [m] out ∧ FrameRules.Conforms r.rules [m]} := do
  let m ← File.certify source file
  match h : Vive.Frontend.Layouts.frames [m.val] with
  | .error msg => .error msg
  | .ok out =>
    have ok := Schemas.frames_iff.mp h
    .ok ⟨out,m.val,m.property.1,ok,r.frames.conforms ok⟩

/-- Certify the complete header of a parsed method declaration. -/
def readMethod (r : Reference md) (d : Vive.Source.Declaration) :
    Result {out : Vive.Source.Procedure × ProcedureName // MethodRules.Checked r.rules d.header.words out.1 out.2} := do
  if start : methodStart d.header.words then
    match read : d.parseProcedure with
    | .error msg => throw msg
    | .ok p =>
      match name : declaredProc p.name with
      | .error msg => throw msg
      | .ok n => return ⟨(p,n),(r.methods.checked_iff d).mp ⟨(methodStart_iff _).mp start,read,name⟩⟩
  else throw "expected a method header"

/-- Resolve a binding and certify its original words, including the
    method application, receiver positions and implementation parameters. -/
def readBinding (r : Reference md) (scope : TypeScope) (path : String) (line : Line) :
    Result {out : MethodBinding // Accepts r.rules (.ref "storage-binding") (line.words ++ ["\n"]) ∧
      Physical.Bindings.Binding scope path line out} :=
  match h : Vive.Frontend.readBinding scope.resolve path line with
  | .error msg => .error msg
  | .ok out => .ok ⟨out,(r.methods.binding_iff scope).mp h⟩

/-- Read a qualified protocol operation with the physical slot and
    import scope used by its caller. -/
def readLibrary (r : Reference md) (libs : List Vive.Std.Library) (slots words : List String) (valid : Protocol.Names slots) :
    Result {op : Vive.Std.Operation // Accepts r.rules (.ref "library-op") words ∧ Protocol.Command slots words op ∧ op.library ∈ libs} :=
  match h : Vive.Std.Primitives.lower libs slots words with
  | .error msg => .error msg
  | .ok op => .ok ⟨op,(r.library.scoped_iff ((Protocol.lower_iff.mp h).1.operand valid)).mp h⟩

/-- Read the authority of a physical signature and certify every
    marker on its entry and both exits against the linked grammar. -/
def readGrants (r : Reference md) (libs : List Vive.Std.Library) (s : Vive.Source.Signature) :
    Result {out : IR.CapabilityFrame // Protocol.Authority libs s out ∧ Capability.Boundaries r.rules s} :=
  match h : Vive.Frontend.parseCapabilities libs s with
  | .error msg => .error msg
  | .ok out =>
    have authority := (Protocol.capabilities_iff s).mp h
    .ok ⟨out,authority,r.capability.all authority⟩

end Reference
end ViveProofs.CoreSyntax.Ebnf
