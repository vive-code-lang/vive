-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Line
import Vive.Core.IR.ValueType
import Vive.Source.Signature.Types
import Vive.Source.RecordSyntax
import Vive.Source.Targets

namespace Vive.Source

inductive WordArithmetic where
  | checked | wrapping | trap
  deriving BEq, Inhabited, DecidableEq

def WordArithmetic.text : WordArithmetic → String
  | .checked => "checked"
  | .wrapping => "wrapping"
  | .trap => "trap"

/-- Complete lexical policy of a logical body. A declaration or header
    pin chooses both its word operations and its floating operators. -/
structure ArithmeticMode where
  word : WordArithmetic
  ambient : Bool := false
  deriving DecidableEq, Inhabited

def ArithmeticMode.checked : ArithmeticMode := ⟨.checked, false⟩
def ArithmeticMode.wrapping : ArithmeticMode := ⟨.wrapping, false⟩

def ArithmeticMode.read? (word : String) (ambient : Bool := false) : Option ArithmeticMode :=
  match word with
  | "checked" => some ⟨.checked, ambient⟩
  | "wrapping" => some ⟨.wrapping, ambient⟩
  | "trap" => some ⟨.trap, ambient⟩
  | _ => none

def ArithmeticMode.parse? : List String → Option ArithmeticMode
  | [word] => ArithmeticMode.read? word
  | [word, "ambient"] => ArithmeticMode.read? word true
  | _ => none

def ArithmeticMode.text (m : ArithmeticMode) :=
  if m.ambient then m.word.text ++ " ambient" else m.word.text

structure Procedure where
  name : String
  frame : Signature
  cold : Bool
  deriving Repr, Inhabited

/-- Actions in unwind order. Each runs on refusal. The flag also
    selects it on success, as when restoring an edited field. -/
abbrev LabelCleanup := List (Bool × List String)

structure TaskObservation where
  ticket : String
  results : List String
  deriving DecidableEq

structure LabelDuties where
  actions : LabelCleanup := []
  tasks : List (String × TaskObservation) := []
  deriving DecidableEq

/-- Source information that a physical word table cannot express. -/
inductive TableType where
  | cell (ty : String)
  | column (ty : String)
  | rows (offsets width : String)
  | codeColumn (ty : String)

/-- Lexical operands in the original expansion, before source locations are projected. -/
structure WorkerBody where
  site : Nat × Nat
  parent : Nat × Nat
  through : Nat
  operands : Thunk (Array ((Nat × Nat) × String))

/-- The authored header and its resolved arguments, before adding captures. -/
structure WorkerSite where
  keyword : Nat × Nat
  frame : Signature
  body? : Option WorkerBody

/-- A local name selects a slot, projection or callable for a half-open interval. -/
structure ScopedPlace where
  name : String
  slot : String
  site : Nat × Nat
  start : Nat × Nat
  stop : Nat × Nat
  projectionType? : Option String := none
  /-- The worker keyword and its frame before lifting adds captures. -/
  call? : Option WorkerSite := none
  deriving Inhabited

/-- One complete top-level declaration. Block bodies retain their lexical
    lines; interpretation of a table row, frame field or instruction belongs
    to the declaration which owns it. -/
structure Declaration where
  peer? : Option String := none
  localHeader? : Option Bool := some true
  /-- The authored data name is visible to importers. Its physical header
      separately controls access to fields and constructors. -/
  exported : Bool := false
  header : Line
  body : Array Line := #[]
  procedure : Option Procedure := none
  tableType? : Option TableType := none
  /-- Source constructor arguments omitted at a call site. These values
      travel with the declaration alongside its ordinary layout. -/
  fieldDefaults? : Option (List (String × Int)) := none
  /-- Nominal spelling and overrides shared by the type and its checked empty constructor. -/
  emptyValue? : Option (String × List (String × Int)) := none
  sourceName? : Option String := none
  sourceSlots : List (String × String) := []
  scopedPlaces? : Option (List ScopedPlace) := none
  /-- Lexical place aliases at authored labels, before Core resolves its slots. -/
  labelPlaces : List (String × List (String × String)) := []
  /-- Scope actions and visible task bindings at a label. -/
  labelDuties? : Option (List (String × LabelDuties)) := none
  /-- Resolved arithmetic for an authored logical body. Moving the body
      can pin the mode at this column if it was inherited. -/
  wordArithmetic : Option ArithmeticMode := none
  arithmeticColumn : Nat := 0
  /-- Absent declarations consulted during body elaboration. A package consumer
      may select a different target when any of these become visible. -/
  missingCalls? : Option (List String) := none
  /-- Private grants in operand order, indexed by body row. A binding
      uses row zero for its method and implementation. -/
  callSites : Array (Nat × Array (Option String)) := #[]
  deriving Inhabited

def Declaration.words (d : Declaration) : List String :=
  match d.header.words with
  | "private" :: rest | "policy" :: rest => rest
  | words => words

def Declaration.isCodeColumn (d : Declaration) := d.tableType? matches some (.codeColumn _)

def Declaration.isColumn (d : Declaration) := d.tableType? matches some (.column _) | some (.codeColumn _)

def Declaration.tableHeader (d : Declaration) : List String :=
  match d.tableType? with
  | some (.cell ty) | some (.column ty) | some (.codeColumn ty) => d.words.set 2 ty
  | some (.rows offsets width) => d.words ++ ["offsets",offsets,width]
  | none => d.words

/-- An explicit catalog and a variant's ordered cases occupy the same namespace. -/
structure CodeFamily where
  name : String
  macro? : Option String
  declaration : Declaration

def Declaration.codeFamily? (d : Declaration) : Option CodeFamily :=
  if d.procedure.isSome then none else
  match (recordModifiers d.header.words).2.2 with
  | "codes" :: key :: options => some ⟨key,options[1]?,d⟩
  | "variant" :: raw :: _ => some ⟨Targets.name raw,none,d⟩
  | _ => none

def CodeFamily.conflict (f : CodeFamily) : String :=
  let label := f.declaration.sourceName?.getD f.name
  s!"duplicate code family '{label}'. Give variants and explicit codes distinct names."

def Declaration.isPrivate (d : Declaration) := d.header.words.head? == some "private"

def Declaration.issuedIn (d : Declaration) (path : String) :=
  if d.localHeader? == some true && d.header.file == some path then some path else none

structure Module where
  file : Option String
  declarations : Array Declaration := #[]
  dependencies : List String := []
  /-- Wire layout labels visible in this file's physical operands. -/
  byteNames? : Option (List (String × String)) := none
  /-- Lexical spellings of the named frames available for physical expansion. -/
  frameNames : List (String × String) := []
  deriving Inhabited

def Module.imports (m : Module) : List String :=
  m.declarations.toList.filterMap fun d => match d.header.words with
    | ["import", name] => some name
    | _ => none

end Vive.Source
