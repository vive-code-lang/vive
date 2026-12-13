-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.AssemblyText
import Vive.Surface.Syntax.Scope
import Vive.Surface.Frame.Codes.Data
import Vive.Surface.Frame.Origins
import Vive.Surface.Frame.Family.Directive
import Vive.Surface.Frame.Family.Group

/-! Template definitions, their providers and the bindings retained for an expansion. -/
namespace Vive.Surface.Frame

/-- An annotation is inserted into one generated binding line. -/
abbrev TemplateType := {s : String // s.contains '\n' = false}

inductive TemplateBinding where
  | value (type? : Option TemplateType)
  | place
  | constant
  deriving Inhabited

inductive TemplateInput where
  | text
  | capture (binding : TemplateBinding)
  deriving Inhabited

def TemplateInput.captured (input : TemplateInput) := input matches .capture _

structure TemplateFormal where
  key : String
  input : TemplateInput
  default? : Option String := none
  deriving Inhabited

def selectorInput (file : String) (first : Nat) (body : Array String) (i : Nat) :=
  let (stop,text) := FamilyBody.group body i
  (stop,lex file text (first+i))

/-- Copies share a selector's tokens and extent. Report lexical errors
    only when expansion visits the row. -/
@[specialize] def selectorSlots (rows : Array String) (input : Nat → α) : Array (Option α) :=
  rows.mapIdx fun i row =>
    if FamilyDirective.starts row.toSubstring.trimLeft "static" then some (input i) else none

def selectorInputs (file : String) (first : Nat) (body : Array String) (asm : Bool) :=
  if asm then selectorSlots body (selectorInput file first body) else #[]

inductive CapturedSignature where
  | inputs (group : PublishedInputs)
  | whole (signature : Logical.SignatureTemplate)

structure DeclarationFamily where
  parameters : Array TemplateFormal
  body : Array String
  file : String
  firstLine : Nat
  indent : Nat
  statements : Bool
  arithmetic : Source.ArithmeticMode
  literal : Source.AssemblyText.Literals body := ⟨_,rfl⟩
  locals : Array String := #[]
  assembly : Bool := false
  /-- Private signatures and published inputs keep their declaring scope. -/
  signature? : Option CapturedSignature := none
  /-- An expansion can publish a declaration authored in a separate file. -/
  sourceSite? : Option (String × Nat × Nat) := none
  exported : Bool := false
  roles : RoleDirectives := #[]
  selectors : {data // data = selectorInputs file firstLine body assembly} := ⟨_,rfl⟩

def DeclarationFamily.selector (d : DeclarationFamily) (i : Nat) :=
  match d.selectors.val[i]? with
  | some (some result) => result
  | _ => selectorInput d.file d.firstLine d.body i

theorem DeclarationFamily.selector_eq (d : DeclarationFamily) (i : Nat) :
    d.selector i = selectorInput d.file d.firstLine d.body i := by
  unfold selector
  rw [d.selectors.property]
  unfold selectorInputs selectorSlots
  by_cases h : d.assembly
  · rw [if_pos h,Array.getElem?_mapIdx]
    cases d.body[i]? with
    | none => rfl
    | some row =>
      by_cases ok : FamilyDirective.starts row.toSubstring.trimLeft "static" <;> simp [ok]
  · simp [h]

def DeclarationFamily.inputs? (s : DeclarationFamily) :=
  match s.signature? with
  | some (.inputs group) => some group
  | _ => none

def DeclarationFamily.declarationSite (d : DeclarationFamily) : String × Nat × Nat :=
  d.sourceSite?.getD (d.file,d.firstLine-1,1)

/-- Import aliases share an identity. Equal spellings in different
    modules can designate different templates on the same call path. -/
def DeclarationFamily.definitionId (f : DeclarationFamily) := (f.file,f.firstLine)

def DeclarationFamily.statement? (f : DeclarationFamily) :=
  if f.statements && !f.assembly then some f.definitionId else none

def DeclarationFamily.names (f : DeclarationFamily) := f.parameters.map (·.key)

abbrev DeclarationFamilies := Std.HashMap String DeclarationFamily

/-- A literal nested invocation uses its defining file's lexical bindings. -/
structure TemplateScope where
  direct : DeclarationFamilies := {}
  definitions : Std.HashMap String DeclarationFamilies := {}
  deriving Inhabited

instance : Coe DeclarationFamilies TemplateScope := ⟨fun direct => {direct}⟩

def TemplateScope.extend (s : TemplateScope) (defs : DeclarationFamilies) :=
  {s with direct := s.direct.union defs}

def TemplateScope.lookup? (s : TemplateScope) (name : String) : Option DeclarationFamily :=
  s.direct[name]?

/-- A caller-supplied token keeps its original scope even when
    forwarded by a template with a different lexical environment. -/
def TemplateScope.at? (s : TemplateScope) (root : String) (origin : Option RowOrigin) (name : Token) :=
  match origin.bind (·.module? name.column) with
  | none => s.lookup? name.text
  | some file =>
    if file == root then s.lookup? name.text
    else s.definitions[file]?.bind (·[name.text]?)

namespace DeclarationFamily

structure Capture where
  formal : String
  start : Nat
  stop : Nat
  supplied? : Option (String × LocalKey) := none
  binding : TemplateBinding

abbrev BookSource := Thunk (Except String Codes)

structure Use where
  name : String
  family : DeclarationFamily
  bindings : Substitution.Bindings
  keys : LocalKeys := {}
  values : Array Capture := #[]
  books : BookSource := Thunk.pure (.ok {})
  omitted : List (String × String) := []
  privateRoots : PrivateRoots := .pure {}

def Use.privateKeys (u : Use) :=
  u.family.locals ++ u.values.map (·.formal)

end DeclarationFamily
end Vive.Surface.Frame
