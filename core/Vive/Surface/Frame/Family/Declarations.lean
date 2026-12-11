-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.AssemblyText
import Vive.Surface.Syntax.Scope
import Vive.Surface.Frame.Codes.Data
import Vive.Surface.Frame.Origins

/-! Template definitions, their providers and the bindings retained for an expansion. -/
namespace Vive.Surface.Frame

inductive TemplateInput where
  | text
  | capture (type? : Option {s : String // validName s})
  | fallback (text : String)
  deriving Inhabited

def TemplateInput.annotated? (name : String) : Option TemplateInput :=
  if h : validName name then some (.capture (if name == "expr" then none else some ⟨name,h⟩))
  else none

def TemplateInput.captured (input : TemplateInput) := input matches .capture _

structure TemplateFormal where
  key : String
  input : TemplateInput
  deriving Inhabited

/-- A local keeps its authored key, including braces for explicit interpolation. -/
def FragmentLocal := String

structure DeclarationFamily where
  parameters : Array TemplateFormal
  body : Array String
  file : String
  firstLine : Nat
  indent : Nat
  statements : Bool
  arithmetic : Source.ArithmeticMode
  literal : Source.AssemblyText.Literals body := ⟨_,rfl⟩
  locals? : Option (Array FragmentLocal) := none
  assembly : Bool := false
  modeUse? : Option (Nat × String) := none
  /-- A public signature carries the inputs resolved in its declaring scope. -/
  inputs? : Option PublishedInputs := none
  /-- An expansion can publish a declaration authored in a separate file. -/
  sourceSite? : Option (String × Nat) := none

def DeclarationFamily.declarationSite (d : DeclarationFamily) : String × Nat × Nat :=
  let (path,column) := d.sourceSite?.getD (d.file,1)
  (path,d.firstLine-1,column)

def DeclarationFamily.names (f : DeclarationFamily) := f.parameters.map (·.key)

abbrev DeclarationFamilies := Std.HashMap String DeclarationFamily

abbrev StatementRule := String → String → Bool

structure PublishedTemplates where
  rule? : Option StatementRule := none
  candidates : Thunk (Std.HashMap String (List DeclarationFamily)) := Thunk.pure {}
  visible : String → Bool := fun _ => false
  definitionMode? : DeclarationFamily → Option Source.ArithmeticMode := fun _ => none

instance : Inhabited PublishedTemplates := ⟨{}⟩

def PublishedTemplates.providers (s : PublishedTemplates) (name : String) :=
  (s.candidates.get.getD name []).filter (s.visible ·.file)

/-- An explicit family binding wins over an inherited name. Public imports
    contribute the original definitions, coalesced by provider file. -/
structure TemplateScope where
  direct : DeclarationFamilies := {}
  published : PublishedTemplates := {}
  deriving Inhabited

instance : Coe DeclarationFamilies TemplateScope := ⟨fun direct => {direct}⟩

def TemplateScope.withRule (s : TemplateScope) (rule : Option StatementRule) :=
  {s with published := {s.published with rule? := rule}}

def TemplateScope.extend (s : TemplateScope) (defs : DeclarationFamilies) :=
  {s with direct := s.direct.union defs}

def PublishedTemplates.lookup? (s : PublishedTemplates) (name : String) : Option DeclarationFamily :=
  match s.providers name with
  | [d] => some d
  | _ => none

def TemplateScope.lookup? (s : TemplateScope) (name : String) : Option DeclarationFamily :=
  s.direct[name]? <|> s.published.lookup? name

def TemplateScope.unknown (s : TemplateScope) (name : String) : String :=
  match s.published.providers name with
  | a :: b :: _ => s!"ambiguous declaration family '{name}' from '{a.file}' and '{b.file}'"
  | _ => s!"unknown declaration family '{name}'"

namespace DeclarationFamily

structure Capture where
  formal : String
  start : Nat
  stop : Nat
  supplied? : Option (String × LocalMarks) := none
  type? : Option {s : String // validName s} := none

abbrev BookSource := Thunk (Except String Codes)

structure Use where
  name : String
  family : DeclarationFamily
  bindings : Substitution.Bindings
  keys : LocalKeys := {}
  values : Array Capture := #[]
  books : BookSource := Thunk.pure (.ok {})
  after? : Option Source.ArithmeticMode := none
  omitted : List (String × String) := []
  scope : TemplateScope := {}
  privateRoots : PrivateRoots := .pure {}

def Use.privateKeys (u : Use) :=
  let locals : Array String := u.family.locals?.getD #[]
  locals ++ u.values.map (·.formal)

end DeclarationFamily
end Vive.Surface.Frame
