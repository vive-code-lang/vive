-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.AssemblyText
import Vive.Surface.Frame.Family.Workers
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
  let (stop,text) := FamilyBody.group body i true
  (stop,lex file text (first+i))

structure AssemblyHead where
  text : Substring
  expands : Bool
  instructions : Bool
  selects : Bool

def AssemblyHead.read (line : String) : AssemblyHead :=
  let row := line.toSubstring
  let text := row.trimLeft
  ⟨text,FamilyDirective.invokes row,Source.AssemblyText.header row,Source.RowHead.begins text ["static"]⟩

def AssemblyHead.padding (h : AssemblyHead) := h.text.startPos.byteIdx

/-- Each instance shares the row margin and any selector's tokens and
    extent. Report lexical errors only when expansion visits the row. -/
def selectorInputs (file : String) (first : Nat) (body : Array String) (asm : Bool) :=
  if !asm then Thunk.pure #[] else Thunk.mk fun _ => body.mapIdx fun i line =>
    let head := AssemblyHead.read line
    (head,if FamilyDirective.starts head.text "static" then some (selectorInput file first body i) else none)

inductive CapturedSignature where
  | inputs (group : PublishedInputs) (binders : Array Token)
  | whole (signature : Logical.SignatureTemplate)

structure FragmentHead where
  names : Array String
  tokens? : Option (Array Token)

structure FragmentHeads where
  written : Array String
  reserved : Std.HashMap String Bool
  stop : Nat
  rows : Array FragmentHead
  commands : Array String

structure FragmentLocals where
  keys : Array String := #[]
  workers : WorkerSites := #[]
  selected? : Option FragmentHeads := none
  spans : Array (String × List (Nat × Nat)) := #[]

/-- Keep only the private static roles bound on this physical body row. -/
def FragmentLocals.visible (s : FragmentLocals) (j : Nat) (env : Std.HashMap String α) :=
  s.spans.foldl (init := env) fun visible (key, intervals) =>
    if intervals.any (fun (first,stop) => first < j && j < stop) then visible
    else if !intervals.any (·.1 == j) then visible.erase key
    else
      -- The binder needs its fresh slot. Its initializer can still
      -- interpolate the preceding protected input.
      let hole := "{" ++ key ++ "}"
      if visible.contains hole then visible else
        visible["`" ++ key ++ "`"]?.elim visible (visible.insert hole)

structure DeclarationFamily where
  parameters : Array TemplateFormal
  body : Array String
  file : String
  firstLine : Nat
  indent : Nat
  statements : Bool
  arithmetic : Source.ArithmeticMode
  locals : FragmentLocals := {}
  assembly : Bool := false
  literal : Source.AssemblyText.Literals body assembly := ⟨_,rfl⟩
  /-- Private signatures and published inputs keep their declaring scope. -/
  signature? : Option CapturedSignature := none
  /-- An expansion can publish a declaration authored in a separate file. -/
  sourceSite? : Option (String × Nat × Nat) := none
  exported : Bool := false
  roles : RoleDirectives := #[]
  selectors : {data // data = selectorInputs file firstLine body assembly} := ⟨_,rfl⟩

def DeclarationFamily.head (d : DeclarationFamily) (i : Nat) := AssemblyHead.read d.body[i]!

@[inline] private def savedHead (d : DeclarationFamily) (i : Nat) :=
  match d.selectors.val.get[i]? with
  | some row => row.1
  | none => AssemblyHead.read d.body[i]!

@[csimp] private theorem head_eq : DeclarationFamily.head = savedHead := by
  funext d i
  simp only [DeclarationFamily.head,savedHead,d.selectors.property,selectorInputs,
    Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?]
  cases d.assembly <;> simp [Thunk.get,Thunk.pure,Array.getElem?_mapIdx]
  cases d.body[i]? <;> rfl

def DeclarationFamily.selector (d : DeclarationFamily) (i : Nat) :=
  match d.selectors.val.get[i]? with
  | some (_,some result) => result
  | _ => selectorInput d.file d.firstLine d.body i

theorem DeclarationFamily.selector_eq (d : DeclarationFamily) (i : Nat) :
    d.selector i = selectorInput d.file d.firstLine d.body i := by
  simp only [selector,d.selectors.property,selectorInputs]
  cases d.assembly <;> simp [Thunk.get,Thunk.pure,Array.getElem?_mapIdx]
  cases d.body[i]? with
  | none => rfl
  | some row => by_cases ok : FamilyDirective.starts (AssemblyHead.read row).text "static" <;> simp [ok]

def DeclarationFamily.inputs? (s : DeclarationFamily) :=
  match s.signature? with
  | some (.inputs group _) => some group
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

structure DefaultInput where
  key : String
  source : String
  captureIndex? : Option Nat

structure Use where
  name : String
  family : DeclarationFamily
  bindings : Substitution.Bindings
  keys : LocalKeys := {}
  values : Array Capture := #[]
  books : BookSource := Thunk.pure (.ok {})
  author? : Option ModuleSite := if family.assembly then some {file := family.file} else none
  omitted : List DefaultInput := []
  privateRoots : PrivateRoots := .pure {}

end DeclarationFamily
end Vive.Surface.Frame
