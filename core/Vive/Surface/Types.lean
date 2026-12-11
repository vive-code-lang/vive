-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.TreeMap.Basic
import Vive.Surface.Host.Fields
import Vive.Surface.Intrinsic
import Vive.Surface.Syntax.Declarations

namespace Vive.Surface

/-- A declared interval uses a checked word. An intrinsic keeps its own
    signedness and width through numeric helper specialization. -/
inductive NumericDomain where
  | interval (lower upper : Int)
  | integer (rep : Core.IntRep)
  deriving Inhabited, Repr

namespace NumericDomain

def lower : NumericDomain → Int
  | .interval lo _ => lo
  | .integer r => r.lower

def upper : NumericDomain → Int
  | .interval _ hi => hi
  | .integer r => r.upper

def rep : NumericDomain → Core.IntRep
  | .interval lo _ => ⟨lo < 0,.u64⟩
  | .integer r => r

def allowsWrapping : NumericDomain → Bool
  | .interval lo hi => lo == 0 && hi == 2^64-1
  | .integer _ => true

end NumericDomain

structure FunctionType where
  params : Array (String × Ty) := #[]
  result : Ty
  modes : Array ParamMode := #[]
  effects : Array String := #[]
  deriving Inhabited, Repr

inductive ResidentKind where
  | word
  | anchored
  deriving Inhabited, BEq

/-- A retained iterator depends on the view of this exact parent parameter. -/
structure ResidentInput where
  parentInput : Nat
  residentInput : Nat
  deriving Inhabited

/-- All producers of a role agree on the parent and instantiated carrier. -/
structure ResidentRole where
  parent : Ty
  parentInput : Nat
  carrier : String
  kind : ResidentKind := .word
  deriving Inhabited

/-- Filled by the ownership walk, after resolving an actual live parent DutyId.
    The first profile admits only original named duties (.inl origin). -/
structure ResidentSite where
  producer : String
  role : String
  parent : Prod Nat Nat
  binder : Prod Nat Nat
  deriving Inhabited, BEq

/-- The innermost loan ended by a return. -/
structure ResidentReturnSite where
  resident : ResidentSite
  result : Ty
  deriving Inhabited

/-- By-value storage and maximum live ownership are computed once per
    declaration, bottom up through the acyclic layout graph. -/
structure ValueLayout where
  width : Nat
  owners : Nat
  hasRecord : Bool
  deriving Inhabited

abbrev RecordTable := Std.HashMap String (Array (String × Ty))
abbrev SumTable := Std.HashMap String (Array (String × Array Ty))
abbrev LayoutTable := Std.HashMap String ValueLayout

structure TypeEnv where
  domains : Std.HashMap String NumericDomain := {}
  records : RecordTable := {}
  layouts : LayoutTable := {}
  sums : SumTable := {}
  resources : Std.HashMap String (Option String) := {}
  ownerTypes : Std.HashMap String String := {}
  pendingRoots : Std.HashMap String String := {}
  privateCarriers : Std.HashMap String String := {}
  residents : Std.HashMap String ResidentRole := {}
  residentProducers : Std.HashMap String String := {}
  residentInputs : Std.HashMap String (Array ResidentInput) := {}
  contextualPositions : Bool := true
  hosts : Host.FieldIndex := {}
  procedures : Std.HashSet String := {}
  signatures : Std.HashMap String FunctionType := {}
  deriving Inhabited

def TypeEnv.hasResident (env : TypeEnv) : Ty -> Bool
  | .named n => env.residents.contains n
  | .result a b => env.hasResident a || env.hasResident b
  | _ => false

def TypeEnv.declared (e : TypeEnv) (n : String) :=
  e.domains.contains n || e.records.contains n || e.sums.contains n || e.resources.contains n

def TypeEnv.asType (e : TypeEnv) (name : String) : Ty :=
  match Intrinsic.lookup? name e.declared with
  | some binding => binding.type name
  | none => .named name

def TypeEnv.domain (e : TypeEnv) : Ty → Option NumericDomain
  | .named n => do
    if let some d := e.domains[n]? then return d
    let some (.integer rep) := Intrinsic.lookup? n e.declared | none
    return .integer rep
  | _ => none

def TypeEnv.integerRep? (e : TypeEnv) (ty : Ty) : Option Core.IntRep :=
  (e.domain ty).map NumericDomain.rep

/-- Bits that can be set in a transported word. Signed integers are
    sign-extended. A declared interval keeps its 64-bit carrier. -/
def wordMask : Option Core.IntRep → UInt64
  | some rep => if rep.signed then -1 else rep.upper.toNat.toUInt64
  | none => -1

/-- A resolved type keeps its meaning across module boundaries. In a
    local body a helper wins even while its signature awaits inference. -/
def TypeEnv.converts (e : TypeEnv) (t : Token) :=
  (t.role == .numeric || !e.procedures.contains t.text) && (e.domain (e.asType t.text)).isSome

def TypeEnv.fields (e : TypeEnv) : Ty → Array (String × Ty)
  | .named n => e.records.getD n #[]
  | _ => #[]

def TypeEnv.alternatives (e : TypeEnv) : Ty → Array (String × Array Ty)
  | .result ok err => #[("Ok",#[ok]),("Err",#[err])]
  | .named n => e.sums.getD n #[]
  | _ => #[]

def TypeEnv.isRecord (e : TypeEnv) : Ty → Bool
  | .named n => e.records.contains n
  | _ => false

def TypeEnv.isOutcome (e : TypeEnv) : Ty → Bool
  | .result .. => true
  | .named n => e.sums.contains n
  | _ => false

def TypeEnv.isResource (e : TypeEnv) : Ty → Bool
  | .named n => e.resources.contains n
  | _ => false

def TypeEnv.isScalar (e : TypeEnv) (ty : Ty) := ty == .named "Bool" || (e.domain ty).isSome

def TypeEnv.known (e : TypeEnv) (n : String) := e.declared n || e.isScalar (.named n)

def TypeEnv.annotation (e : TypeEnv) (n : String) : Ty :=
  if let some (ok,err) := TypeRef.resultNames? n then .result (e.asType ok) (e.asType err)
  else if n.startsWith "host " then .host (n.drop 5) else e.asType n

def TypeEnv.resolve (e : TypeEnv) : TypeRef → Ty
  | .named n => e.asType n.text
  | .host n => .host n.text
  | .result ok err => .result (e.asType ok.text) (e.asType err.text)

def TypeEnv.ownerCount (e : TypeEnv) : Ty → Nat
  | .named n => if e.resources.contains n then 1 else (e.layouts[n]?.map (·.owners)).getD 0
  | .result a b => max (e.ownerCount a) (e.ownerCount b)
  | _ => 0

def TypeEnv.hasRecord (e : TypeEnv) : Ty → Bool
  | .named n => e.records.contains n || (e.layouts[n]?).any (·.hasRecord)
  | .result a b => e.hasRecord a || e.hasRecord b
  | _ => false

/-- A layout read uses the cache before expanding declared fields.
    A finite expansion returns its exact word count. -/
def ValueLayout.words? (layouts : LayoutTable) (records : RecordTable) (sums : SumTable) (ty : Ty) : Option Nat := do
  match ty with
  | .named name =>
    if let some layout := layouts[name]? then return layout.width
    if let some fields := records[name]? then
      fields.foldlM (fun count field => return count + (← ValueLayout.words? layouts records sums field.2)) 0
    else if let some variants := sums[name]? then
      let width ← variants.foldlM (fun largest variant => do
        let size ← variant.2.foldlM (fun count payload => return count + (← ValueLayout.words? layouts records sums payload)) 0
        return max largest size) 0
      return 1 + width
    else return 1
  | .result a b => return 1 + max (← ValueLayout.words? layouts records sums a) (← ValueLayout.words? layouts records sums b)
  | _ => return 1
partial_fixpoint

def TypeEnv.width (e : TypeEnv) (ty : Ty) : Nat :=
  (inline (ValueLayout.words? e.layouts e.records e.sums ty)).getD 0

inductive CallTarget where
  | procedure (name : String)
  | convert
  | lanes
  | record (type : Ty)
  | alternative (type : Ty) (ordinal : Nat)
  deriving Inhabited, Repr, DecidableEq

structure ExprInfo where
  type : Ty
  constant : Option Int := none
  call : Option CallTarget := none
  deriving Inhabited, Repr

/-- Explicit calls and checked projections convert to their solved site type. -/
def ExprInfo.conversion? (info : ExprInfo) : Option Ty :=
  if info.call matches some .convert then some info.type else none

abbrev SiteMap (α : Type) := Std.HashMap (Nat × Nat) α

/-- Block entry retains the visible bindings. A persistent tree shares
    unchanged paths when an inner block introduces or shadows a name. -/
abbrev ScopedBindings (α : Type) := Std.TreeMap String α

def Site.key (s : Site) :=
  if s.ordinal == 0 then (s.line, s.column) else (0, s.ordinal)

structure TemplateRequestOrigin where
  functionName : String
  path : String
  site : Site
  deriving Inhabited

structure TemplateOrigin where
  source : Decl
  binder : String
  argument : Ty
  requests : Array TemplateRequestOrigin := #[]
  deriving Inhabited

def TemplateOrigin.declaration (o : TemplateOrigin) := o.source.name.text

structure CheckedFunction where
  path : String
  decl : Decl
  params : Array (String × Ty) := #[]
  result : Ty
  exprs : SiteMap ExprInfo := {}
  bindings : SiteMap Ty := {}
  origins : SiteMap Token := {}
  calls : Array String := #[]
  effects : Array String := #[]
  templateOrigin : Option TemplateOrigin := none
  residentSites : SiteMap ResidentSite := {}
  residentReturns : SiteMap ResidentReturnSite := {}
  deriving Inhabited

def CheckedFunction.info (f : CheckedFunction) (e : Expr) := f.exprs.get! e.site.key

def CheckedFunction.bindingType (f : CheckedFunction) (t : Token) := f.bindings.get! t.toSite.key

/-- A public authored numeric scheme is not a ground checked function. Closed
    instances retain their own checked function and exact nominal provenance. -/
structure NumericScheme where
  path : String
  decl : Decl
  calls : Array String := #[]
  deriving Inhabited

structure CheckedModule where
  types : TypeEnv
  functions : Array CheckedFunction
  numericSchemes : Array NumericScheme := #[]
  deriving Inhabited

def CheckedModule.instances (m : CheckedModule) : Std.HashMap String TemplateOrigin :=
  m.functions.foldl (fun out f => match f.templateOrigin with
    | some origin => out.insert f.decl.name.text origin
    | none => out) {}

end Vive.Surface
