-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Types.Basic
import Vive.Surface.Syntax.Declarations

namespace Vive.Surface

structure NumericDomain where
  lower : Int
  upper : Int
  deriving Inhabited, Repr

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

/-- One checked owner operation observed on a resident parent. -/
structure ResidentOperation where
  role : String
  parentInput : Nat
  residentInput : Nat
  deriving Inhabited

/-- Private resident roles have an exact Source parent and one checked producer.
    They are not ordinary owner/finalizer mappings. The carrier is the exact Core
    spelling of the producer's fresh success output: a parent-loaned `ref<word>`
    for word residents, the anchored nominal itself for anchored roles. -/
structure ResidentRole where
  parent : Ty
  producer : String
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
  deriving Inhabited

/-- One resident-backed call site, tying a checked operation to its resident. -/
structure ResidentCallSite where
  operation : String
  resident : ResidentSite
  deriving Inhabited

/-- One copied return from an already certified lexical resident arm. -/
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

structure TypeEnv where
  domains : Std.HashMap String NumericDomain := {}
  records : Std.HashMap String (Array (String × Ty)) := {}
  layouts : Std.HashMap String ValueLayout := {}
  sums : Std.HashMap String (Array (String × Array Ty)) := {}
  resources : Std.HashMap String (Option String) := {}
  ownerTypes : Std.HashMap String String := {}
  pendingRoots : Std.HashMap String String := {}
  privateCarriers : Std.HashMap String String := {}
  residents : Std.HashMap String ResidentRole := {}
  residentProducers : Std.HashMap String String := {}
  residentOperations : Std.HashMap String ResidentOperation := {}
  contextualPositions : Bool := true
  hosts : Std.HashMap String (Array (String × Ty)) := {}
  signatures : Std.HashMap String FunctionType := {}
  deriving Inhabited

def TypeEnv.hasResident (env : TypeEnv) : Ty -> Bool
  | .named n => env.residents.contains n
  | .result a b => env.hasResident a || env.hasResident b
  | _ => false

def TypeEnv.domain (e : TypeEnv) : Ty → Option NumericDomain
  | .named n => e.domains[n]?
  | _ => none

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

def TypeEnv.declared (e : TypeEnv) (n : String) :=
  e.domains.contains n || e.records.contains n || e.sums.contains n || e.resources.contains n

def TypeEnv.asType (e : TypeEnv) (name : String) : Ty :=
  if e.declared name then .named name
  else match name with | "Bytes" => .view .bytes | "Words" => .view .words | _ => .named name

def TypeEnv.annotation (e : TypeEnv) (n : String) : Ty :=
  if n.startsWith "Result[" && n.endsWith "]" then
    match (n.drop 7 |>.dropRight 1).splitOn "," with
    | [a,b] => .result (e.asType a) (e.asType b)
    | _ => e.asType n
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

partial def TypeEnv.width (e : TypeEnv) (ty : Ty) : Nat := Id.run do
  if let .named n := ty then
    if let some layout := e.layouts[n]? then return layout.width
  if e.isRecord ty then return (e.fields ty).foldl (fun n f => n+e.width f.2) 0
  if e.isOutcome ty then
    return 1+(e.alternatives ty).foldl (fun n v => max n (v.2.foldl (fun m f => m+e.width f) 0)) 0
  return 1

inductive CallTarget where
  | procedure (name : String)
  | convert (type : Ty)
  | lanes
  | record (type : Ty)
  | alternative (type : Ty) (ordinal : Nat)
  deriving Inhabited, Repr, BEq

structure ExprInfo where
  type : Ty
  constant : Option Int := none
  call : Option CallTarget := none
  deriving Inhabited, Repr

abbrev SiteMap (α : Type) := Std.HashMap (Nat × Nat) α

def Site.key (s : Site) :=
  if s.ordinal == 0 then (s.line, s.column) else (0, s.ordinal)

structure TemplateRequestOrigin where
  functionName : String
  path : String
  site : Site
  deriving Inhabited

structure TemplateOrigin where
  declaration : String
  binder : String
  argument : Ty
  requests : Array TemplateRequestOrigin := #[]
  deriving Inhabited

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
  residentCalls : SiteMap ResidentCallSite := {}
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

end Vive.Surface
