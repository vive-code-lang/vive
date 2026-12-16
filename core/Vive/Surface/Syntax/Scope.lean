-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.TreeMap.Basic
import Vive.Surface.Syntax.Tree
import Vive.Source.LayoutQuery
import Vive.SourceSlots.Names

/-! Lexical bindings and member resolution shared by framed headers and bodies. -/
namespace Vive.Surface

structure SyntaxIssue where
  token : Token
  message : String

def SyntaxIssue.missing (t : Token) : SyntaxIssue := ⟨t,s!"'{t.text}' is not in the template's defining scope"⟩

abbrev SyntaxResult := Except SyntaxIssue

@[inline] def SyntaxResult.inFile (path : String) : SyntaxResult α → Except String α
  | .ok x => .ok x
  | .error e => failAt path e.token.toSite "S_SYNTAX" e.message

/-- Resolve a type before joining tokens can erase their different
    origins. A failed lookup rejects capture from another file. -/
structure TypeLookup where
  name? : Site → String → Option String
  /-- Literal frame markers use the defining scope. A supplied
      parameter has no such scope and binds in the receiving file. -/
  frameNames? : Site → Option (String → Option String) := fun _ => none
  counts : List Token → SyntaxResult (List Token) := Except.ok
  parameter : Site → Site → String → Option String := fun _ _ n => some n

instance : CoeFun TypeLookup (fun _ => Site → String → Option String) := ⟨TypeLookup.name?⟩

@[inline] def TypeLookup.bindAt (names : TypeLookup) (site : Site) (ty : String) : SyntaxResult String :=
  match names site ty with
  | some name => .ok name
  | none =>
    match SourceSlots.identifier ty with
    | .error why => .error ⟨site.token ty,why⟩
    | .ok _ =>
      let e := SyntaxIssue.missing (site.token ty)
      .error {e with message := e.message ++ ". Import or declare the type, pass it as a syntax input, or bind it with signature Args<T>(x:T) or places<T> x:T."}

/-- A parameter keeps its declaring token when a header or body is expanded. -/
def TypeLookup.shadow (params : List (String × Site)) (lookup : TypeLookup) : TypeLookup :=
  {lookup with name? := fun site n =>
    match params.lookup n with
    | none => lookup site n
    | some decl => lookup.parameter decl site n}

inductive EncodingPart where
  | bits | msb | low | high

def EncodingPart.ofName? : String → Option EncodingPart
  | "bits" => some .bits
  | "msb" => some .msb
  | "low" => some .low
  | "high" => some .high
  | _ => none

/-- Recognize a numeric property before resolving its type or byte layout. -/
inductive NumericMember where
  | lower | upper | infinity | nan | bits
  | query (kind : Source.LayoutQuery)
  | extent

def NumericMember.named? : String → Option NumericMember
  | "min" => some .lower
  | "max" => some .upper
  | "extent" => some .extent
  | "bit_width" => some (.query .width)
  | "bit_mask" => some (.query .bitMask)
  | "msb_mask" => some (.query .msbMask)
  | "is_signed" => some (.query .signed)
  | "inf" => some .infinity
  | "nan" => some .nan
  | "bits" => some .bits
  | "fraction_bits" => some (.query .fractionBits)
  | "exponent_bits" => some (.query .exponentBits)
  | "exponent_bias" => some (.query .bias)
  | _ => none

def NumericMember.bound? (member : NumericMember) (lo hi : Int) : Option Int :=
  match member with
  | .lower => some lo
  | .upper => some hi
  | _ => none

inductive ScalarEndpoint where
  | encoding (bits : Nat)
  | typed (name member : String)
  | query (name : String) (kind : Source.LayoutQuery)
  | integer (ty : String) (value : Int)

/-- Declarations and physical operands consume digits directly. -/
def ScalarEndpoint.value? : ScalarEndpoint → Option Int
  | .encoding n => some n
  | .integer _ n => some n
  | _ => none

inductive MemberAccess where
  | field (name : String)
  | window

/-- An implicit receiver can open a cell, select a stored child, or do both. -/
structure MemberOwner where
  resident : Option String := none
  child : Option String := none

/-- Dimensions use the digits of a computed integer. Expressions apply
    the already resolved constructor before consuming a postfix. -/
@[inline] def Token.integerValue (t : Token) (e : Expr) : Expr :=
  match t.role with
  | .integer ty => .call {t with text := ty} #[e]
  | _ => e

/-- Use the mathematical value of a constant for a label or width. -/
def Expr.constantDigits : Expr → Expr
  | .call {role := .integer _, ..} ⟨[n]⟩ => n
  | e => e

/-- A bound has its declared type. The token fixes that constructor
    even when a local place or callable has the same spelling. -/
def ScalarEndpoint.expr (root : Token) : ScalarEndpoint → Expr
  | .encoding bits => .literalAt root.toSite bits
  | .integer ty value =>
    let magnitude := Expr.literalAt root.toSite value.natAbs
    let n := if value < 0 then Expr.unary {root with text := "-"} magnitude else magnitude
    ({root with role := .integer ty} : Token).integerValue n
  | .typed name key => .field (.name root) {root with text := key, role := .endpoint name}
  | .query name kind => .field (.name root) {root with text := kind.op, role := .typeQuery name}

structure ValueNames where
  operation? : Token → Option Token := fun _ => none
  selected? : Option (Expr → MemberAccess → Option MemberOwner) := none

@[inline] def selectedParent (symbols : Option ValueNames) (base : Expr) (site : Site) (access : MemberAccess) : Expr :=
  match (symbols.bind (·.selected?)).bind (· base access) with
  | some owner =>
    let base := if owner.resident.isSome then .index base site (.literalAt site 0) else base
    owner.child.elim base (fun child => .field base (site.token child))
  | none => base

@[inline] def selectedField (symbols : Option ValueNames) (base : Expr) (field : Token) : Expr :=
  .field (selectedParent symbols base field.toSite (.field field.text)) field

/-- The base and saved offsets name physical places. Rebuilding the
    path at a use postpones element checks until the selected operation. -/
inductive PlaceIndex where
  | literal (value : Nat) (byte : Bool := false)
  | saved (slot : String) (byte : Bool := false)
  deriving Inhabited

def PlaceIndex.atByte : PlaceIndex → PlaceIndex
  | .literal n _ => .literal n true
  | .saved k _ => .saved k true

def PlaceIndex.expression (i : PlaceIndex) (alias : String → Token) : Expr :=
  let (idx,byte) := match i with
    | .saved n b => (Expr.name (alias ("#" ++ n)),b)
    | .literal v b => (Expr.literal (alias (toString v)) v,b)
  if byte then .unary (alias "@") idx else idx

structure NamedPlace where
  ty : String
  root : String
  fields : List Token
  items : List (PlaceIndex × List Token) := []
  deriving Inhabited

def NamedPlace.projected (path : NamedPlace) : Bool :=
  !(path.fields.isEmpty && path.items.isEmpty)

def NamedPlace.spelling (path : NamedPlace) : String :=
  path.items.foldl (fun base (i,fs) =>
    let (idx,byte) := match i with | .saved n b => (n,b) | .literal v b => (toString v,b)
    let idx := if byte then "@" ++ idx else idx
    ".".intercalate ((base ++ "[" ++ idx ++ "]") :: fs.map Token.text))
    (".".intercalate (path.root :: path.fields.map Token.text))

def NamedPlace.expression (path : NamedPlace) (useSite : Token) (symbols : Option ValueNames := none) : Expr :=
  let alias := fun text => { useSite with text, role := .spelling useSite.tagName }
  let fields := fun (e : Expr) (fs : List Token) => fs.foldl (fun x f =>
    selectedField symbols x (useSite.fieldAlias f)) e
  let root := fields (.name (alias ("#" ++ path.root))) path.fields
  path.items.foldl (fun e (i,fs) =>
    fields (.index e useSite.toSite (i.expression alias)) fs) root

def NamedPlace.append (path : NamedPlace) (fields : List Token) (ty : String) : NamedPlace :=
  match path.items.getLast? with
  | none => {path with ty,fields := path.fields ++ fields}
  | some (i,fs) => {path with ty,items := path.items.dropLast ++ [(i, fs ++ fields)]}

def NamedPlace.inputs (path : NamedPlace) : List String :=
  path.root :: path.items.filterMap fun | (.saved s _,_) => some s | _ => none

def NamedPlace.capture (path : NamedPlace) (lookup : String → String) : NamedPlace :=
  { path with root := lookup path.root, items := path.items.map fun
    | (.saved s b,fs) => (.saved (lookup s) b,fs)
    | item => item }

abbrev NamedPlaces := Std.HashMap String NamedPlace

namespace Frame

inductive PlaceNames where
  | alias (name : Token)
  /-- Named fields retain both their record key and their expanded place.
      A selector belongs to a statement. A signature introduces formals. -/
  | fields (names : List (String × Token)) (selector? : Option Token)
  | remaining (bound : Std.HashSet String)

structure PlaceBinding where
  target : Token
  fields : List Token
  names : PlaceNames
  items : List (Expr × List Token) := []

def PlaceBinding.path (b : PlaceBinding) := ".".intercalate (b.target.text :: b.fields.map Token.text)

structure Logical.Parameter where
  inputPath : List String := []
  name : String
  ty : String
  mode : String := ""
  opening? : Option PlaceBinding := none
  defaultValue? : Option Int := none
  captured : Bool := false
  /-- The setting consulted before a group or exit renames this slot. -/
  typeRole? : Option String := none
  deriving Inhabited

/-- A backtick is outside the alphabet of authored names. Dots remain
    available for selectors within a grouped place. -/
def Logical.Parameter.slotName (path : List String) : String :=
  Identifier.privatePrefix ++ "`".intercalate path

def Logical.Parameter.validInput (p : Logical.Parameter) :=
  let name := if p.inputPath.isEmpty then Identifier.valid p.name true
    else p.name == Logical.Parameter.slotName p.inputPath && p.inputPath.all (Identifier.valid · true)
  name && ["","out","edit","take","val"].contains p.mode

abbrev PublishedInputs := {ps : List Logical.Parameter // ps.all Logical.Parameter.validInput}

def PublishedInputs.check (ps : List Logical.Parameter) : Except String PublishedInputs :=
  if h : ps.all Logical.Parameter.validInput then .ok ⟨ps,h⟩ else .error "invalid published signature"

abbrev InputKey := Option (String × Nat) × String
abbrev InputLookup := InputKey → Option (Except String PublishedInputs)

def InputKey.ofToken (name : Token) : InputKey :=
  match name.role with
  | .issuedInput origin => (some origin,name.text)
  | _ => (none,name.text)

structure InputScope where
  own : Std.TreeMap InputKey PublishedInputs := {}
  inherited? : Option InputLookup := none
  bound : Array PublishedInputs := #[]
  deriving Inhabited

def InputScope.find? (s : InputScope) (key : InputKey) :=
  (s.own[key]?).map Except.ok <|> s.inherited?.bind (· key)

def InputScope.at? (s : InputScope) (name : Token) :=
  match name.role with
  | .signatureInput i => s.bound[i]?.map Except.ok
  | _ => s.find? (InputKey.ofToken name)

structure HeaderRoles where
  inputOpenings : Std.HashMap String PlaceBinding := {}
  named : Std.HashMap String String := {}
  defaultType : Option String := none
  editInputs : Std.HashSet String := {}
  deriving Inhabited

/-- Complete signatures retain the roles of their declarations. -/
structure Logical.SignatureTemplate where
  tokens : Array Token
  defaults : HeaderRoles := {}
  names : List String := []
  bound : Array PublishedInputs := #[]
  /-- The issuer and frame keys of private members named by its masks or loans. -/
  privateSlots? : Option (String × Std.HashMap String String) := none

abbrev Logical.Signatures := Std.TreeMap String Logical.SignatureTemplate

structure IssuedSignatures where
  origin? : Site → Option Site → Option (String × Nat)
  lookup? : Option (String × Nat) → Token → Option Logical.SignatureTemplate
  roles? : String × Nat → Option (Except String HeaderRoles) := fun _ => none

structure PlaceTypes extends HeaderRoles where
  /-- Slots introduced by the most recent named setting. -/
  assigned : List Logical.Parameter := []
  nominals : Std.HashMap String String := {}
  parameters : List String := []
  groups : InputScope := {}
  issuer? : Option IssuedSignatures := none
  /-- Type tokens borrowed from the file predate a worker's parameters. -/
  lexical? : Option TypeLookup := none
  /-- Names yet to be shadowed in the current declaration group. -/
  inherited : Std.HashMap String String := {}
  /-- A signature or inferred parameter can add a header-only name.
      Until then, the body and header share the same table. -/
  locals? : Option (Std.HashMap String String) := none
  defaultHere : Bool := false
  inlineOpen : Bool := false
  deriving Inhabited

def PlaceTypes.forBody (p : PlaceTypes) : PlaceTypes :=
  {named := p.locals?.getD p.named, defaultType := p.defaultType, parameters := p.parameters, nominals := p.nominals}

def PlaceTypes.bindParams (p : PlaceTypes) (params : List String) :=
  if params.isEmpty then p else
  let parameters := if p.parameters.isEmpty then params else params ++ p.parameters.filter (!params.contains ·)
  {p with parameters}

def PlaceTypes.enter (p : PlaceTypes) :=
  {p with inherited := p.named, defaultHere := false}

structure HeaderScope where
  signatures : Logical.Signatures := {}
  defaults : PlaceTypes := {}
  deriving Inhabited

end Frame

end Vive.Surface
