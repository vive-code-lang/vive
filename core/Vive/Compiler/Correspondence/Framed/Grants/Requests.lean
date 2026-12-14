-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Grants.Retirement
import Vive.Compiler.Correspondence.Framed.Windows.Read
import Vive.Compiler.Correspondence.Framed.Addresses
import Vive.Compiler.Correspondence.Framed.PlaceSyntax

/-! Recover the receiver and coordinate expressions directly from
    the expanded logical argument, including its edit marker. -/
namespace Vive.Compiler.Correspondence.Framed.Grants
open Core
open Windows (Coordinate Snapshot)

def term (expr : Surface.Expr) := match expr with
  | .unary marker base => if marker.text == "edit" then base else expr
  | _ => expr

def parent (expr : Surface.Expr) := match term expr with
  | .window root .. => (addressWindow? expr <|> Surface.Frame.Callables.selectedWindow? root).getD root
  | other => other

def range? (expr : Surface.Expr) : Option (Surface.Expr × Surface.Expr) := match term expr with
  | .window _ _ first count => some (first,count)
  | _ => none

def memberFields? (e : Surface.Expr) : Option (List String) := do
  let (.index ..,fields) := Surface.Frame.fieldPath (parent e) | none
  return fields

/-- A whole array field needs only the projection. A cut also
    records its bounds relative to that descriptor. -/
def fullMember? (e : Surface.Expr) (x : NamedInput) : Option (List String) := do
  let (i,n) ← range? e
  guard (Windows.entire i n && (x.grant?.bind Grant.extent?).isNone)
  memberFields? e

def interval? (e : Surface.Expr) (x : NamedInput) :=
  if (fullMember? e x).isSome || (addressWindow? e).isSome then none else range? e

structure Bounds where
  first : Snapshot
  count : Snapshot
  deriving DecidableEq

def Bounds.args (b : Bounds) := (b.first.saved,b.count.saved)

def Bounds.window (b : Bounds) (pos stride : Nat) : CallWindow := ⟨pos,b.first.saved,b.count.saved,stride⟩

structure Written (p : Frame.Order.Program) (q : CheckedProc) (pc : Nat) (x : Surface.Expr) (b : Snapshot) : Prop where
  read_ : ∃ c : Coordinate, c.expr = x ∧ c.Known p.script b
  value : b.Valid p q pc

private def coordinate (checks : Frame.Lifetime.Checks p q) (pc : Nat) (e : Surface.Expr) (copy : Coordinate) :
    Result {b // Written p q pc e b} :=
  letI := checks.available
  let c := {copy with expr := e}
  match hit : c.resolve p.script with
  | .error why => .error why
  | .ok v => if valid : c.direct?.all (· == c.value) ∧ v.Valid p q pc then
      .ok ⟨v,⟨c,rfl,hit,valid.1⟩,valid.2⟩
    else .error "different grant coordinate"

inductive Requested (p : Frame.Order.Program) (q : CheckedProc) (pc : Nat) : Option (Surface.Expr × Surface.Expr) → Option Bounds → Prop where
  | whole : Requested p q pc none none
  | subrange (first : Written p q pc a b.first) (count : Written p q pc c b.count)
      (ordered : b.first.ready ≤ b.count.first) : Requested p q pc (some (a,c)) (some b)

private def pair (checks : Frame.Lifetime.Checks p q) (pc : Nat)
    (terms : Option (Surface.Expr × Surface.Expr)) (actual : Option (Coordinate × Coordinate)) :
    Result {b // Requested p q pc terms b} :=
  match terms, actual with
  | none,none => .ok ⟨none,.whole⟩
  | some (a,c),some (x,y) => do
    let ⟨first,l⟩ ← coordinate checks pc a x
    let ⟨count,r⟩ ← coordinate checks pc c y
    if h : first.ready ≤ count.first then return ⟨some ⟨first,count⟩,.subrange l r h⟩
    throw "different grant coordinate order"
  | _,_ => .error "missing grant bounds"

/-- The immediate receiver supplies the cut's units. A layout projection
    precedes the cut. Lending octet storage preserves byte coordinates. -/
def stride (q : CheckedProc) (slot : Nat) :=
  (Check.slotAt q.decl slot).ty.packedFormat?.elim 1 (·.layout.bytes)

def byteTerms (width : Nat) (es : Option (Surface.Expr × Surface.Expr)) :=
  es.map fun (a,n) => (Windows.byteCount width a,Windows.byteCount width n)

/-- Both element reads finish before either conversion. A reused
    product must be the same checked multiplication of the same stable cut. -/
def byteProduct (p : Frame.Order.Program) (width : Nat) (cut bytes : Snapshot) : Bool :=
  if bytes.value != bytes.saved then false else
  match cut.saved,bytes.value with
  | .lit n,.lit x => x.toNat == n.toNat * width
  | src,.reg dst => Id.run do
    let k := bytes.copied
    let some (.step (.cmp .le x limit) yes no) := p.read (k-2) | return false
    let some (.step (.bin .mul d a b) next _) := p.read (k-1) | return false
    return k ≥ 2 && yes == k-1 && no != yes && next == k &&
      x == src && limit == .lit ((UInt64.size - 1) / width).toUInt64 &&
      d == dst && a == src && b == .lit width.toUInt64
  | _,_ => false

inductive Extent (p : Frame.Order.Program) (q : CheckedProc) (pc width : Nat)
    (terms : Option (Surface.Expr × Surface.Expr)) : Option Bounds → Prop where
  | same (plain : width = 1 ∨ terms.isNone) (bounds : Requested p q pc terms b) : Extent p q pc width terms b
  | cells (source : Requested p q pc terms (some raw))
      (result : Requested p q pc (byteTerms width terms) (some b))
      (after : width ≠ 1 ∧ raw.count.ready ≤ b.first.first)
      (offset : byteProduct p width raw.first b.first)
      (length : byteProduct p width raw.count b.count) : Extent p q pc width terms (some b)

def extent (checks : Frame.Lifetime.Checks p q) (pc width : Nat) (terms : Option (Surface.Expr × Surface.Expr)) (g : Grant) :
    Result {b // Extent p q pc width terms b} := do
  let ⟨raw,h⟩ ← pair checks pc terms g.bounds?
  if direct : width = 1 ∨ terms.isNone then return ⟨raw,.same direct h⟩
  else
    let ⟨out,s⟩ ← pair checks pc (byteTerms width terms) g.bytes?
    match raw,h,out,s with
    | some a,h,some b,s =>
      if valid : a.count.ready ≤ b.first.first ∧ byteProduct p width a.first b.first ∧
          byteProduct p width a.count b.count then return ⟨some b,.cells h s ⟨fun eq => direct (.inl eq),valid.1⟩ valid.2.1 valid.2.2⟩
      throw "different byte conversion of a window coordinate"
    | _,_,_,_ => throw "missing packed window coordinates"

/-- An explicit address of a reference selects its referent. -/
def parentAccess (e : Surface.Expr) : Frame.Lifetime.Access :=
  if (addressWindow? e).isSome then .loan else .field

def Addressed (p : Frame.Order.Program) (e : Surface.Expr) (name : String) (slot : Nat) (path : Core.PlacePath) :=
  ∃ root fields owner, name.splitOn "." = root::fields ∧ Capture.operand p.script root = .ok (.reg owner) ∧
    FieldLoan.locate p owner fields (parentAccess e) = .ok (slot,path)

def locate (p : Frame.Order.Program) (e : Surface.Expr) (name : String) :
    Result {loc : Nat × Core.PlacePath // Addressed p e name loc.1 loc.2} :=
  match ns : name.splitOn "." with
  | [] => .error "missing grant parent"
  | base::fields => match got : Capture.operand p.script base with
    | .ok (.reg root) => match sel : FieldLoan.locate p root fields (parentAccess e) with
      | .ok loc => .ok ⟨loc,base,fields,root,ns,got,sel⟩
      | .error e => .error e
    | _ => .error s!"missing grant place '{base}'"

structure Octets where
  slot : Nat
  path : Core.PlacePath
  ty : Ty

/-- Resolve the storage beneath one or more layout selectors. -/
def octetsAt? (p : Frame.Order.Program) (site : LayoutSite) (root : Ty)
    (fields : List String) : Option (List String × Ty) := do
  let mut ty := root
  for (key,i) in fields.zipIdx do
    if Surface.Frame.Callables.octetSequence ty then return (fields.take i,ty)
    let (_,next) ← (FieldProjection.resolve p.graph.records site ty [key]).toOption
    ty := next
  none

def rawSequence? (p : Frame.Order.Program) (scope : PlaceScope) (expr : Surface.Expr) : Option Octets := do
  let (key,fields) ← scope.path? (parent expr)
  guard !fields.isEmpty
  let .reg root ← (Capture.operand p.script key).toOption | none
  let src := (Check.slotAt (ValueInputs.bodyScope p.script.frame) root).ty
  let (fields,ty) ← octetsAt? p p.script.frame.layoutSite src fields
  let (slot,path) ← (FieldLoan.locate p root fields).toOption
  return ⟨slot,path,ty⟩

/-- An inline window names its complete byte payload. The script interns
    identical payloads at one unlinked descriptor. -/
def literal? (expr : Surface.Expr) : Option String := do
  let .name token := parent expr | none
  guard (ByteLiterals.quoted token.text)
  return token.text

def literalPlace? (script : Frame.Script) (expr : Surface.Expr) : Option String := do
  let data ← (ByteLiterals.decode (← literal? expr)).toOption
  let slot ← script.frame.slots.find? fun s =>
    s.byteLiteral.any fun b => b.linked.isNone && b.data == data
  return slot.name

/-- The prepared argument must refer to the same program-owned bytes. -/
abbrev MatchesLiteral (q : CheckedProc) (expr : Surface.Expr) (slot : Nat) (path : Core.PlacePath) :=
  ∀ text ∈ (literal? expr).toList, path = {} ∧
    ∃ b ∈ (q.decl.slots[slot]?.bind Slot.byteLiteral).toList,
      b.linked = none ∧ (ByteLiterals.decode text).toOption = some b.data

def lexicalPath? (p : Frame.Order.Program) (scope : PlaceScope) (expr : Surface.Expr) :=
  if let some root := literalPlace? p.script expr then some (root,[])
  else if (rawSequence? p scope expr).isSome then none
  else (scope.path? (parent expr)).map (Address.storagePath p.script)

def producer? (e : Surface.Expr) : Option (Surface.Token × List String) :=
  go [] e
where
  go (fields : List String) : Surface.Expr → Option (Surface.Token × List String)
    | .call t _ => some (t,fields)
    | .propagate _ call => go fields call
    | .field root key => go (key.text :: fields) root
    | _ => none

def byteRoot? (script : Frame.Script) (scope : PlaceScope) (expr : Surface.Expr) (x : NamedInput) :=
  let path := scope.path? (parent expr) <|> do
    let r ← x.grant?.bind Grant.producer?
    let (_,keys) ← producer? (parent expr)
    return (r.place,keys)
  (path.filter (Address.byteSelector script)).map Prod.fst

structure Receiver where
  name : String
  selectsLayout : Bool

def receiver (script : Frame.Script) (scope : PlaceScope) (expr : Surface.Expr) (x : NamedInput) : Receiver :=
  let selection := byteRoot? script scope expr x
  let address := ((addressWindow? expr).bind scope.path?).map Address.key
  ⟨(literalPlace? script expr <|> selection <|> address).getD x.actual, selection.isSome⟩

def Receiver.cutStride (r : Receiver) (q : CheckedProc) (owner full : Nat) :=
  stride q (if r.selectsLayout then full else owner)

def Receiver.lexical (r : Receiver) (p : Frame.Order.Program) (scope : PlaceScope) (expr : Surface.Expr) :=
  (lexicalPath? p scope expr).all fun path => r.name.splitOn "." == path.1 :: path.2

private def prior? (p : Frame.Order.Program) (pc : Nat) : Option Op := do
  guard (pc != 0)
  let .step op next _ ← p.read (pc-1) | none
  guard (next == pc)
  return op

private def Octets.place? (x : Octets) (p : Frame.Order.Program) (slot pc : Nat) : Option Nat := do
  if slot == x.slot && x.path.fieldsRev.isEmpty then return pc
  let .borrow v src path ← prior? p pc | none
  guard (slot == v && src == x.slot && path == x.path)
  return pc-1

private def Octets.size? (x : Octets) (p : Frame.Order.Program) (arg : Arg) (pc : Nat) : Option Nat := do
  if let .array n _ := x.ty.referent then
    guard (arg == .lit (UInt64.ofNat n))
    return pc
  let (loan,stop) := match prior? p pc with
    | some (.drop v) => (some v,pc-1)
    | _ => (none,pc)
  let .len n src ← prior? p stop | none
  guard (arg == .reg n && loan.all (· == src))
  x.place? p src (stop-1)

/-- Verify that the issued byte descriptor comes from the original
    place and spans its entire extent through any implicit loans. -/
private def inferred (p : Frame.Order.Program) (x : NamedInput) (owner : Octets) (dst : Nat) : Bool := Id.run do
  let some pos := x.opening? p.script | return false
  let some (.object (.view out base (.lit 0) count ⟨_,.toBytes⟩)) := prior? p (pos+1) | return false
  if out != dst then return false
  let (src,pc) := match prior? p pos with
    | some (.host (.shareBytes tmp root)) | some (.lend tmp root _ .octet) => if base == tmp then (root,pos-1) else (base,pos)
    | _ => (base,pos)
  let (src,pc) := match prior? p pc with
    | some (.openSlice tmp root (.lit 0) n) => if src == tmp && n == count then (root,pc-1) else (src,pc)
    | _ => (src,pc)
  let some pc := owner.place? p src pc | return false
  let some pc := owner.size? p count pc | return false
  let .ok lo := Capture.lookup p.script x.first | return false
  return lo ≤ pc && (List.range' lo (pc-lo)).all fun i => prior? p (i+1) matches some (.unpack ..)

/-- A format projection opens the full byte extent before either cut
    is evaluated. Without cuts the descriptor itself is the argument. -/
def Receiver.projected (r : Receiver) (p : Frame.Order.Program) (q : CheckedProc) (scope : PlaceScope) (expr : Surface.Expr) (x : NamedInput)
    (slot dst : Nat) (mode : Option Method) : Bool := Id.run do
  if (fullMember? expr x).isSome then return mode.isNone
  if let some owner := rawSequence? p scope expr then
    if mode.isNone then return inferred p x owner dst
    return (mode matches some (.bytes ..)) && (x.grant?.bind Grant.opened?).isSome &&
      (interval? expr x).isSome && inferred p x owner slot
  if !r.selectsLayout then return !(mode matches some (.bytes ..)) || (x.grant?.bind Grant.opened?).isSome
  if (Check.slotAt p.script.frame dst).ty != (Check.slotAt q.decl dst).ty then return false
  let start := ((x.grant?.bind Grant.producer?).map (·.last)).getD x.first
  let .ok lo := Capture.lookup p.script start | return false
  let some (.step (.len n src) next _) := p.read lo | return false
  let some (.step (.openWindow w) end_ _) := p.read next | return false
  let stop := ((x.grant?.bind Grant.bounds?).map (·.1.first)).getD x.ready
  if src != slot || next != lo+1 || w != ⟨w.dst,src,.lit 0,.reg n,none⟩ || mode != some (.window n) then
    return false
  let ready := (Capture.lookup p.script stop).toOption
  if w.dst == dst then return ready == some end_
  let some (.step (.openWindow out) done _) := p.read end_ | return false
  return end_ == next+1 && out == ⟨dst,w.dst,.lit 0,.reg n,none⟩ && ready == some done

def Suitable (inv : Invocation) := (inv.windows.map (·.position)).Nodup ∧ ∀ w ∈ inv.windows, w.position < inv.args.length

instance : Decidable (Suitable inv) := by unfold Suitable; infer_instance

/-- A byte descriptor can itself be narrowed by call preparation. An
    explicit grant, slice, span or object view already holds the interval. -/
def localCut (x : NamedInput) (mode : Option Method) : Option (Arg × Arg) :=
  if (mode matches some (.bytes ..)) && (x.grant?.bind Grant.opened?).isNone then none else mode.bind Method.bounds?

def callBounds? (x : NamedInput) (mode : Option Method) (want : Option Bounds) :=
  if (localCut x mode).isSome then none else want

def sameBounds (facts : Frame.Homes.Facts) (actual : Option (Arg × Arg)) (want : Option Bounds) :=
  actual.all fun (i,n) => want.all fun b =>
    Frame.Homes.sameWord facts i b.first.saved && Frame.Homes.sameWord facts n b.count.saved

end Vive.Compiler.Correspondence.Framed.Grants
