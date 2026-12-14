-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.RecordIndex
import Vive.Core.IR.StoredTypes
import Vive.Core.TypeGrowth.Variables

/-! Compute properties of C objects without constructing the expanded field
    tree. Each compiled query uses the same fold and keeps its structural
    definition for proofs. -/
namespace Vive.Core.ObjectShape

theorem ofType_lookup (same : findDecl? rs Record.name = findDecl? ts Record.name) :
    ofType rs = ofType ts := by
  delta ofType
  simp only [← findDecl?_eq,same]

/-- Every representation of a field decodes. Padding is independent of this property. -/
def allBitsValid (rs : List Record) (t : Ty) : Result Bool := do
  return (← ofType rs t).plain

/-- Object constraints observe represented parameters in first-occurrence order. -/
abbrev parametersOf (rs : List Record) (t : Ty) :=
  (ofType rs t).toOption.map parameters

/-- Compute the represented layout, including the offsets of the immediate fields. -/
abbrev layoutOf (rs : List Record) (t : Ty) := (ofType rs t).map layout

theorem layoutOf_ok : layoutOf rs t = .ok l ↔ ∃ shape, ofType rs t = .ok shape ∧ shape.layout = l := by
  unfold layoutOf
  cases ofType rs t <;> simp [Except.map]

/-- The Boolean records whether all fields are unrestricted and there is no padding. -/
abbrev byteLayoutOf (rs : List Record) (t : Ty) : Result (Layout × Bool) := do
  let shape ← ofType rs t
  return (shape.layout,shape.bytePlain)

/-- Summarize fields in declaration order. The accumulator also describes
    the result of reading any suffix of the product. -/
private structure Fold (α : Type) where
  read : ObjectShape → α
  initial : Nat → α
  wrap : Nat → α → α := fun _ item => item
  push : α → α → α
  rest : α → List ObjectShape → α
  scalar : α → Ty → α
  atom : ∀ s t, t.isScalar → scalar s t = push s (read (.scalar t))
  array : ∀ n elem, read (.array n elem) = wrap n (read elem)
  product : ∀ a fs, read (.product a fs) = rest (initial a) fs
  cons : ∀ s f fs, rest s (f :: fs) = rest (push s (read f)) fs

private def validity : Fold Bool where
  read := plain
  initial _ := true
  push := (· && ·)
  rest seen fields := seen && fields.all plain
  scalar seen t := seen && inline bytePlain (.scalar t)
  atom _ _ _ := by simp [plain,inline]
  array _ _ := by simp [plain]
  product _ _ := by simp [plain]
  cons _ _ _ := by simp [Bool.and_assoc]

private def names : Fold (List String) where
  read := parameters
  initial _ := []
  push seen more := more.reverseAux seen
  rest seen fs := (seen.reverseAux (fs.flatMap parameters)).eraseDups
  scalar seen _ := seen
  atom _ t h := by cases t <;> first | contradiction | simp [parameters]
  array _ _ := by simp [parameters]
  product _ _ := by simp [parameters]
  cons _ _ _ := by simp [List.reverse_append, List.append_assoc]

private def geometry : Fold Layout where
  read := layout
  initial a := {size := 0, alignment := a}
  wrap := Layout.array
  push := Layout.place
  rest seen fields := (fields.foldl (fun l field => l.place field.layout) seen).finish
  scalar seen t := seen.place (inline layout (.scalar t))
  atom _ _ _ := rfl
  array _ _ := by simp [layout]
  product _ _ := by simp [layout,Layout.product]
  cons _ _ _ := rfl

/-- Byte windows cannot expose padding, including padding within a field.
    Track the sum of field sizes until the product layout is complete. -/
private structure ByteLayout where
  layout : Layout
  plain : Bool
  used : Nat := 0

private def ByteLayout.add (s : ByteLayout) (item : Layout) (plain : Bool) : ByteLayout :=
  ⟨s.layout.place item,s.plain && plain,s.used + item.size⟩

private def byteGeometry : Fold ByteLayout where
  read item := ⟨item.layout,item.bytePlain,0⟩
  initial a := ⟨geometry.initial a,true,0⟩
  wrap n item := ⟨Layout.array n item.layout,item.plain,0⟩
  push s item := s.add item.layout item.plain
  rest seen fields :=
    let l := geometry.rest seen.layout fields
    let used := seen.used + (fields.map (·.layout.size)).sum
    ⟨l,seen.plain && fields.all bytePlain && used == l.size,0⟩
  scalar s t := s.add (inline layout (.scalar t)) (inline bytePlain (.scalar t))
  atom _ _ _ := rfl
  array _ _ := by simp [layout,bytePlain]
  product a fs := by
    have := geometry.product a fs
    change (ObjectShape.product a fs).layout = _ at this
    simp [bytePlain,this]
  cons _ _ _ := by simp [ByteLayout.add,geometry,Bool.and_assoc,Nat.add_assoc]

private def Fold.query (f : Fold α) (rs : List Record) (t : Ty) : Result α := do
  return f.read (← ofType rs t)

private def Fold.fields (f : Fold α) (rs : List Record) (seen : α) (fs : List Field) : Result α := do
  return f.rest seen (← fs.mapM (ofType rs ∘ Field.ty))

private theorem scalarValue (f : Fold α) (rs : List Record) (ok : (t : Ty).isScalar) :
    f.query rs t = .ok (f.read (.scalar t)) := by
  unfold Fold.query
  rw [ofType.eq_def]
  simp [ok,bind,pure,Except.bind,Except.pure]

private theorem fieldValue (f : Fold α) (rs : List Record) (seen : α) (x : Field) (fs : List Field) :
    f.fields rs seen (x::fs) = (do
      let head ← f.query rs x.ty
      f.fields rs (f.push seen head) fs) := by
  simp only [Fold.fields, Fold.query, List.mapM_cons, Function.comp_apply]
  cases ofType rs x.ty <;> cases fs.mapM (ofType rs ∘ Field.ty) <;>
    simp [pure,bind,Except.bind,Except.pure,f.cons]

private theorem arrayValue (f : Fold α) (rs : List Record) (n : Nat) (elem : Ty) :
    f.query rs (.array n elem) = (f.query rs elem).map (f.wrap n) := by
  unfold Fold.query
  rw [ofType.eq_def]
  simp only [Ty.isScalar, Bool.false_eq_true, ↓reduceIte, pure_bind]
  cases ofType rs elem <;> simp [pure,bind,Except.bind,Except.pure,Except.map,f.array]

private theorem recordValue (f : Fold α) (found : rs.find? (·.name == name) = some (r : Record))
    (ok : r.isCProduct) :
    f.query rs (.named name args) = f.fields rs (f.initial (r.alignment.getD 1)) (r.fieldsAt args) := by
  unfold Fold.query
  rw [ofType.eq_def]
  simp only [Ty.isScalar, Bool.false_eq_true, ↓reduceIte, pure_bind, found, ok, Fold.fields,
    Function.comp_def]
  cases (r.fieldsAt args).mapM (fun x => ofType rs x.ty) <;>
    simp [pure,bind,Except.bind,Except.pure,f.product]

private abbrev Answer (query : Result α) := {v : Result α // v = query}
private abbrev Memo (f : Fold α) (rs : List Record) :=
  Std.DHashMap Ty (fun key => Answer (f.query rs key))

/-- A flat record needs one lookup. Build the name index on the first nested product. -/
private def locate (rs : List Record) (dir : Thunk (RecordIndex rs)) (nested : Bool) : RecordIndex rs :=
  if nested then dir.get else .direct rs

private instance (q : Result α) : Inhabited (Answer q) := ⟨⟨q,rfl⟩⟩

mutual

/-- A restricted field still requires checking every remaining layout. -/
private partial def visitFields (f : Fold α) (rs : List Record) (dir : Thunk (RecordIndex rs)) (seen : α) :
    (fs : List Field) → Memo f rs → Answer (f.fields rs seen fs) × Memo f rs
  | [], table => (⟨.ok (f.rest seen []),rfl⟩,table)
  | x::fs, table =>
    if ok : x.ty.isScalar then
      have next : f.fields rs seen (x::fs) = f.fields rs (f.scalar seen x.ty) fs := by
        rw [fieldValue,scalarValue f rs ok,f.atom _ _ ok]; rfl
      next.symm ▸ visitFields f rs dir (f.scalar seen x.ty) fs table
    else
      let (a,table) := visit f rs dir true x.ty table
      match got : a.val with
      | .error msg => (⟨.error msg,by rw [fieldValue,←a.property,got]; rfl⟩,table)
      | .ok head =>
        have next : f.fields rs seen (x::fs) = f.fields rs (f.push seen head) fs := by
          rw [fieldValue,←a.property,got]; rfl
        next.symm ▸ visitFields f rs dir (f.push seen head) fs table

/-- Repeated fields share one answer per specialization. The root is queried
    once and need not enter the cache. -/
private partial def visit (f : Fold α) (rs : List Record) (dir : Thunk (RecordIndex rs))
    (nested : Bool) (t : Ty) (table : Memo f rs) :
    Answer (f.query rs t) × Memo f rs :=
  match t with
  | .array n elem =>
    let (v,table) := visit f rs dir nested elem table
    (⟨v.val.map (f.wrap n),by rw [arrayValue,v.property]⟩,table)
  | .named name args =>
    let key := Ty.named name args
    match (if nested then table.get? key else none) with
    | some val => (val,table)
    | none =>
      let save := fun (out : Answer (f.query rs key)) (memo : Memo f rs) =>
        (out,if nested then memo.insert key out else memo)
      let read := locate rs dir nested
      match found : read.val name with
      | none => save ⟨f.query rs key,rfl⟩ table
      | some r =>
        if ok : r.isCProduct then
          let (v,table) := visitFields f rs dir (f.initial (r.alignment.getD 1)) (r.fieldsAt args) table
          save ⟨v.val, v.property.trans (recordValue f ((read.property name).symm.trans found) ok).symm⟩ table
        else
          let message := productError name r.reprC
          have denied : f.query rs key = .error message := by
            unfold Fold.query
            rw [ofType.eq_def]
            simp only [key,Ty.isScalar,Bool.false_eq_true,↓reduceIte,pure_bind,(read.property name).symm.trans found,ok]
            rfl
          save ⟨.error message,denied.symm⟩ table
  | leaf => (⟨f.query rs leaf,rfl⟩,table)

end

@[inline] private def solved (f : Fold α) (rs : List Record) (t : Ty)
    (dir : Option (Thunk (RecordIndex rs)) := none) : Answer (f.query rs t) :=
  if ok : t.isScalar then ⟨.ok (f.read (.scalar t)),(scalarValue f rs ok).symm⟩
  else (visit f rs (dir.getD (RecordIndex.prepare rs)) false t {}).1

private def cached (rs : List Record) (t : Ty) := (solved validity rs t).val
private def cachedNames (rs : List Record) (t : Ty) := (solved names rs t).val.toOption
private def cachedLayout (rs : List Record) (t : Ty) := (solved geometry rs t).val
private def cachedBytes (rs : List Record) (t : Ty) : Result (Layout × Bool) :=
  (solved byteGeometry rs t).val.map fun x => (x.layout,x.plain)

private theorem geometry_eq (rs : List Record) (t : Ty) : geometry.query rs t = layoutOf rs t := by
  unfold layoutOf Fold.query
  cases ofType rs t <;> rfl

@[csimp] private theorem layoutOf_eq : layoutOf = cachedLayout :=
  funext fun rs => funext fun t => ((solved geometry rs t).property.trans (geometry_eq rs t)).symm

@[inline] private def queries (f : Fold α) (rs : List Record) (objects : List Ty)
    (query : Ty → Result α) (eq : ∀ t, f.query rs t = query t) : {get // get = query} :=
  if objects matches _ :: _ :: _ then
    let dir := RecordIndex.prepare rs
    let table := objects.foldl (fun seen t => (visit f rs dir true t seen).2) {}
    let get := fun t => (visit f rs dir true t table).1
    ⟨fun t => (get t).val, funext fun t => (get t).property.trans (eq t)⟩
  else ⟨_,rfl⟩

/-- Declarations list both a product and its dependencies. Share their layouts. -/
def layoutQuery (rs : List Record) (objects : List Ty) :=
  queries geometry rs objects (layoutOf rs) (geometry_eq rs)

@[csimp] private theorem byteLayoutOf_eq : byteLayoutOf = cachedBytes := by
  funext rs t
  rw [cachedBytes, (solved byteGeometry rs t).property]
  unfold byteLayoutOf Fold.query
  cases ofType rs t <;> rfl

@[csimp] private theorem allBitsValid_eq : allBitsValid = cached := by
  funext rs t
  exact (solved validity rs t).property.symm

private theorem solved_names (rs : List Record) (t : Ty) (dir : Option (Thunk (RecordIndex rs))) :
    (solved names rs t dir).val.toOption = parametersOf rs t := by
  simp only [(solved names rs t dir).property, Fold.query, parametersOf]
  cases ofType rs t <;> rfl

@[csimp] private theorem parametersOf_eq : parametersOf = cachedNames :=
  funext fun rs => funext fun t => (solved_names rs t _).symm

/-- All object constraints in a scope can share the same lazy declaration index. -/
def parameterQuery (rs : List Record) : {get : Ty → Option (List String) // get = parametersOf rs} :=
  let dir := some (RecordIndex.prepare rs)
  ⟨fun t => (solved names rs t dir).val.toOption,funext fun t => solved_names rs t dir⟩

/-- Validate an object without retaining its expanded field tree. -/
abbrev validate (rs : List Record) (t : Ty) : Result Unit := discard (ofType rs t)

private def validateOnly (rs : List Record) (t : Ty) : Result Unit := discard (allBitsValid rs t)

@[csimp] private theorem validate_eq : validate = validateOnly := by
  funext rs t
  unfold validate validateOnly allBitsValid
  cases ofType rs t <;> rfl

/-- Declarations often share whole subtrees. Keep their answers until
    all declarations and concrete field types in this scope are checked. -/
structure Admissions (rs : List Record) where
  private mk ::
  private names : Thunk (RecordIndex rs)
  private seen : Memo validity rs

def Admissions.start (index : Thunk (RecordIndex rs)) : Admissions rs := ⟨index, {}⟩

def Admissions.require (c : Admissions rs) (t : Ty) : Result (Admissions rs) :=
  let (a,seen) := visit validity rs c.names true t c.seen
  a.val.map fun _ => ⟨c.names,seen⟩

theorem Admissions.require_eq (c : Admissions rs) (t : Ty) :
    discard (c.require t) = validate rs t := by
  unfold require
  generalize visit validity rs c.names true t c.seen = got
  obtain ⟨⟨answer,eq⟩,seen⟩ := got
  subst answer
  dsimp only [validate, Fold.query]
  cases ofType rs t <;> rfl

/-- Slot checks can also ask whether all bit patterns are valid. -/
def Admissions.validator (c : Admissions rs) : {check // check = allBitsValid rs} :=
  let answer := fun t => (visit validity rs c.names true t c.seen).1
  ⟨fun t => (answer t).val, funext fun t => (answer t).property⟩

/-- Hosts can access a resident directly only with a valid, unrestricted C shape. -/
def plainElement (rs : List Record) (t : Ty) : Bool :=
  (allBitsValid rs t).toOption.getD false

/-- Reuse field checks across the resident types of a host frame. -/
def plainQuery (rs : List Record) (objects : List Ty) : {get // get = plainElement rs} :=
  let valid := queries validity rs objects (allBitsValid rs) (fun _ => rfl)
  ⟨fun t => (valid.val t).toOption.getD false, by rw [valid.property]; rfl⟩

theorem plainElement_iff : plainElement rs t ↔ ∃ s, ofType rs t = .ok s ∧ s.plain := by
  unfold plainElement allBitsValid
  cases ofType rs t <;> simp [Except.toOption,pure,bind,Except.bind,Except.pure]

/-- Generic element layouts are resolved again at each specialization. -/
def opening (records : List Record) (parent target : Ty) : Result Opening := do
  if let .view _ elem := target then
    if let .view _ item := parent then
      unless elem == item do throw s!"view.open requires a child of '{item.spelling}'"
    return ⟨← layoutOf records elem,if parent.isTypedView then .same else .fromBytes⟩
  let .view _ elem := parent | throw "opening a byte window requires a typed view source"
  let (layout,plain) ← byteLayoutOf records elem
  unless !TypeGrowth.isGround elem || plain do throw "byte projection requires unrestricted fields and no padding"
  return ⟨layout,.toBytes⟩

end Vive.Core.ObjectShape
