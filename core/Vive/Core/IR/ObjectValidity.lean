-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.StoredTypes
import Vive.Analysis.NameIndex

namespace Vive.Core.ObjectShape

/-- Every representation of a field decodes. Padding is independent of this property. -/
def allBitsValid (rs : List Record) (t : Ty) : Result Bool := do
  return (← ofType rs t).plain

/-- Object constraints observe represented parameters in first-occurrence order. -/
abbrev parametersOf (rs : List Record) (t : Ty) :=
  (ofType rs t).toOption.map parameters

/-- Summarize fields in declaration order. The accumulator also describes
    the result of reading any suffix of the product. -/
private structure Fold (α : Type) where
  read : ObjectShape → α
  initial : α
  push : α → α → α
  rest : α → List ObjectShape → α
  scalar : α → Ty → α
  atom : ∀ s t, t.isScalar → scalar s t = push s (read (.scalar t))
  array : ∀ n elem, read (.array n elem) = read elem
  product : ∀ a fs, read (.product a fs) = rest initial fs
  cons : ∀ s f fs, rest s (f :: fs) = rest (push s (read f)) fs

private def validity : Fold Bool where
  read := plain
  initial := true
  push := (· && ·)
  rest seen fields := seen && fields.all plain
  scalar seen t := seen && inline bytePlain (.scalar t)
  atom _ _ _ := by simp [plain,inline]
  array _ _ := by simp [plain]
  product _ _ := by simp [plain]
  cons _ _ _ := by simp [Bool.and_assoc]

private def names : Fold (List String) where
  read := parameters
  initial := []
  push seen more := more.reverseAux seen
  rest seen fs := (seen.reverseAux (fs.flatMap parameters)).eraseDups
  scalar seen _ := seen
  atom _ t h := by cases t <;> first | contradiction | simp [parameters]
  array _ _ := by simp [parameters]
  product _ _ := by simp [parameters]
  cons _ _ _ := by simp [List.reverse_append, List.append_assoc]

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
    f.query rs (.array n elem) = f.query rs elem := by
  unfold Fold.query
  rw [ofType.eq_def]
  simp only [Ty.isScalar, Bool.false_eq_true, ↓reduceIte, pure_bind]
  cases ofType rs elem <;> simp [pure,bind,Except.bind,Except.pure,f.array]

private theorem recordValue (f : Fold α) (found : rs.find? (·.name == name) = some (r : Record))
    (ok : r.isCProduct) :
    f.query rs (.named name args) = f.fields rs f.initial (r.fieldsAt args) := by
  unfold Fold.query
  rw [ofType.eq_def]
  simp only [Ty.isScalar, Bool.false_eq_true, ↓reduceIte, pure_bind, found, ok, Fold.fields,
    Function.comp_def]
  cases (r.fieldsAt args).mapM (fun x => ofType rs x.ty) <;>
    simp [pure,bind,Except.bind,Except.pure,f.product]

private abbrev Answer (query : Result α) := {v : Result α // v = query}
private abbrev Memo (f : Fold α) (rs : List Record) :=
  Std.DHashMap Ty (fun key => Answer (f.query rs key))

private abbrev Directory (rs : List Record) :=
  {get : String → Option Record // ∀ n, get n = rs.find? (·.name == n)}

@[noinline] private def directory (rs : List Record) : Thunk (Directory rs) :=
  Thunk.mk fun _ => ⟨(Analysis.NameIndex.first Record.name rs).get, fun _ => rfl⟩

/-- A flat record needs one lookup. Build the name index on the first nested product. -/
private def locate (rs : List Record) (dir : Thunk (Directory rs)) (nested : Bool) : Directory rs :=
  if nested then dir.get else ⟨findDecl? rs Record.name, findDecl?_eq rs Record.name⟩

private instance (q : Result α) : Inhabited (Answer q) := ⟨⟨q,rfl⟩⟩

mutual

/-- A restricted field still requires checking every remaining layout. -/
private partial def visitFields (f : Fold α) (rs : List Record) (dir : Thunk (Directory rs)) (seen : α) :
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
private partial def visit (f : Fold α) (rs : List Record) (dir : Thunk (Directory rs))
    (nested : Bool) (t : Ty) (table : Memo f rs) :
    Answer (f.query rs t) × Memo f rs :=
  match t with
  | .array n elem =>
    let (v,table) := visit f rs dir nested elem table
    (⟨v.val,v.property.trans (arrayValue f rs n elem).symm⟩,table)
  | .named name args =>
    let key := Ty.named name args
    match (if nested then table.get? key else none) with
    | some val => (val,table)
    | none =>
      let read := locate rs dir nested
      match found : read.val name with
      | none => (⟨f.query rs key,rfl⟩,table)
      | some r =>
        if ok : r.isCProduct then
          let (v,table) := visitFields f rs dir f.initial (r.fieldsAt args) table
          let out := ⟨v.val, v.property.trans (recordValue f ((read.property name).symm.trans found) ok).symm⟩
          (out,if nested then table.insert key out else table)
        else (⟨f.query rs key,rfl⟩,table)
  | leaf => (⟨f.query rs leaf,rfl⟩,table)

end

@[inline] private def solved (f : Fold α) (rs : List Record) (t : Ty)
    (dir : Option (Thunk (Directory rs)) := none) : Answer (f.query rs t) :=
  if ok : t.isScalar then ⟨.ok (f.read (.scalar t)),(scalarValue f rs ok).symm⟩
  else (visit f rs (dir.getD (directory rs)) false t {}).1

private def cached (rs : List Record) (t : Ty) := (solved validity rs t).val
private def cachedNames (rs : List Record) (t : Ty) := (solved names rs t).val.toOption

@[csimp] private theorem allBitsValid_eq : allBitsValid = cached := by
  funext rs t
  exact (solved validity rs t).property.symm

private theorem solved_names (rs : List Record) (t : Ty) (dir : Option (Thunk (Directory rs))) :
    (solved names rs t dir).val.toOption = parametersOf rs t := by
  simp only [(solved names rs t dir).property, Fold.query, parametersOf]
  cases ofType rs t <;> rfl

@[csimp] private theorem parametersOf_eq : parametersOf = cachedNames :=
  funext fun rs => funext fun t => (solved_names rs t _).symm

/-- All object constraints in a scope can share the same lazy declaration index. -/
def parameterQuery (rs : List Record) : {get : Ty → Option (List String) // get = parametersOf rs} :=
  let dir := some (directory rs)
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
  private names : Thunk (Directory rs)
  private seen : Memo validity rs

def Admissions.start (rs : List Record) : Admissions rs := ⟨directory rs, {}⟩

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

/-- Hosts can access a resident directly only with a valid, unrestricted C shape. -/
def plainElement (rs : List Record) (t : Ty) : Bool :=
  (allBitsValid rs t).toOption.getD false

theorem plainElement_iff : plainElement rs t ↔ ∃ s, ofType rs t = .ok s ∧ s.plain := by
  unfold plainElement allBitsValid
  cases ofType rs t <;> simp [Except.toOption,pure,bind,Except.bind,Except.pure]

end Vive.Core.ObjectShape
