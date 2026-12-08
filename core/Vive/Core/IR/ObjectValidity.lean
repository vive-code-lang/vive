-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Object
import Vive.Analysis.NameIndex

namespace Vive.Core.ObjectShape

/-- Every representation of a field decodes. Padding is independent of this property. -/
def allBitsValid (rs : List Record) (t : Ty) : Result Bool := do
  return (← ofType rs t).plain

private def fieldsValid (rs : List Record) (seen : Bool) (fs : List Field) : Result Bool := do
  let rest ← fs.mapM (ofType rs ∘ Field.ty)
  return seen && rest.all plain

private theorem fieldValue (rs : List Record) (seen : Bool) (f : Field) (fs : List Field) :
    fieldsValid rs seen (f::fs) = (do
      let head ← allBitsValid rs f.ty
      fieldsValid rs (seen && head) fs) := by
  simp only [fieldsValid, allBitsValid, List.mapM_cons, Function.comp_apply]
  cases ofType rs f.ty <;> cases fs.mapM (ofType rs ∘ Field.ty) <;>
    simp [pure,bind,Except.bind,Except.pure,Bool.and_assoc]

private theorem arrayValue (rs : List Record) (n : Nat) (elem : Ty) :
    allBitsValid rs (.array n elem) = allBitsValid rs elem := by
  unfold allBitsValid
  rw [ofType.eq_def]
  simp only [Ty.isScalar, Bool.false_eq_true, ↓reduceIte, pure_bind]
  cases ofType rs elem <;> simp [pure,bind,Except.bind,Except.pure,plain]

private theorem recordValue (found : rs.find? (·.name == name) = some (r : Record))
    (ok : r.isCProduct) :
    allBitsValid rs (.named name args) = fieldsValid rs true (r.fieldsAt args) := by
  unfold allBitsValid
  rw [ofType.eq_def]
  simp only [Ty.isScalar, Bool.false_eq_true, ↓reduceIte, pure_bind, found, ok, fieldsValid,
    Function.comp_def]
  cases (r.fieldsAt args).mapM (fun f => ofType rs f.ty) <;>
    simp [pure,bind,Except.bind,Except.pure,plain]

/-- Cache decisions about concrete types without allocating their expanded object trees. -/
private abbrev Answer (query : Result Bool) := {v : Result Bool // v = query}
private abbrev Memo (rs : List Record) := Std.DHashMap Ty (fun key => Answer (allBitsValid rs key))
private abbrev Visit (rs : List Record) :=
  (t : Ty) → Memo rs → Answer (allBitsValid rs t) × Memo rs

/-- A restricted field makes the result false. Later fields still need a valid layout. -/
private def visitFields (visit : Visit rs) (seen : Bool) : (fs : List Field) → Memo rs →
    Answer (fieldsValid rs seen fs) × Memo rs
  | [], table => (⟨.ok seen,by cases seen <;> rfl⟩,table)
  | f::fs, table =>
    let (a,table) := visit f.ty table
    match got : a.val with
    | .error msg => (⟨.error msg,by rw [fieldValue,←a.property,got]; rfl⟩,table)
    | .ok head =>
      have next : fieldsValid rs seen (f::fs) = fieldsValid rs (seen && head) fs := by
        rw [fieldValue,←a.property,got]; rfl
      next.symm ▸ visitFields visit (seen && head) fs table

private abbrev Directory (rs : List Record) :=
  {get : String → Option Record // ∀ n, get n = rs.find? (·.name == n)}

/-- A flat record needs one lookup. Build the name index on the first nested product. -/
private def locate (rs : List Record) (directory : Thunk (Directory rs)) (nested : Bool) : Directory rs :=
  if nested then directory.get else ⟨findDecl? rs Record.name, findDecl?_eq rs Record.name⟩

private instance (q : Result Bool) : Inhabited (Answer q) := ⟨⟨q,rfl⟩⟩

/-- Repeated fields share one answer per specialization. The root is queried
    once and need not enter the cache. Array length has no effect on validity. -/
private partial def visit (rs : List Record) (directory : Thunk (Directory rs)) (nested : Bool)
    (t : Ty) (table : Memo rs) :
    Answer (allBitsValid rs t) × Memo rs :=
  match t with
  | .array n elem =>
    let (v,table) := visit rs directory nested elem table
    (⟨v.val,v.property.trans (arrayValue rs n elem).symm⟩,table)
  | .named name args =>
    let key := Ty.named name args
    match (if nested then table.get? key else none) with
    | some val => (val,table)
    | none =>
      let read := locate rs directory nested
      match found : read.val name with
      | none => (⟨allBitsValid rs key,rfl⟩,table)
      | some r =>
        if ok : r.isCProduct then
          let (v,table) := visitFields (visit rs directory (nested := true)) true (r.fieldsAt args) table
          let out := ⟨v.val, v.property.trans (recordValue ((read.property name).symm.trans found) ok).symm⟩
          (out,if nested then table.insert key out else table)
        else (⟨allBitsValid rs key,rfl⟩,table)
  | leaf => (⟨allBitsValid rs leaf,rfl⟩,table)

private def solved (rs : List Record) (t : Ty) : Answer (allBitsValid rs t) :=
  if t.isScalar then ⟨allBitsValid rs t,rfl⟩ else
    let directory := Thunk.mk fun _ => (⟨(Analysis.NameIndex.first Record.name rs).get, fun _ => rfl⟩ : Directory rs)
    (visit rs directory (nested := false) t {}).1

private def cached (rs : List Record) (t : Ty) := (solved rs t).val

@[csimp] private theorem allBitsValid_eq : allBitsValid = cached := by
  funext rs t
  exact (solved rs t).property.symm

/-- Hosts can access a resident directly only with a valid, unrestricted C shape. -/
def plainElement (rs : List Record) (t : Ty) : Bool :=
  (allBitsValid rs t).toOption.getD false

theorem plainElement_iff : plainElement rs t ↔ ∃ s, ofType rs t = .ok s ∧ s.plain := by
  unfold plainElement allBitsValid
  cases ofType rs t <;> simp [Except.toOption,pure,bind,Except.bind,Except.pure]

end Vive.Core.ObjectShape
