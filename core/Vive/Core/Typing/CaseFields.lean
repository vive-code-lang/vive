-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Environment
import Vive.Core.Typing.Records
import Vive.Core.Check.Names

/-! A variant stores its alternatives as consecutive slices of the
    flattened field list. The slices cover each field exactly once,
    including when some constructors are nullary. -/
namespace Vive.Core.Typing.Nominal
open Typing

abbrev Table := List (String × Nat)
def width (table : Table) := (table.map Prod.snd).sum
def offset (table : Table) (tag : Nat) := width (table.take tag)

def Owns (table : Table) (tag i : Nat) := ∃ arm, table[tag]? = some arm ∧
  offset table tag ≤ i ∧ i < offset table tag + arm.2

private theorem position {xs : Table} (distinct : (xs.map Prod.fst).Nodup) {i : Nat} (hit : xs[i]? = some arm) :
    xs.findIdx? (·.1 == arm.1) = some i := by
  induction xs generalizing i with
  | nil => simp at hit
  | cons a rest ih =>
    cases i with
    | zero => cases hit; simp [List.findIdx?_cons]
    | succ j =>
      change rest[j]? = some arm at hit
      obtain ⟨fresh,other⟩ := List.nodup_cons.mp distinct
      have neq : a.1 ≠ arm.1 := fun eq => fresh (eq ▸ List.mem_map_of_mem (List.mem_of_getElem? hit))
      simp [List.findIdx?_cons,neq,ih other hit]

/-- Resolving a name in a well-formed table finds its declared ordinal. -/
theorem ordinal (nom : Nominal rs r) {i : Nat} (hit : r.cases[i]? = some arm) :
    r.cases.findIdx? (·.1 == arm.1) = some i := by
  rcases nom.2.2.1 with empty|valid
  · simp [List.isEmpty_iff.mp empty] at hit
  exact position valid.1 hit

private theorem next {table : Table} {tag : Nat} (hit : table[tag]? = some arm) :
    offset table (tag+1) = offset table tag + arm.2 := by
  induction table generalizing tag with
  | nil => simp at hit
  | cons x xs ih =>
    cases tag with
    | zero => cases hit; simp [offset,width]
    | succ tag =>
      change x.2 + offset xs (tag+1) = x.2 + offset xs tag + arm.2
      rw [ih hit,Nat.add_assoc]

private theorem order (table : Table) (a b : Nat) (ab : a ≤ b) : offset table a ≤ offset table b := by
  induction b with
  | zero => simp only [Nat.le_zero] at ab; simp [ab]
  | succ b ih =>
    by_cases eq : a = b+1
    · simp [eq]
    have prev := ih (by omega)
    cases hit : table[b]? with
    | none => simpa [offset,width,List.take_succ,hit] using prev
    | some _ => rw [next hit]; omega

theorem Owns.unique (left : Owns table a i) (right : Owns table b i) : a = b := by
  obtain ⟨_,h₁,lo,hi⟩ := left
  obtain ⟨_,h₂,low,high⟩ := right
  rw [←next h₁] at hi
  rw [←next h₂] at high
  by_cases lt : a < b
  · have := order table (a+1) b lt
    omega
  by_cases gt : b < a
  · have := order table (b+1) a gt
    omega
  omega

private theorem cover (table : Table) (i : Nat) (bound : i < width table) : ∃ tag, Owns table tag i := by
  induction table generalizing i with
  | nil => simp [width] at bound
  | cons x xs ih =>
    by_cases first : i < x.2
    · exact ⟨0,x,rfl,by simp [offset,width],by simpa [offset,width] using first⟩
    change i < x.2 + width xs at bound
    obtain ⟨tag,arm,hit,lo,hi⟩ := ih (i-x.2) (by omega)
    have pos : offset (x::xs) (tag+1) = x.2 + offset xs tag := rfl
    refine ⟨tag+1,arm,hit,?_,?_⟩ <;> rw [pos] <;> omega

private theorem size (nom : Nominal rs r) (variant_ : r.cases ≠ []) : width r.cases = r.fields.length :=
  (nom.2.2.1.resolve_left (by simpa using variant_)).2

private theorem limits (nom : Nominal rs r) {tag : Nat} (hit : r.cases[tag]? = some arm) :
    offset r.cases tag + arm.2 ≤ r.fields.length := by
  obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp hit
  have enough := order r.cases (tag+1) r.cases.length bound
  rw [next hit,show offset r.cases r.cases.length = width r.cases by simp [offset]] at enough
  rw [size nom (by intro empty; simp [empty] at hit)] at enough
  exact enough

theorem partition (nom : Nominal rs r) (variant_ : r.cases ≠ []) (i : Nat) :
    i < r.fields.length ↔ ∃ tag, Owns r.cases tag i ∧ ∀ other, Owns r.cases other i → other = tag := by
  constructor
  · rw [←size nom variant_]
    intro hi
    obtain ⟨tag,hit⟩ := cover r.cases i hi
    exact ⟨tag,hit,fun _ other => other.unique hit⟩
  rintro ⟨_,⟨_,hit,_,bound⟩,_⟩
  exact Nat.lt_of_lt_of_le bound (limits nom hit)

/-- The count used by the resolved `inject` and `case.of` operands
    is exactly the arity recorded in the corresponding declaration. -/
theorem payload (nom : Nominal rs r) {tag : Nat} (hit : r.cases[tag]? = some arm) :
    (r.caseFields ts tag).length = arm.2 := by
  have enough := limits nom hit
  have sent : r.cases[tag]! = arm := by simp [getElem!_def,hit]
  simp only [Record.caseFields,sent,List.length_zipIdx,List.length_take,List.length_drop,
    Record.fieldsAt,List.length_map]
  change min arm.2 (r.fields.length - offset r.cases tag) = arm.2
  omega

theorem payload_index {r : Record} {tag : Nat} (hit : r.cases[tag]? = some arm) (i : Nat) :
    (r.caseFields ts tag)[i]? = if i < arm.2 then
      ((r.fieldsAt ts)[offset r.cases tag + i]?).map (fun f => (f,offset r.cases tag + i)) else none := by
  have sent : r.cases[tag]! = arm := by simp [getElem!_def,hit]
  simp only [Record.caseFields,sent,List.getElem?_zipIdx,List.getElem?_take,List.getElem?_drop]
  split <;> rfl

end Vive.Core.Typing.Nominal

namespace Vive.Core.Typing

theorem Env.payload_arity (nom : ∀ r ∈ g.records, Nominal g.records r)
    (validated : Env.payload g t tag opening borrowed = some types) :
    ∃ n args r arm, t.referent = .named n args ∧ g.record n = some r ∧
      r.cases[tag]? = some arm ∧ types.length = arm.2 := by
  unfold payload at validated
  obtain ⟨_,_,validated⟩ := Option.bind_eq_some.mp validated
  dsimp only at validated
  split at validated <;> try contradiction
  rename_i n args form
  obtain ⟨r,record_,validated⟩ := Option.bind_eq_some.mp validated
  obtain ⟨_,bound_,validated⟩ := Option.bind_eq_some.mp validated
  simp [guard] at bound_
  have inside : tag < r.cases.length := bound_.1
  have hit := List.getElem?_eq_getElem inside
  cases validated
  refine ⟨n,args,r,_,form,record_,hit,?_⟩
  rw [List.length_map]
  exact (nom r (findDecl?_member record_).1).payload hit

end Vive.Core.Typing
