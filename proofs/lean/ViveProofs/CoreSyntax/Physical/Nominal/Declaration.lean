-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Nominal.Attributes
import ViveProofs.CoreSyntax.Physical.Nominal.Cases
import ViveProofs.CoreSyntax.Physical.Nominal.Product
import ViveProofs.CoreSyntax.Physical.Nominal.Vtable

/-! The three complete nominal forms produce a callback table,
    a tagged sum or a product from the resolved lexical members. -/
namespace ViveProofs.CoreSyntax.Physical.Nominal
open Vive.Core (Record Field TypeScope)
open Vive.Frontend (RecordSource)
open Vive.Source (recordMembers RecordMembers)
open Header (bind_iff)

private theorem typed {slot : String} (ann : (slot.splitOn ":")[1]? = some ty) : ¬RecordMembers.bare slot first := by
  intro id
  have valid := (Grammar.Lexical.name_iff _ _).mp (Bool.and_eq_true_iff.mp id).1
  have no : ':' ∉ slot.toList := valid.excludes
    (by unfold Grammar.Lexical.Subsequent Grammar.Lexical.Initial; decide)
  have whole : slot.splitOn ":" = [slot] := (Text.splitOn_one slot ':').mpr ⟨rfl,no⟩
  simp [whole] at ann

/-- A default completes a trailing group exactly as its explicit annotation
    would. The previous words determine whether a marker denotes a field. -/
theorem defaultGroup (prior : List String) (first : Bool) :
    RecordMembers.defaultGroup ty first (prior ++ [last]) = prior ++
      [if RecordMembers.bare last (prior.foldl (fun a n => !RecordMembers.bare n a) first)
        then last ++ ":" ++ ty else last] := by
  induction prior generalizing first with
  | nil => rfl
  | cons n ns ih =>
    simp only [List.cons_append, List.foldl_cons]
    rw [← ih]
    cases ns <;> rfl

theorem explicitGroup (prior : List String) {last : String} (ann : (last.splitOn ":")[1]? = some explicitType) :
    RecordMembers.defaultGroup ty first (prior ++ [last]) = prior ++ [last] := by
  rw [defaultGroup, if_neg (typed ann)]

/-- A shared annotation supplies each listed name in source order. The
    markers repeat in their original order and end at the typed field. -/
theorem orderedGroup (names : List String) (bare : ∀ n ∈ names, RecordMembers.bare n false)
    (first : pending.isEmpty → ∀ n ∈ names.head?, RecordMembers.bare n true)
    (ordinary : ¬RecordMembers.isMarker slot)
    (annotation : (slot.splitOn ":")[1]? = some ty) (tail : RecordMembers.expand [] [] rest = some ys) :
    RecordMembers.expand flags pending (names ++ slot :: rest) =
      some ((pending.reverse ++ names).flatMap (fun n => (n ++ ":" ++ ty) :: flags.reverse) ++ slot :: ys) := by
  induction names generalizing pending with
  | nil =>
    simp [RecordMembers.expand,typed annotation,ordinary,annotation,tail]
  | cons n ns ih =>
    have name : RecordMembers.bare n pending.isEmpty := by
      cases h : pending.isEmpty
      · exact bare n (.head _)
      · exact first h n (by simp)
    simp only [List.cons_append,RecordMembers.expand,if_pos name]
    simpa [List.append_assoc] using ih (fun x mem => bare x (.tail _ mem)) (pending := n::pending) (by simp)

inductive Layout (scope : TypeScope) (raw : RecordSource) (m : RecordMembers)
    (attrs : RecordSource.Attributes) : Record → Prop
  | variant (tagged : raw.isVariant) (cases_ : Cases scope raw m.fields arms) :
      Layout scope raw m attrs (raw.variant attrs arms)
  | product (plain : ¬raw.isVariant) (items : Fields scope raw m.productFields [] fs rs) (unique : (fs.map Field.name).Nodup) :
      Layout scope raw m attrs (raw.product m attrs fs rs)

inductive Read (scope : TypeScope) (raw : RecordSource) (out : Record) : Prop
  | interface (start : raw.fields = "vtable" :: words) (items : Interface scope raw words out)
  | data (ordinary : raw.fields.head? ≠ some "vtable") (parts : Members raw.fields m)
      (attrs : Attributes scope raw m a) (body : Layout scope raw m a out)

theorem read (scope : TypeScope) (ok : RecordSource.declaration scope.resolve raw = .ok r) : Read scope raw r := by
  unfold RecordSource.declaration at ok
  split at ok
  · exact .interface (by assumption) ((interface_iff _).mp ok)
  · rename_i no
    obtain ⟨a,attr,ok⟩ := bind_iff.mp ok
    have m := members raw.fields
    refine .data ?_ m ((attributes_iff scope m).mp attr) ?_
    · intro head
      cases e : raw.fields with
      | nil => simp [e] at head
      | cons x xs =>
        simp [e] at head
        exact no xs (by simpa [head] using e)
    · split at ok
      · obtain ⟨arms,cases_,ok⟩ := bind_iff.mp ok
        cases ok
        exact .variant (by assumption) ((cases_iff _).mp cases_)
      · simp only [pure_bind] at ok
        obtain ⟨⟨fs,rs⟩,product,ok⟩ := bind_iff.mp ok
        cases ok
        obtain ⟨items,unique⟩ := (fields_iff _).mp product
        exact .product (by assumption) items unique

theorem Read.parse (ok : Read scope raw r) : RecordSource.declaration scope.resolve raw = .ok r := by
  unfold RecordSource.declaration
  split
  · rename_i words start
    cases ok with
    | interface head items =>
      cases (List.cons.inj (start.symm.trans head)).2
      exact (interface_iff _).mpr items
    | data ordinary => simp [start] at ordinary
  · rename_i no
    cases ok with
    | interface head _ => exact (no _ head).elim
    | data _ parts attrs body =>
      simp only [members_iff.mpr parts,(attributes_iff scope parts).mpr attrs]
      cases body with
      | variant tagged h => simp [tagged,(cases_iff _).mpr h,bind,Except.bind,pure,Except.pure]
      | product plain items unique =>
        simp [plain,(fields_iff _).mpr ⟨items,unique⟩,bind,Except.bind,pure,Except.pure]

theorem declaration_iff (scope : TypeScope) : RecordSource.declaration scope.resolve raw = .ok r ↔ Read scope raw r :=
  ⟨read scope, Read.parse⟩

theorem identity (h : Read scope raw out) : out.name = raw.name ∧ out.origin = raw.origin ∧ out.isPrivate = raw.isPrivate := by
  cases h with
  | interface _ h => obtain ⟨_,_,_,_,_,rfl⟩ := h; exact ⟨rfl,rfl,rfl⟩
  | data _ _ _ body => cases body <;> exact ⟨rfl,rfl,rfl⟩

end ViveProofs.CoreSyntax.Physical.Nominal
