-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Literals.Symbols
import ViveProofs.CoreSyntax.Layouts.Order
import ViveProofs.CoreSyntax.Physical.Nominal.Attributes
import ViveProofs.CoreSyntax.Physical.Nominal.Cases
import ViveProofs.CoreSyntax.Physical.Nominal.Product
import ViveProofs.CoreSyntax.Physical.Nominal.Vtable

/-! The three complete nominal forms produce a callback table,
    a tagged sum or a product from the resolved lexical members. -/
namespace ViveProofs.CoreSyntax.Physical.Nominal
open Vive.Core (Record Field TypeScope)
open Vive.Frontend (RecordSource)
open Vive.Source (recordMembers RecordMembers memberName)
open Header (bind_iff)

private theorem typed {slot : String} (ann : (slot.splitOn ":")[1]? = some ty) : ¬RecordMembers.bare slot first := by
  intro id
  have valid := (Grammar.Lexical.name_iff _ _).mp (Bool.and_eq_true_iff.mp id).1
  have no := Grammar.Lexical.member_no_colon valid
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
      some ((pending.reverse ++ names).flatMap (fun n => (memberName n ++ ":" ++ ty) :: flags.reverse) ++ slot :: ys) := by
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

/-- A selected group removes exactly its parenthesized names from the
    storage list. The explicit selectors keep their source order. -/
private theorem scanKeys (names : List String)
    (valid : ∀ n ∈ names, Vive.Identifier.valid (memberName n) true)
    (notEnd : ∀ n ∈ names, n ≠ ")") :
    RecordMembers.collectSelections (names ++ ")" :: ty :: rest) (some (child,prior)) =
      RecordMembers.collectSelections (")" :: ty :: rest) (some (child,names.reverse ++ prior)) := by
  induction names generalizing prior with
  | nil => rfl
  | cons n names ih =>
    have key := valid n (.head _)
    have keep := notEnd n (.head _)
    simp [RecordMembers.collectSelections, guard, key, keep, List.append_assoc,
      ih (fun x h => valid x (.tail _ h)) (fun x h => notEnd x (.tail _ h))]

theorem selectedGroup (names : List String) (present : names ≠ [])
    (valid : ∀ n ∈ names, Vive.Identifier.valid (memberName n) true)
    (annotated : ty.startsWith ":" = true)
    (tail : RecordMembers.collectSelections rest none = some (storage, selections)) :
    RecordMembers.selections (child :: "(" :: names ++ ")" :: ty :: rest) =
      ((memberName child ++ ty) :: storage, names.map (memberName ·,memberName child) ++ selections) := by
  have notEnd (n : String) (h : n ∈ names) : n ≠ ")" := by
    intro eq; subst n
    have no : Vive.Identifier.valid (memberName ")") true = false := by decide
    simpa [no] using valid ")" h
  simp [RecordMembers.selections,RecordMembers.collectSelections,guard,scanKeys names valid notEnd,tail,annotated,present]

theorem selectedAll (annotated : ty.startsWith ":" = true)
    (tail : RecordMembers.collectSelections rest none = some (storage, selections)) :
    RecordMembers.selections (child :: "(" :: "*" :: ")" :: ty :: rest) =
      ((memberName child ++ ty) :: storage, ("*",memberName child) :: selections) := by
  have star : memberName "*" = "*" := by decide
  simp [RecordMembers.selections,RecordMembers.collectSelections,guard,tail,annotated,star]

theorem sameStorage (a b : RecordMembers)
    (same : (RecordMembers.selections a.fields).1 = (RecordMembers.selections b.fields).1) :
    a.productFields = b.productFields := by
  simp only [RecordMembers.productFields,same]

def Child (records : List Record) (parent : Record) (part : String) (value : Record) :=
  ∃ child ∈ parent.fields, child.name = part ∧ ∃ ty args, child.ty = .named ty args ∧
    value ∈ records ∧ value.name = ty ∧ value.cases = []

def Declared (records : List Record) (parent : Record) (key : String × String) :=
  ∃ value, Child records parent key.2 value ∧ ∃ field ∈ value.fields, field.name = key.1

theorem selectedChild (products : RecordSource.ProductIndex records)
    (ok : RecordSource.selectedProduct products parent part = .ok value) :
    Child records parent part value := by
  unfold RecordSource.selectedProduct at ok
  split at ok
  · rename_i field hit
    split at ok
    · rename_i ty args typed
      split at ok
      · rename_i result has
        split at ok
        · rename_i empty
          cases Except.ok.inj ok
          exact ⟨field,List.mem_of_find?_eq_some hit,by simpa using List.find?_some hit,
            ty,args,typed,result.property.1,result.property.2,List.isEmpty_iff.mp empty⟩
        · cases ok
      · cases ok
    · cases ok
  · cases ok

/-- Each wildcard contributes the stored field names of its direct child, in order. -/
def StoredNames (records : List Record) (parent : Record) (key : String × String) (names : List String) :=
  ∃ value, Child records parent key.2 value ∧ names = value.fields.map Field.name

theorem checkedMembers (products : RecordSource.ProductIndex records)
    (ok : RecordSource.checkSelectors raw parent products = .ok ()) :
    let (all,named) := (recordMembers raw.fields).selectors.partition (·.1 == "*")
    ∃ children, Layouts.Segments (StoredNames records parent) all children ∧
      (parent.fields.map Field.name ++ named.map Prod.fst ++ children).Nodup ∧
      ∀ key ∈ named, Declared records parent key := by
  unfold RecordSource.checkSelectors at ok
  generalize (recordMembers raw.fields).selectors.partition (·.1 == "*") = parts at ok ⊢
  obtain ⟨all,named⟩ := parts
  dsimp only at ok
  rw [bind_iff] at ok
  obtain ⟨children,walk,ok⟩ := ok
  rw [bind_iff] at ok
  obtain ⟨_,names,ok⟩ := ok
  rw [bind_iff] at ok
  obtain ⟨_,known,_⟩ := ok
  refine ⟨children,?_,Vive.Identifier.distinct_iff.mp names,?_⟩
  · clear names
    induction all generalizing children with
    | nil => cases walk; exact ⟨[],.nil,rfl⟩
    | cons x xs ih =>
      obtain ⟨_,part⟩ := x
      simp only [List.flatMapM_cons,bind_iff,pure,Except.pure,Except.ok.injEq] at walk
      obtain ⟨_,⟨value,read,rfl⟩,_,rest,rfl⟩ := walk
      obtain ⟨_,tail,rfl⟩ := ih _ rest
      exact ⟨_,.cons ⟨value,selectedChild products read,rfl⟩ tail,rfl⟩
  · clear names
    induction named with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨name,part⟩ := x
      rw [List.forIn_cons] at known
      obtain ⟨_,step,more⟩ := bind_iff.mp known
      obtain ⟨value,read,step⟩ := bind_iff.mp step
      split at step
      · rename_i includes
        cases Except.ok.inj step
        obtain ⟨f,mem,n⟩ := List.any_eq_true.mp includes
        exact List.forall_mem_cons.mpr ⟨⟨value,selectedChild products read,f,mem,beq_iff_eq.mp n⟩,ih more⟩
      · cases step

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
