-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Literals.Symbols
import ViveProofs.CoreSyntax.Layouts.Order
import ViveProofs.CoreSyntax.Physical.Nominal.Attributes
import ViveProofs.CoreSyntax.Physical.Nominal.Cases
import ViveProofs.CoreSyntax.Physical.Nominal.Product
import ViveProofs.CoreSyntax.Physical.Nominal.Vtable
import ViveProofs.CoreSyntax.Physical.Nominal.Order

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
  rw [groups_order] at tail ⊢
  induction names generalizing pending with
  | nil =>
    simp [groups,typed annotation,ordinary,annotation,tail]
  | cons n ns ih =>
    have name : RecordMembers.bare n pending.isEmpty := by
      cases h : pending.isEmpty
      · exact bare n (.head _)
      · exact first h n (by simp)
    simp only [List.cons_append,groups,if_pos name]
    simpa [List.append_assoc] using ih (fun x mem => bare x (.tail _ mem)) (pending := n::pending) (by simp)

/-- A selected group removes exactly its parenthesized names from the
    storage list. The explicit selectors keep their source order. -/
private theorem scanKeys (names : List String)
    (valid : ∀ n ∈ names, Vive.Identifier.valid (memberName n) true)
    (notEnd : ∀ n ∈ names, n ≠ ")") :
    fieldChoices (names ++ ")" :: ty :: rest) (some (child,prior)) =
      fieldChoices (")" :: ty :: rest) (some (child,names.reverse ++ prior)) := by
  induction names generalizing prior with
  | nil => rfl
  | cons n names ih =>
    have key := valid n (.head _)
    have keep := notEnd n (.head _)
    simp [fieldChoices, guard, key, keep, List.append_assoc,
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
  rw [selection_order] at tail
  simp [RecordMembers.selections,selection_order,fieldChoices,guard,scanKeys names valid notEnd,tail,annotated,present]

theorem selectedAll (annotated : ty.startsWith ":" = true)
    (tail : RecordMembers.collectSelections rest none = some (storage, selections)) :
    RecordMembers.selections (child :: "(" :: "*" :: ")" :: ty :: rest) =
      ((memberName child ++ ty) :: storage, ("*",memberName child) :: selections) := by
  have star : memberName "*" = "*" := by decide
  rw [selection_order] at tail
  simp [RecordMembers.selections,selection_order,fieldChoices,guard,tail,annotated,star]

theorem sameStorage (a b : RecordMembers)
    (same : (RecordMembers.selections a.fields).1 = (RecordMembers.selections b.fields).1) :
    a.productFields = b.productFields := by
  simp only [RecordMembers.productFields,RecordMembers.product,same]

def Child (records : List Record) (parent : Record) (part : String) (value : Record) :=
  ∃ child ∈ parent.fields, child.name = part ∧ ∃ ty args, child.ty = .named ty args ∧
    value ∈ records ∧ value.name = ty ∧ value.cases = []

def Declared (records : List Record) (parent : Record) (key : String × String) :=
  ∃ value, Child records parent key.2 value ∧ ∃ field ∈ value.fields, field.name = key.1

open Vive.Frontend.RecordSource (selectedProduct selectedFields childFields ProductIndex)
open Std (HashMap HashSet)

private theorem collect_eq (x : String) (fs : List Field) (pending : HashSet String)
    (found : HashMap String Field) :
    (selectedFields.collect pending found fs)[x]? =
      if pending.contains x then (fs.find? (·.name == x)).or found[x]? else found[x]? := by
  induction fs generalizing pending found with
  | nil => simp [selectedFields.collect]
  | cons f fs ih =>
    rw [selectedFields.collect]
    split
    · exact (if_neg (HashSet.not_mem_of_isEmpty (by assumption))).symm
    split
    · rename_i has
      rw [ih,HashSet.contains_erase,HashMap.getElem?_insert,List.find?_cons]
      by_cases same : f.name = x
      · subst x; simp [has]
      · simp [beq_eq_false_iff_ne.mpr same]
    · rename_i no
      rw [ih, List.find?_cons]
      by_cases same : f.name = x
      · subst x; simp [no]
      · simp [beq_eq_false_iff_ne.mpr same]

theorem selected_fields (names : List String) (fs : List Field) (x : String) :
    (selectedFields names fs)[x]? = if x ∈ names then fs.find? (·.name == x) else none := by
  simp [selectedFields,collect_eq,HashSet.contains_ofList]

private theorem selected_hit (hit : (selectedFields names fs)[x]? = some f) :
    f ∈ fs ∧ f.name = x := by
  rw [selected_fields] at hit
  split at hit
  · exact ⟨List.mem_of_find?_eq_some hit,by simpa using List.find?_some hit⟩
  · cases hit

private theorem childRead (products : RecordSource.ProductIndex records)
    (ok : selectedProduct products (selectedFields names parent.fields) part = .ok value) :
    Child records parent part value ∧ (products.get? value.name).elim [] (·.val.fields) = value.fields := by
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
          obtain ⟨stored,name⟩ := selected_hit hit
          refine ⟨⟨field,stored,name,ty,args,typed,result.property.1,result.property.2,List.isEmpty_iff.mp empty⟩,?_⟩
          rw [result.property.2,has]
          rfl
        · cases ok
      · cases ok
    · cases ok
  · cases ok

theorem selectedChild (products : RecordSource.ProductIndex records)
    (ok : selectedProduct products (selectedFields names parent.fields) part = .ok value) :
    Child records parent part value := (childRead products ok).1

private theorem wildcard_names (site : Vive.Core.LayoutSite) (value : Record) :
    RecordSource.wildcardNames site value = (value.fields.map Field.name).filter (value.canReadFieldAt site) := by
  unfold RecordSource.wildcardNames
  dsimp only
  split
  · rename_i open_
    symm
    apply List.filter_eq_self.mpr
    intro key member
    change (value.canOpenAt site || (!value.isHostOwned && value.readableFields.contains key)) = true
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at open_ ⊢
    rcases open_ with open_ | ⟨host,read⟩
    · exact Or.inl open_
    · exact Or.inr ⟨host,by simpa [read] using member⟩
  · rename_i closed
    apply List.filter_congr
    intro key _
    change _ = (value.canOpenAt site || _)
    have h : value.canOpenAt site ≠ true := fun full => closed (by simp [full])
    simp [h,Std.HashSet.contains_ofList]

/-- Each wildcard contributes its direct child's readable stored fields, in order. -/
def StoredNames (records : List Record) (parent : Record) (key : String × String) (names : List String) :=
  ∃ value, Child records parent key.2 value ∧ names = (value.fields.map Field.name).filter (value.canReadFieldAt parent.layoutSite)

private theorem requestedField (products : ProductIndex records)
    {value : Record} (fields : (products.get? value.name).elim [] (·.val.fields) = value.fields)
    (hit : (childFields products selected)[value.name]?.any (·.contains key)) :
    ∃ f ∈ value.fields, f.name = key := by
  unfold childFields at hit
  rw [Vive.Analysis.Associations.lookup_indexBy] at hit
  generalize (Vive.Analysis.groupRows (_ : List (String × String)) id).toList = groups at hit
  cases row : groups.find? (·.1 == value.name) with
  | none => simp [row] at hit
  | some pair =>
    obtain ⟨ty,names⟩ := pair
    have eq : ty = value.name := by simpa using List.find?_some row
    subst ty
    simp only [row,Option.map_some,Option.any_some,HashMap.contains_eq_isSome_getElem?] at hit
    obtain ⟨f,found⟩ := Option.isSome_iff_exists.mp hit
    dsimp only at found
    rw [fields] at found
    exact ⟨f,selected_hit found⟩

theorem checkedMembers (products : RecordSource.ProductIndex records)
    (ok : RecordSource.checkSelectors raw parent products = .ok ()) :
    let (all,named) := (recordMembers raw.fields).selectors.partition (·.1 == "*")
    ∃ children, Layouts.Segments (StoredNames records parent) all children ∧
      (parent.fields.map Field.name ++ named.map Prod.fst ++ children).Nodup ∧
      ∀ key ∈ named, Declared records parent key := by
  unfold RecordSource.checkSelectors at ok
  dsimp only at ok
  generalize (recordMembers raw.fields).selectors.partition (·.1 == "*") = parts at ok ⊢
  obtain ⟨all,named⟩ := parts
  dsimp only at ok
  rw [bind_iff] at ok
  obtain ⟨wildcard,walk,ok⟩ := ok
  rw [bind_iff] at ok
  obtain ⟨_,names,ok⟩ := ok
  rw [bind_iff] at ok
  obtain ⟨_,known,_⟩ := ok
  refine ⟨_,?_,Vive.Identifier.distinct_iff.mp names,?_⟩
  · clear names
    induction all generalizing wildcard with
    | nil => cases walk; exact ⟨[],.nil,rfl⟩
    | cons x xs ih =>
      obtain ⟨_,part⟩ := x
      simp only [List.mapM_cons,bind_iff,pure,Except.pure,Except.ok.injEq] at walk
      obtain ⟨value,read,_,rest,rfl⟩ := walk
      obtain ⟨_,tail,eq⟩ := ih _ rest
      exact ⟨_,.cons ⟨value,selectedChild products read,wildcard_names ..⟩ tail,by simp [eq]⟩
  · clear names
    rw [List.forIn_map] at known
    generalize (named.map _) = selected at known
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
        obtain ⟨child,fields⟩ := childRead products read
        obtain ⟨f,mem,n⟩ := requestedField products fields includes
        exact List.forall_mem_cons.mpr ⟨⟨value,child,f,mem,n⟩,ih more⟩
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
