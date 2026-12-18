-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Registrations.Origin
import ViveProofs.Lists

/-! Registration agreement after package coalescing and linking. -/
namespace ViveProofs.Packages.Registrations
open Vive.Core Vive.Compiler.Package ViveProofs.Packages.Registrations.Check

abbrev Image := Vive.Compiler.Package.Unit

def names (graph : Image) :=
  graph.members.filterMap fun m =>
    if m.signature.isMethod || m.signature.policyDefault then some m.signature.name else none

def view (u : Image) : Supplier :=
  let workers := u.members.filterMap fun m =>
    let d := m.signature
    if d.params.isEmpty then none else some (d.name,d.origin,d.sourceName)
  (u.methods,workers,u.records)

def inputs (us : List Image) :=
  us.filterMap fun u => if u.headers.isEmpty then none else some (view u)

private theorem source (h : a ∈ inputs us) : ∃ u ∈ us, view u = a := by
  obtain ⟨u,mem,hit⟩ := List.mem_filterMap.mp h
  split at hit
  · contradiction
  · exact ⟨u,mem,Option.some.inj hit⟩

private def unchanged (us : List Image) (g : Image) :=
  (us.flatMap (·.members)).length = g.members.length ∧
    (us.flatMap (·.records)).length = g.records.length

private theorem branches (run : coalesce us = .ok g) :
    g.methods = [] ∨ unchanged us g ∨ checkRegistrations (names g) (inputs us) = .ok () := by
  obtain ⟨_,_,run⟩ := Result.bind_ok run
  obtain ⟨_,_,run⟩ := Result.bind_ok run
  obtain ⟨_,_,run⟩ := Result.bind_ok run
  obtain ⟨_,_,run⟩ := Result.bind_ok run
  obtain ⟨_,_,run⟩ := Result.bind_ok run
  obtain ⟨table,methods,finish⟩ := Result.bind_ok run
  cases finish
  obtain ⟨joint,_,step⟩ := Result.bind_ok methods
  obtain ⟨_,_,finished⟩ := Result.bind_ok step
  dsimp only at finished
  split at finished
  · obtain ⟨_,ran,e⟩ := Result.bind_ok finished
    cases e
    exact .inr (.inr ran)
  · rename_i skipped
    obtain ⟨_,_,e⟩ := Result.bind_ok finished
    cases e
    cases table with
    | nil => exact .inl rfl
    | cons _ _ =>
      apply Or.inr
      apply Or.inl
      simpa [unchanged] using skipped

private theorem noKeys (run : coalesce us = .ok g) (missing : g.methods = [])
    (p : Policies) (h : a ∈ inputs us) : ¬ issuedBy p a.1 key o := by
  obtain ⟨u,mem,rfl⟩ := source h
  rintro ⟨⟨n,row⟩,inRow,_,_,present⟩
  obtain ⟨item,offered,_⟩ := (Origin.domain _ _).mp present
  have supplied : Packages.Resolution.Published (Packages.Resolution.submitted us) n item :=
    ⟨row,List.mem_flatMap.mpr ⟨u,mem,inRow⟩,offered⟩
  have result := ((Packages.Resolution.merged (Packages.Resolution.coalesced run)).values n item).mpr supplied
  rw [missing] at result
  cases item <;> simp [Packages.Resolution.get,Packages.Resolution.Offered] at result

private theorem common {us : List α} (rows : α → List β)
    (ok : (us.flatMap rows).Nodup) (left : x ∈ us) (right : y ∈ us)
    (hx : k ∈ rows x) (hy : k ∈ rows y) : x = y := by
  induction us with
  | nil => simp at left
  | cons u us ih =>
    obtain ⟨_,part,different⟩ := List.pairwise_append.mp ok
    rcases List.mem_cons.mp left with h | h <;> rcases List.mem_cons.mp right with i | i
    · exact h.trans i.symm
    · subst x
      exact (different k hx k (List.mem_flatMap.mpr ⟨y,i,hy⟩) rfl).elim
    · subst y
      exact (different k hy k (List.mem_flatMap.mpr ⟨x,h,hx⟩) rfl).elim
    · exact ih part h i

private def workers (u : Image) := u.members.map (·.signature.name)
private def records (u : Image) := u.records.map Record.name

private theorem unchangedWorkers (ok : coalesce us = .ok g) (same : unchanged us g) :
    (us.flatMap workers).Nodup := by
  have retained := coalesce_names ok
  have unique : (workers g).Nodup := by
    unfold workers; rw [retained.headers]; exact retained.distinct
  have incl : workers g ⊆ (us.flatMap (·.members)).map (·.signature.name) := by
    intro k hit
    unfold workers at hit
    rw [retained.headers] at hit
    exact (Vive.mem_eraseDups _ _).mp hit
  have perm := Lists.perm_of_bounded_subset unique incl (by simp [workers,same.1])
  have distinct := perm.nodup_iff.mp unique
  simpa only [List.map_flatMap,workers] using distinct

private theorem unchangedRecords (ok : coalesce us = .ok g) (same : unchanged us g) :
    (us.flatMap records).Nodup := by
  have retained := (Packages.Declarations.coalesced ok).records
  have unique : (records g).Nodup := retained.distinct
  have incl : records g ⊆ (us.flatMap (·.records)).map Record.name := by
    intro k hit
    obtain ⟨rec_,mem,eq⟩ := List.mem_map.mp hit
    obtain ⟨unit,local_,_,found⟩ := retained.source mem
    exact List.mem_map.mpr ⟨rec_,List.mem_flatMap.mpr ⟨unit,local_,found⟩,eq⟩
  have perm := Lists.perm_of_bounded_subset unique incl (by simp [records,same.2])
  have distinct := perm.nodup_iff.mp unique
  simpa only [List.map_flatMap,records] using distinct

/-- Presence in the declaration catalog, before filtering workers. -/
def SuppliesOwner (u : Image) : Methods.Registrar → Prop
  | .worker name => name ∈ workers u
  | .nominal name => name ∈ records u

private theorem holder (mem : (o,f) ∈ owners (view u)) : SuppliesOwner u o := by
  rcases List.mem_append.mp mem with here | there
  · obtain ⟨_,pair,eq⟩ := List.mem_map.mp here
    obtain ⟨w,seen,found⟩ := List.mem_filterMap.mp pair
    dsimp only at found
    split at found
    · contradiction
    cases Option.some.inj found
    have id_ : (.worker w.signature.name : Methods.Registrar) = o := congrArg Prod.fst eq
    subst o
    exact List.mem_map.mpr ⟨w,seen,rfl⟩
  · obtain ⟨r,seen,eq⟩ := List.mem_map.mp there
    have id_ : (.nominal r.name : Methods.Registrar) = o := congrArg Prod.fst eq
    subst o
    exact List.mem_map.mpr ⟨r,seen,rfl⟩

private theorem single (run : coalesce us = .ok g) (same : unchanged us g)
    (i : a ∈ inputs us) (j : b ∈ inputs us)
    (ha : (o,f) ∈ owners a) (hb : (o,h) ∈ owners b) : a = b := by
  obtain ⟨x,left,rfl⟩ := source i
  obtain ⟨y,right,rfl⟩ := source j
  have hx := holder ha
  have hy := holder hb
  apply congrArg view
  cases o with
  | worker n => exact common workers (unchangedWorkers run same) left right hx hy
  | nominal n => exact common records (unchangedRecords run same) left right hx hy

/-- Successful coalescing alone guarantees agreement of all copies
    in the supplier list, whether or not a comparison was needed. -/
theorem consistent (run : coalesce us = .ok g) :
    Check.Consistent (.ofList (names g)) (inputs us) := by
  rcases branches run with empty | omitted | checked
  · intro a i b j o f h ha hb k
    exact ⟨fun t => (noKeys run empty _ i t).elim,fun t => (noKeys run empty _ j t).elim⟩
  · intro a i b j o f h ha hb k
    rw [single run omitted i j ha hb]
  · exact (Check.exactSets ..).mp checked

open Packages.Resolution (Stored Published get)

private theorem determines {row : ProcedureBindings} (a : Stored row x) (b : Stored row y)
    (same : Origin.key x = Origin.key y) : x = y := by
  cases x <;> cases y <;> cases same <;> simp_all [Stored]

private theorem entry (tags : Policies) (ms : MethodTable) (name : String) (k : Registration) :
    issuedBy tags ms (name,k) (owner tags name k) ↔
      ∃ item, Published ms name item ∧ Origin.key item = k := by
  constructor
  · rintro ⟨⟨n,row⟩,hit,eq,_,claim⟩
    obtain ⟨item,offer,eq_⟩ := (Origin.domain row k).mp claim
    change name = n at eq
    subst n
    exact ⟨item,⟨row,hit,offer⟩,eq_⟩
  · rintro ⟨item,⟨row,hit,offer⟩,same⟩
    exact ⟨(name,row),hit,rfl,rfl,(Origin.domain _ _).mpr ⟨item,offer,same⟩⟩

private theorem submitted (mem : u ∈ us) (headers : ¬u.headers.isEmpty) : view u ∈ inputs us := by
  exact List.mem_filterMap.mpr ⟨u,mem,if_neg headers⟩

private theorem stored (run : coalesce us = .ok g) (present : u ∈ us)
    (h : Published u.methods n item) : Stored (get g.methods n) item :=
  ((Packages.Resolution.merged (Packages.Resolution.coalesced run)).stored _ _).mpr
    (Packages.Resolution.from_image.mpr ⟨u,present,h⟩)

def registrar (g : Image) (name : String) (item : Methods.Binding) :=
  owner (.ofList (names g)) name (Origin.key item)

private theorem copied (run : coalesce us = .ok g)
    (left : a ∈ us) (declaredA : ¬a.headers.isEmpty)
    (right : b ∈ us) (declaredB : ¬b.headers.isEmpty)
    (ha : (registrar g n item,f) ∈ owners (view a)) (hb : (registrar g n item,h) ∈ owners (view b))
    (has_ : Published a.methods n item) : Published b.methods n item := by
  have same := consistent run _ (submitted left declaredA) _ (submitted right declaredB) _ _ _ ha hb
    (n,Origin.key item)
  have local_ := (entry (.ofList (names g)) _ _ _).mpr ⟨item,has_,rfl⟩
  obtain ⟨other,there,key⟩ := (entry (.ofList (names g)) b.methods _ _).mp (same.mp local_)
  have eq := determines (stored run right there) (stored run left has_) key
  exact eq ▸ there

/-- Two declared suppliers of the same registrar agree on each complete
    mapping, including its worker and associated types. -/
theorem mappings (run : coalesce us = .ok g)
    (left : a ∈ us) (declaredA : ¬a.headers.isEmpty)
    (right : b ∈ us) (declaredB : ¬b.headers.isEmpty)
    (ha : (registrar g n item,f) ∈ owners (view a)) (hb : (registrar g n item,h) ∈ owners (view b)) :
    Published a.methods n item ↔ Published b.methods n item :=
  ⟨copied run left declaredA right declaredB ha hb,copied run right declaredB left declaredA hb ha⟩

/-- Each contributor also supplies the owning declaration. -/
def SuppliesDeclaration (us : List Image) (g : Image) (n : String) (item : Methods.Binding) : Prop :=
  ∀ u ∈ us, Published u.methods n item →
    ¬u.headers.isEmpty ∧ ∃ f, (registrar g n item,f) ∈ owners (view u)

/-- Under complete issuance, any declared copy of the owner determines
    the presence and absence of this binding in the final linked graph. -/
theorem noRevival (merged : coalesce us = .ok g) (linked : link us = .ok out)
    (authentic : SuppliesDeclaration us g n item)
    (present : a ∈ us) (declared : ¬a.headers.isEmpty)
    (auth : (registrar g n item,f) ∈ owners (view a)) :
    Stored (get out.methods n) item ↔ Published a.methods n item := by
  rw [Packages.Resolution.binding_iff linked]
  constructor
  · rintro ⟨u,member,rows⟩
    obtain ⟨ready,_,tag⟩ := authentic u member rows
    exact (mappings merged member ready present declared tag auth).mp rows
  · intro rows
    exact ⟨a,present,rows⟩

private theorem operation (h : registrar g n item = .worker name) : n = name := by
  unfold registrar owner Methods.registrar at h
  split at h
  · split at h
    · contradiction
    · exact Methods.Registrar.worker.inj h
  · exact Methods.Registrar.worker.inj h

/-- One authentic input with the authorized operation's name and arity
    suffices. A second copy has the same normalized signature. -/
theorem contains (done : coalesce us = .ok g) (input : u ∈ us)
    (auth : Packages.Resolution.Authorizes rs scope b n item m dest)
    (present : a ∈ us.flatMap (·.members)) (named : a.signature.name = n)
    (arity : a.signature.params.length = m.params.length)
    (seen : SuppliesOwner u (registrar g n item)) :
    ∃ f, (registrar g n item,f) ∈ owners (view u) := by
  cases ownerKey : registrar g n item with
  | nominal t =>
    rw [ownerKey] at seen
    obtain ⟨r,mem,rfl⟩ := List.mem_map.mp seen
    exact ⟨r.origin,List.mem_append_right _ (List.mem_map.mpr ⟨r,mem,rfl⟩)⟩
  | worker name =>
    have same := named.trans (operation ownerKey)
    rw [ownerKey] at seen
    obtain ⟨w,mem,eq⟩ := List.mem_map.mp seen
    have generic : a.signature.params ≠ [] := by
      intro empty
      have zero : m.params.length = 0 := by simpa [empty] using arity.symm
      exact Origin.generic auth (List.length_eq_zero_iff.mp zero)
    have kept := coalesced_holders done present generic input mem (eq.trans same.symm)
    subst name
    exact ⟨a.signature.origin,List.mem_append_left _ (List.mem_map.mpr ⟨_,kept,rfl⟩)⟩

/-- Apply the agreement to an authored binding using the original declaration
    catalogs, before the generic-worker filter. -/
theorem authorizedCopies (run : coalesce us = .ok g)
    (auth : Packages.Resolution.Authorizes rs scope b n item m dest)
    (present : w ∈ us.flatMap (·.members)) (named : w.signature.name = n)
    (arity : w.signature.params.length = m.params.length)
    (left : x ∈ us) (right : y ∈ us) (hx : ¬x.headers.isEmpty) (hy : ¬y.headers.isEmpty)
    (xOwner : SuppliesOwner x (registrar g n item)) (yOwner : SuppliesOwner y (registrar g n item)) :
    Published x.methods n item ↔ Published y.methods n item := by
  obtain ⟨_,ea⟩ := contains run left auth present named arity xOwner
  obtain ⟨_,eb⟩ := contains run right auth present named arity yOwner
  exact mappings run left hx right hy ea eb

end ViveProofs.Packages.Registrations
