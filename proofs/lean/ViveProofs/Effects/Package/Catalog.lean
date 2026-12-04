-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Signatures.Loading
import ViveProofs.Effects.Package.Catalog.Types

/-! The shared procedure catalog records declarations in source order.
    Each insertion occupies one previously free procedure name. -/
namespace ViveProofs.Effects.Package.Catalog
open Vive.Surface (Decl)
open Vive.Surface.Package
open Std (HashMap)

inductive Entry where
  | member (f : Member)
  | alias (d : Decl)

def Entry.name : Entry → String
  | .member f => f.name.text
  | .alias d => d.name.text

abbrev Slot := Option Member × Option Decl

def Entry.slot : Entry → Slot
  | .member f => (some f,none)
  | .alias d => (none,some d)

theorem Entry.occupied (e : Entry) : e.slot ≠ (none,none) := by cases e <;> simp [slot]

def lookup (m : Interface) (name : String) : Slot := (m.members[name]?,m.forwards[name]?)

def Stored (m : Interface) (e : Entry) := e.name ∈ m.order ∧ lookup m e.name = e.slot

def Canonical (m : Interface) := ∀ (k v : String), m.core[k]? = some v → v = memberName m.package m.name k

def PrivateFinalizers (m : Interface) :=
  ∀ name ∈ m.privateFinalizers, ∃ f, m.members[name]? = some f ∧ f.public = false

def NamesValid (m : Interface) := Canonical m ∧ PrivateFinalizers m

theorem NamesValid.visible (valid : NamesValid m) {n : String} (hit : m.members[n]? = some f) (pub : f.public) :
    n ∉ m.privateFinalizers := by
  intro hidden
  obtain ⟨g,member,private_⟩ := valid.2 n hidden
  cases Option.some.inj (hit.symm.trans member)
  cases private_.symm.trans pub

def KeepsSchemes (m out : Interface) := ∀ (k : String) t, m.schemes[k]? = some t → out.schemes[k]? = some t

theorem KeepsSchemes.same : KeepsSchemes m m := fun _ _ => id

theorem KeepsSchemes.trans (h : KeepsSchemes m mid) (g : KeepsSchemes mid out) : KeepsSchemes m out :=
  fun n t old => g n t (h n t old)

structure Extends (m : Interface) (xs : List Entry) (out : Interface) (decls : List Decl := []) : Prop where
  address : (out.package,out.name) = (m.package,m.name)
  order : out.order.toList = m.order.toList ++ xs.map Entry.name
  distinct : (xs.map Entry.name).Nodup
  fresh : ∀ e ∈ xs, lookup m e.name = (none,none)
  read : ∀ e ∈ xs, lookup out e.name = e.slot
  keep : ∀ k ∉ xs.map Entry.name, lookup out k = lookup m k
  physical : NamesValid m → NamesValid out
  types : Added m decls out
  schemes : KeepsSchemes m out

theorem untouched (addr : (out.package,out.name) = (m.package,m.name)) (order : out.order = m.order)
    (keys : ∀ k, lookup out k = lookup m k) (phys : NamesValid m → NamesValid out)
    (same : m.types = out.types := by rfl) (schemes : KeepsSchemes m out := by exact fun _ _ => id) : Extends m [] out :=
  ⟨addr,by simp [order],by simp,by simp,by simp,by simp [keys],phys,Added.empty same,schemes⟩

theorem Extends.refl (m) : Extends m [] m := untouched rfl rfl (fun _ => rfl) id

theorem Extends.separate (h : Extends m xs out ts) (read : lookup out k = (none,none)) : k ∉ xs.map Entry.name := by
  rintro mem
  obtain ⟨e,seen,rfl⟩ := List.mem_map.mp mem
  exact e.occupied ((h.read _ seen).symm.trans read)

theorem Extends.available (h : Extends m xs out ts) (occupied : lookup m k ≠ (none,none)) : k ∉ xs.map Entry.name := by
  intro h'
  obtain ⟨e,seen,rfl⟩ := List.mem_map.mp h'
  exact occupied (h.fresh e seen)

theorem Extends.append (p : Extends m xs mid ts) (q : Extends mid ys out us) : Extends m (xs++ys) out (ts++us) := by
  refine ⟨q.address.trans p.address,by simp [q.order,p.order],?_,?_,?_,?_,q.physical ∘ p.physical,p.types.trans q.types,p.schemes.trans q.schemes⟩
  · rw [List.map_append,List.Nodup,List.pairwise_append]
    refine ⟨p.distinct,q.distinct,?_⟩
    rintro _ a _ b rfl
    obtain ⟨e,mem,rfl⟩ := List.mem_map.mp b
    exact p.separate (q.fresh e mem) a
  · intro e mem
    rcases List.mem_append.mp mem with hit|hit
    · exact p.fresh e hit
    have missing := q.fresh e hit
    rw [←p.keep _ (p.separate missing)]
    exact missing
  · intro e mem
    rcases List.mem_append.mp mem with hit|hit
    · rw [q.keep _ (q.available (by rw [p.read _ hit]; exact e.occupied)),p.read _ hit]
    · exact q.read _ hit
  · intro k off
    simp only [List.map_append,List.mem_append,not_or] at off
    exact (q.keep _ off.2).trans (p.keep _ off.1)

theorem Extends.stored (h : Extends m xs out ts) (entry : e ∈ xs) : Stored out e := by
  refine ⟨Array.mem_toList.mp ?_,h.read _ entry⟩
  rw [h.order]
  exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨e,entry,rfl⟩))

theorem Extends.retained (h : Extends m xs out ts) (got : Stored m e) : Stored out e := by
  refine ⟨Array.mem_toList.mp ?_,?_⟩
  · rw [h.order]; exact List.mem_append.mpr (.inl (Array.mem_toList.mpr got.1))
  · rw [h.keep _ (h.available (by rw [got.2]; exact e.occupied)),got.2]

theorem Extends.member (h : Extends m xs out ts) :
    out.members[n]? = some f ↔ m.members[n]? = some f ∨ .member f ∈ xs ∧ f.name.text = n := by
  by_cases listed : n ∈ xs.map Entry.name
  · obtain ⟨e,mem,rfl⟩ := List.mem_map.mp listed
    have original := congrArg Prod.fst (h.fresh _ mem)
    change m.members[e.name]? = none at original
    rw [original]; simp only [reduceCtorEq,false_or]
    constructor
    · intro found
      have hit := congrArg Prod.fst (h.read _ mem)
      change out.members[e.name]? = _ at hit
      rw [found] at hit
      cases e <;> cases hit
      exact ⟨mem,rfl⟩
    · rintro ⟨yes,eq⟩
      rw [←eq]; exact congrArg Prod.fst (h.read _ yes)
  · have same := congrArg Prod.fst (h.keep _ listed)
    change out.members[n]? = _ at same
    rw [same]
    refine ⟨Or.inl,?_⟩
    rintro (hit|⟨mem,eq⟩)
    · exact hit
    · exact (listed (List.mem_map.mpr ⟨.member _,mem,eq⟩)).elim

private theorem add (m : Interface) (f : Member) (fresh : m.members[f.name.text]? = none) (valid : NamesValid m) :
    NamesValid {m with members := m.members.insert f.name.text f,order := m.order.push f.name.text} := by
  refine ⟨valid.1,?_⟩
  intro k mem
  obtain ⟨g,hit,private_⟩ := valid.2 k mem
  have diff : f.name.text ≠ k := by intro eq; rw [eq,hit] at fresh; cases fresh
  exact ⟨g,by simp [HashMap.getElem?_insert,diff,hit],private_⟩

theorem inserted (run : Interface.insertMember m f = .ok out) : Extends m [.member f] out := by
  obtain ⟨missing,other,_,rfl⟩ := Signatures.Loading.inserted run
  refine ⟨rfl,by simp [Entry.name],by simp,?_,?_,?_,add m f missing,Added.empty rfl,fun _ _ => id⟩
  · simp [lookup,Entry.name] at missing other ⊢; exact ⟨missing,other⟩
  · simp [lookup,Entry.name,Entry.slot,other]
  · intro k off
    simp [Entry.name] at off
    simp [lookup,HashMap.getElem?_insert,Ne.symm off]

theorem forwarded (m : Interface) (d : Decl) (fresh : (m.members.contains d.name.text || m.forwards.contains d.name.text) ≠ true) :
    Extends m [.alias d] {m with order := m.order.push d.name.text, forwards := m.forwards.insert d.name.text d} := by
  simp [HashMap.contains_eq_isSome_getElem?] at fresh
  refine ⟨rfl,by simp [Entry.name],by simp,?_,?_,?_,id,Added.empty rfl,fun _ _ => id⟩
  · simp [lookup,Entry.name,fresh]
  · simp [lookup,Entry.name,Entry.slot,fresh]
  · intro k off
    simp [Entry.name] at off
    simp [lookup,HashMap.getElem?_insert,Ne.symm off]

theorem declared (m : Interface) (d : Decl) (fresh : ¬m.types.contains d.name.text) :
    Extends m [] {m with types := m.types.insert d.name.text d} [d] :=
  ⟨rfl,by simp,by simp,by simp,by simp,fun _ _ => rfl,id,Added.single m d fresh,fun _ _ => id⟩

end ViveProofs.Effects.Package.Catalog
