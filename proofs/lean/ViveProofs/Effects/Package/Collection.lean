-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Collection.Declaration

/-! A successful source import publishes exactly the procedure
    headers and forwarding requests selected by its role. -/
namespace ViveProofs.Effects.Package.Collection
open Vive.Surface
open Vive.Surface.Package
open ViveProofs.Effects.Package.Catalog
open Vive.Core.Result (bind_ok)

private theorem imports {xs : List ImportDecl} (ok : xs.foldlM (Interface.collectImport p) m = .ok out) :
    Extends m [] out := by
  induction xs generalizing m with
  | nil => cases ok; exact .refl _
  | cons i xs ih =>
    obtain ⟨_,read,more⟩ := bind_ok ok
    exact (imported read).append (ih more)

private theorem declarations {xs : List Decl}
    (run : xs.foldlM (Interface.collectDeclaration u path body text) state = .ok out) :
    (∀ d ∈ xs, Shape body d) ∧ Extends state.1 (xs.filterMap (entry? body)) out.1 (xs.filter fun d => nominal d.value) := by
  induction xs generalizing state with
  | nil => cases run; exact ⟨by simp,.refl _⟩
  | cons d xs ih =>
    obtain ⟨_,read,more⟩ := bind_ok run
    obtain ⟨first,part⟩ := declaration read
    obtain ⟨other,last⟩ := ih more
    refine ⟨by simpa using And.intro first other,?_⟩
    have appended := part.append last
    cases eq : entry? body d <;> cases h : nominal d.value <;> simpa [eq,h] using appended

def entries (body : Bool) (u : ParsedModule) := u.declarations.toList.filterMap (entry? body)

structure Collected (body : Bool) (u : ParsedModule) (m out : Interface) : Prop where
  named : u.name.text = m.name
  shape : ∀ d ∈ u.declarations, Shape body d
  catalog : Extends m (entries body u) out (definitions u)

theorem stages (pass : Interface.collect m u path body text = .ok out) :
    u.name.text = m.name ∧ ∃ mid doc, u.imports.foldlM (Interface.collectImport path) m = .ok mid ∧
      u.declarations.foldlM (Interface.collectDeclaration u path body text) (mid,none) = .ok (out,doc) := by
  unfold Interface.collect at pass
  split at pass <;> try contradiction
  rename_i same
  simp only [pure_bind] at pass
  obtain ⟨mid,loaded,pass⟩ := bind_ok pass
  obtain ⟨⟨_,doc⟩,steps,pass⟩ := bind_ok pass
  cases pass
  exact ⟨by simpa using same,mid,doc,loaded,steps⟩

theorem collected (pass : Interface.collect m u path body text = .ok out) : Collected body u m out := by
  obtain ⟨same,mid,doc,load,read⟩ := stages pass
  rw [←Array.foldlM_toList] at load read
  obtain ⟨valid,entries⟩ := declarations read
  exact ⟨same,by simpa using valid,(imports load).append entries⟩

def SourceMember (body : Bool) (u : ParsedModule) (member : Member) :=
  ∃ d ∈ u.declarations, ∃ f r, d.value = .function f ∧ concrete body d f ∧ ¬alias f ∧
    f.result = some r ∧ header d f r = member

def SourceAlias (body : Bool) (u : ParsedModule) (d : Decl) :=
  d ∈ u.declarations ∧ ∃ f, d.value = .function f ∧ concrete body d f ∧ alias f

private theorem member_entry : entry? body d = some (.member member) ↔
    ∃ f r, d.value = .function f ∧ concrete body d f ∧ ¬alias f ∧ f.result = some r ∧ header d f r = member := by
  cases v : d.value <;> simp [entry?,v]
  rename_i f
  by_cases inc : concrete body d f <;> by_cases al : alias f <;> simp [inc,al]

private theorem alias_entry : entry? body a = some (.alias d) ↔
    a = d ∧ ∃ f, a.value = .function f ∧ concrete body a f ∧ alias f := by
  cases v : a.value <;> simp [entry?,v]
  rename_i f
  by_cases inc : concrete body a f <;> by_cases al : alias f <;> simp [inc,al]

theorem source_member : .member member ∈ entries body u ↔ SourceMember body u member := by
  simp [entries,member_entry,SourceMember]

theorem source_alias : .alias d ∈ entries body u ↔ SourceAlias body u d := by
  simp [entries,alias_entry,SourceAlias,and_left_comm]

theorem Collected.member (c : Collected body u m out) :
    out.members[n]? = some f ↔ m.members[n]? = some f ∨ SourceMember body u f ∧ f.name.text = n := by
  rw [c.catalog.member,source_member]

/-- A unit's shared declarations, possibly among other units of the same module. -/
structure Includes (body : Bool) (u : ParsedModule) (m : Interface) : Prop where
  named : u.name.text = m.name
  shape : ∀ d ∈ u.declarations, Shape body d
  stores : ∀ e ∈ entries body u, Stored m e

theorem Collected.includes (c : Collected body u m out) : Includes body u out :=
  ⟨c.named.trans (congrArg Prod.snd c.catalog.address).symm,c.shape,fun _ mem => c.catalog.stored mem⟩

theorem Includes.later (c : Includes body u m) (h : Extends m xs out ts) : Includes body u out :=
  ⟨c.named.trans (congrArg Prod.snd h.address).symm,c.shape,fun e mem => h.retained (c.stores e mem)⟩

theorem Includes.request (c : Includes body u out) (src : SourceAlias body u d) : Stored out (.alias d) :=
  c.stores _ (source_alias.mpr src)

theorem Includes.authored (c : Includes body u out) (src : d ∈ u.declarations) (fn : d.value = .function f)
    (selected : concrete body d f) (direct : ¬alias f) :
    ∃ r, f.result = some r ∧ Typed f ∧ Stored out (.member (header d f r)) := by
  have stage := c.shape d src
  simp only [Shape,fn] at stage
  have type_ := ((stage selected).2.resolve_left direct)
  obtain ⟨r,ret⟩ := Option.isSome_iff_exists.mp type_.1
  exact ⟨r,ret,type_,c.stores _ (source_member.mpr ⟨d,src,f,r,fn,selected,direct,ret,rfl⟩)⟩

end ViveProofs.Effects.Package.Collection
