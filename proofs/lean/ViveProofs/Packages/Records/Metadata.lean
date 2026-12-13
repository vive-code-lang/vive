-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CLayout.Restriction
import ViveProofs.Packages.Records
import ViveProofs.Packages.Enumeration
import ViveProofs.Packages.Storage

namespace ViveProofs.Packages.Records
open Vive.Core
open Native.Layout (Inventory Required Child restrict)
open Vive.HostView.Schema (select find_select lookup_select catalog mem_select)

variable {roots : List Ty}

def Keeps (ts : List Ty) (keep : String → Prop) := ∀ n args, Ty.named n args ∈ ts → keep n

private theorem each {α β} (ts : List α) (init : β) (f g : α → β → Id (ForInStep β))
    (eq : ∀ t ∈ ts, ∀ state, f t state = g t state) : forIn ts init f = forIn ts init g :=
  List.forIn'_congr rfl rfl eq

private theorem alignment (h : Keeps ts keep) :
    (Native.Layout.fromTypes (restrict p keep) ts c).aligned = (Native.Layout.fromTypes p ts c).aligned := by
  apply each
  intro t ht s
  cases t <;> try rfl
  rename_i n args
  simp only [Checked.findRecord?_eq,restrict,find_select (h n args ht)]

private theorem tags (h : Keeps ts keep) :
    (Native.Layout.fromTypes (restrict p keep) ts c).nullable = (Native.Layout.fromTypes p ts c).nullable := by
  let empty := !ts.any (· matches .cell _)
  change (if empty then _ else _) = (if empty then _ else _)
  split
  · rfl
  · apply congrArg MProd.fst
    apply each
    intro t ht s
    cases t <;> try rfl
    rename_i n args
    have hit := lookup_select (rs := p.records) (h n args ht)
    simp only [restrict,show Record.byName = catalog from rfl,hit]

private theorem grants (h : Keeps ts keep) (m : t ∈ ts) :
    Ty.hostOwnedBinding (select rs keep) t = t.hostOwnedBinding rs := by
  unfold Ty.hostOwnedBinding
  split
  · rename_i n
    rw [find_select (h n [] m)]
  · rfl

private theorem resident (used : StorageProvider.site t = some (n,kind)) :
    ∃ args, t = .named n args ∨ Child rs t (.named n args) := by
  unfold StorageProvider.site at used
  split at used <;> simp_all [Child]

def Sufficient (rs : List Record) (roots : List Ty) (keep : String → Prop) := ∀ n, Used rs roots n → keep n

theorem Sufficient.names (s : Sufficient rs roots keep) : Native.Layout.Covers rs roots keep :=
  fun n args use_ => s n (.inl ⟨args,use_⟩)

theorem Sufficient.sections (s : Sufficient rs roots keep) (h : ∀ t ∈ sub, Required rs roots t) :
    Sufficient rs sub keep := by
  intro n need
  apply s
  rcases need with ⟨args,nominal⟩|view
  · exact .inl ⟨args,nominal.within h⟩
  · exact .inr (view.mono (fun _ req => req.within h))

private theorem storageProviders (s : Sufficient p.records roots keep) (v : Inventory p roots ts) :
    StorageProvider.select (select p.records keep) ts = StorageProvider.select p.records ts := by
  classical
  unfold select
  apply Storage.select_filter (allow := fun n => decide (keep n))
  intro t m n kind used
  obtain ⟨args,source|source⟩ := resident (rs := p.records) used
  · exact decide_eq_true (s.names n args (source ▸ v.required.mp m))
  · exact decide_eq_true (s.names n args (.child (v.required.mp m) source))

private theorem views (s : Sufficient p.records roots keep) (v : Inventory p roots ts) :
    Vive.HostView.schema (select p.records keep) ts = Vive.HostView.schema p.records ts :=
  Vive.HostView.Schema.schema_select fun n path => s n (.inr (path.mono (fun _ m => v.required.mp m)))

private def products (rs : List Record) :=
  Record.byName (rs.filter (fun r => r.reprC || !r.vtable.isEmpty))

private theorem product (ok : keep n) : (products (select rs keep)).contains n = (products rs).contains n := by
  apply Bool.eq_iff_iff.mpr
  simp only [products,Record.byName,Vive.Analysis.toMap,Std.HashMap.contains_ofList,List.map_map,
    Function.comp_def,List.contains_iff_mem,List.mem_map,List.mem_filter,mem_select]
  constructor
  · rintro ⟨r,⟨⟨m,_⟩,use_⟩,name⟩; exact ⟨r,⟨m,use_⟩,name⟩
  · rintro ⟨r,⟨m,use_⟩,rfl⟩; exact ⟨r,⟨⟨m,ok⟩,use_⟩,rfl⟩

private theorem public_type {l r : Native.Layout}
    (names : ∀ n args, Required rs roots (.named n args) → l.products.contains n = r.products.contains n)
    (h : Required rs roots t) : l.isPublicObject t = r.isPublicObject t := by
  cases t <;> simp only [Native.Layout.isPublicObject]
  case array _ e => exact public_type names (Required.child h (show Child _ _ e from rfl))
  case named => exact names _ _ h

/-- Products include unused public declarations in the original
    program. Their membership matters at reachable type names. -/
structure Equivalent (source local_ : Native.Layout) : Prop where
  fields : {source with products := local_.products} = local_
  public_types : ∀ t ∈ source.types, source.isPublicObject t = local_.isPublicObject t

private theorem fromTypes (s : Sufficient p.records roots keep) (v : Inventory p roots ts) :
    Equivalent (Native.Layout.fromTypes p ts c) (Native.Layout.fromTypes (restrict p keep) ts c) := by
  have names : Keeps ts keep := fun _ _ h => s.names _ _ (v.required.mp h)
  have hosts : (ts.filterMap fun t => (t.hostOwnedBinding (select p.records keep)).map (t,·)) =
      ts.filterMap (fun t => (t.hostOwnedBinding p.records).map (t,·)) :=
    filterMap_agree fun t ht => by rw [grants names ht]
  refine ⟨?_,fun t m => public_type (rs := p.records) (roots := roots) ?_ (v.required.mp m)⟩
  · have a := alignment (p := p) (c := c) names
    have q := tags (p := p) (c := c) names
    unfold Native.Layout.fromTypes at a q ⊢
    dsimp only at a q
    simp only [a,q]
    simp only [restrict,views s v,hosts,storageProviders s v]
  · intro n args h
    exact (product (s.names n args h)).symm

theorem Equivalent.ctype (h : Equivalent l r) (t : Ty) (m : t ∈ l.types) : l.ctype t = r.ctype t := by
  have obj := h.public_types t m
  rw [←h.fields] at obj ⊢
  cases t <;> try rfl
  all_goals simp only [Native.Layout.ctype,Native.Layout.sharedType?,obj] <;> rfl

theorem assembled (ok : Native.Layout.make p roots = .ok l) (s : Sufficient p.records roots keep) :
    ∃ sub, Native.Layout.make (restrict p keep) roots = .ok sub ∧ Equivalent l sub := by
  have spec := Native.Layout.make_exact ok
  have res := (Native.Layout.make_iff.mp ⟨_,ok⟩).1
  have run := Native.Layout.make_select res s.names
  rw [ok] at run
  refine ⟨_,run,?_⟩
  have same := fromTypes (c := l.recursiveDrops) s spec.inventory
  rw [←spec.assembled] at same
  exact same

end ViveProofs.Packages.Records
