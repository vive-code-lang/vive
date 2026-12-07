-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Scope.Imports

/-! Published templates. Each retained file contributes at most one
    declaration per name regardless of the number of paths to it. -/
namespace ViveProofs.Parser.Family.Scope
open Vive.Source (Files FamilyMap TemplateIndex templateIndex)
open Vive.Surface.Frame (DeclarationFamily DeclarationFamilies PublishedTemplates TemplateScope)
open Std (HashMap)

@[simp] theorem empty_lookup : ({} : TemplateScope).lookup? n = none := by
  simp [TemplateScope.lookup?,PublishedTemplates.lookup?,PublishedTemplates.providers,Thunk.pure,Thunk.get]

private theorem singleton (xs : List α) (nodup : xs.Nodup) (x : α) :
    xs = [x] ↔ x ∈ xs ∧ ∀ y ∈ xs, y = x := by
  constructor
  · rintro rfl; simp
  · rintro ⟨mem,unique⟩
    cases xs with
    | nil => contradiction
    | cons a rest =>
      have first : a = x := unique a (by simp)
      cases rest with
      | nil => rw [first]
      | cons b _ =>
        have next : b = x := unique b (by simp)
        rw [first,next] at nodup
        simp at nodup

private def key (n : String) (entry : String × α) := if entry.1 = n then some entry.2 else none

private theorem atKey (m : HashMap String α) (n : String) :
    m.toList.filterMap (key n) = (m[n]?).toList := by
  have mem (x : α) : x ∈ m.toList.filterMap (key n) ↔ m[n]? = some x := by
    simp [List.mem_filterMap,key,HashMap.mem_toList_iff_getElem?_eq_some]
  have nodup : (m.toList.filterMap (key n)).Nodup := by
    apply List.Pairwise.filterMap _ ?_ HashMap.distinct_keys_toList
    rintro ⟨a,_⟩ ⟨b,_⟩ diff x ha y hb
    simp [key] at ha hb
    simp [ha.1,hb.1] at diff
  cases hit : m[n]? with
  | none =>
    apply List.eq_nil_iff_forall_not_mem.mpr
    simp [mem,hit]
  | some d =>
    apply (singleton _ nodup d).mpr
    simp [mem,hit,eq_comm]

private theorem gather (xs : List α) (base : σ) (add : σ → α → σ)
    (query : σ → List β) (pick : α → Option β)
    (each : ∀ s a, query (add s a) = (pick a).toList ++ query s) :
    query (xs.foldl add base) = (xs.filterMap pick).reverse ++ query base := by
  induction xs generalizing base with
  | nil => simp
  | cons a xs ih =>
    rw [List.foldl_cons,ih,each]
    cases h : pick a <;> simp [h,List.append_assoc]

private def add (idx : TemplateIndex) (n : String) (d : DeclarationFamily) :=
  idx.insert n (d :: idx.getD n [])

private theorem collect (defs : DeclarationFamilies) (idx : TemplateIndex) (n : String) :
    (defs.fold add idx).getD n [] = (defs[n]?).toList ++ idx.getD n [] := by
  rw [HashMap.fold_eq_foldl_toList,
    gather defs.toList idx _ (fun (table : TemplateIndex) => table.getD n []) (key n),atKey]
  · cases defs[n]? <;> rfl
  · rintro s ⟨k,d⟩
    by_cases same : k = n <;> simp [add,HashMap.getD_insert,key,same]

private def entries (env : FamilyMap) (n : String) := env.toList.filterMap (fun p => p.2[n]?)

private theorem index (env : FamilyMap) (n : String) : (templateIndex env).getD n [] = (entries env n).reverse := by
  unfold templateIndex
  rw [HashMap.fold_eq_foldl_toList,gather env.toList ({} : TemplateIndex) _ (fun table => table.getD n []) (fun p => p.2[n]?)]
  · simp [entries]
  · intro idx p; exact collect p.2 idx n

private theorem offered {f : Files} (h : f.availableFamilies = .ok env) (n : String)
    (entry : String × DeclarationFamilies) (member : entry ∈ env.toList) (hit : entry.2[n]? = some d) :
    Offers f n entry.1 d := by
  exact ⟨entry.2,(available_iff h).mp (HashMap.mem_toList_iff_getElem?_eq_some.mp member),hit⟩

private theorem owner (h : Offers f n file d) : d.file = file := by
  obtain ⟨_,_,src⟩ := h.origin
  exact src.parameters.1

private theorem member {f : Files} (h : f.availableFamilies = .ok env) :
    d ∈ entries env n ↔ Offers f n d.file d := by
  constructor
  · intro mem
    obtain ⟨entry,mem,hit⟩ := List.mem_filterMap.mp mem
    have src := offered h n entry mem hit
    rw [owner src]; exact src
  · rintro ⟨defs,read,hit⟩
    exact List.mem_filterMap.mpr ⟨(d.file,defs),HashMap.mem_toList_iff_getElem?_eq_some.mpr ((available_iff h).mpr read),hit⟩

private theorem distinct {f : Files} (h : f.availableFamilies = .ok env) (n : String) :
    (entries env n).Nodup := by
  let different := fun (a b : String × DeclarationFamilies) =>
    ∀ x ∈ a.2[n]?, ∀ y ∈ b.2[n]?, x ≠ y
  have keys : env.toList.Pairwise different := by
    refine List.Pairwise.imp_of_mem ?_ HashMap.distinct_keys_toList
    intro a b ma mb diff x xa y yb eq
    have ha := owner (offered h n a ma xa)
    have hb := owner (offered h n b mb yb)
    simp [←ha,←hb,eq] at diff
  exact List.Pairwise.filterMap _ (fun _ _ h => h) keys

def Reexported (files : Files) (file origin : String) : Bool :=
  origin != file && files.publicImports.reexports (files.dependencies.getD file []) origin

def Inherited (files : Files) (file n : String) (d : DeclarationFamily) :=
  Offers files n d.file d ∧ Reexported files file d.file

def Published (files : Files) (file n : String) (d : DeclarationFamily) :=
  Inherited files file n d ∧ ∀ x, Inherited files file n x → x = d

private theorem provider (env : PublishedTemplates) :
    env.lookup? name = some d ↔ env.providers name = [d] := by
  unfold PublishedTemplates.lookup?
  cases env.providers name with
  | nil => simp
  | cons a xs => cases xs <;> simp

theorem published_iff {files : Files} (table : files.availableFamilies = .ok env) :
    (files.publishedTemplates env (Thunk.mk fun _ => files.publicImports) file).lookup? n = some d ↔
      Published files file n d := by
  let pick := fun (d : DeclarationFamily) => Reexported files file d.file
  rw [provider]
  change ((templateIndex env).getD n []).filter pick = [d] ↔ _
  rw [index,List.filter_reverse,List.reverse_eq_iff,show [d].reverse = [d] from rfl,
    singleton _ (List.Pairwise.filter pick (distinct table n))]
  simp [Published,Inherited,List.mem_filter,pick,member table]

def Visible (files : Files) (file n : String) := Prefer (Imported files file n) (Published files file n)

theorem imported_iff {files : Files} (table : files.availableFamilies = .ok env) :
    (files.importedFamilies env file).lookup? n = some d ↔ Visible files file n d := by
  unfold Files.importedFamilies TemplateScope.lookup?
  rw [choose]
  simp only [Visible,Prefer,direct_iff table,published_iff table]

def Accessible (files : Files) (file origin : String) :=
  origin ∈ files.dependencies.getD file [] ∨ Reexported files file origin

theorem Visible.source (h : Visible files file n d) :
    Accessible files file d.file ∧ ∃ text, (d.file,text) ∈ files.texts ∧ Collection.Origin d.file text n d := by
  rcases h with direct | ⟨_,⟨offer,via⟩,_⟩
  · exact ⟨.inl direct.source.1,direct.source.2⟩
  · exact ⟨.inr via,offer.origin⟩

end ViveProofs.Parser.Family.Scope
