-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.Manifest.Declarations
import ViveProofs.Effects.Package.Catalog

/-! Finishing a module adds only named private resource finalizers.
    The publication order follows their declaration order. -/
namespace ViveProofs.Effects.Package.Manifest
open Vive.Surface
open Vive.Surface.Package
open Vive.Surface.Package.Manifest (finalizerNames addFinalizer finalizers complete)
open Vive.Core.Result (bind_ok)

def Hidden (names : Std.HashSet String) (m out : Interface) :=
  ∃ fs : List Member, Catalog.Extends m (fs.map Catalog.Entry.member) out ∧
    out.privateFinalizers.toList = m.privateFinalizers.toList ++ fs.map (·.name.text) ∧
    ∀ f ∈ fs, f.public = false ∧ f.name.text ∈ names

theorem Hidden.refl : Hidden names m m := ⟨[],.refl m,by simp,by simp⟩

theorem Hidden.trans (first : Hidden names m mid) (second : Hidden names mid out) : Hidden names m out := by
  obtain ⟨xs,grows,keys,private_⟩ := first
  obtain ⟨ys,extends_,more,labels⟩ := second
  exact ⟨xs++ys,by simpa using grows.append extends_,by simp [more,keys],
    fun f mem => (List.mem_append.mp mem).elim (private_ f) (labels f)⟩

theorem Hidden.public {f : Member} {k : String} (h : Hidden names m out) (pub : f.public = true) :
    out.members[k]? = some f ↔ m.members[k]? = some f := by
  obtain ⟨xs,extent,_,private_⟩ := h
  rw [extent.member]
  refine or_iff_left_of_imp ?_
  rintro ⟨hit,_⟩
  obtain ⟨_,mem,eq⟩ := List.mem_map.mp hit
  cases Catalog.Entry.member.inj eq
  cases (private_ _ mem).1.symm.trans pub

private theorem registered (m : Interface) (name : String) (entry : ∃ f, m.members[name]? = some f ∧ f.public = false) :
    Catalog.Extends m [] {m with privateFinalizers := m.privateFinalizers.push name} := by
  refine Catalog.untouched rfl rfl (fun _ => rfl) (fun ok => ⟨ok.1,?_⟩)
  intro n mem
  rcases Array.mem_push.mp mem with old|eq
  · exact ok.2 n old
  · subst n; exact entry

theorem added (read : addFinalizer names path m d = .ok out) : Hidden names m out := by
  unfold addFinalizer at read
  by_cases enabled : names.contains d.name.text && !m.members.contains d.name.text <;>
    simp only [enabled,Bool.false_eq_true,↓reduceIte,pure_bind] at read
  · split at read
    · rename_i fn val
      split at read <;> try contradiction
      rename_i ret eq
      obtain ⟨mid,ins,read⟩ := bind_ok read
      cases read
      let f : Member := ⟨d.name,false,fn.params,ret,fn.effects.getD #[],fn.exits⟩
      have extent := Catalog.inserted ins
      have prior := (Signatures.Loading.inserted ins).2.2.2
      have requested : d.name.text ∈ names := Std.HashSet.mem_iff_contains.mpr (Bool.and_eq_true_iff.mp enabled).1
      have hidden := registered mid d.name.text ⟨f,by simp [prior,f],rfl⟩
      exact ⟨[f],extent.append hidden,by simp [prior,f],by simp [f,requested]⟩
    · cases read; exact .refl
  · cases read; exact .refl

private theorem fold {arr : Array α} {action : Interface → α → Result Interface}
    (update : ∀ m x out, action m x = .ok out → Hidden names m out)
    (run : arr.foldlM action base = .ok out) : Hidden names base out := by
  rw [←Array.foldlM_toList] at run
  generalize arr.toList = xs at run
  induction xs generalizing base with
  | nil => cases run; exact .refl
  | cons x xs ih =>
    obtain ⟨_,done_,more⟩ := bind_ok run
    exact (update _ _ _ done_).trans (ih more)

theorem finalize (read : finalizers names m file = .ok out) : Hidden names m out := by
  unfold finalizers at read
  by_cases skip : file.module != m.name <;> simp only [skip,Bool.false_eq_true,↓reduceIte,pure_bind] at read
  · cases read; exact .refl
  split at read
  · exact fold (fun _ _ _ step => added step) read
  · cases read; exact .refl

theorem completed (done_ : complete m files = .ok out) : Hidden (finalizerNames m) m out := by
  unfold complete at done_
  by_cases blank : (finalizerNames m).isEmpty <;> simp only [blank,Bool.false_eq_true,↓reduceIte,pure_bind] at done_
  · obtain ⟨_,_,done_⟩ := bind_ok done_
    cases done_; exact .refl
  · obtain ⟨_,read,done_⟩ := bind_ok done_
    obtain ⟨_,_,done_⟩ := bind_ok done_
    cases done_
    exact fold (fun _ _ _ step => finalize step) read

end ViveProofs.Effects.Package.Manifest
