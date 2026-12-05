-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Resolution.Publication

/-! A method binding in a source-built library has a finite derivation.
    Each dependency step records the actual name translation and the
    key published by that image. Its origin is a scoped source binding. -/
namespace ViveProofs.Packages.Resolution
open Vive.Core Vive.Compiler.Package

abbrev Sources := List (List Vive.Source.Module)

inductive Trace (inputs : Sources) : Vive.Compiler.Package.Unit → String → Binding → Prop where
  | here (c : Contribution modules deps img) (own : modules ∈ inputs)
      (declared : Derived c.source.program c.bodies.sourceScope c.source.program.bindings n i)
      (fresh : ¬Claimed (c.lib.methods.lookup (relocate c.bodies n)) (i.rename (relocate c.bodies))) :
      Trace inputs img (relocate c.bodies n) (i.rename (relocate c.bodies))
  | via (c : Contribution modules deps img) (own : modules ∈ inputs)
      (path : Trace inputs dep n i) (used : dep ∈ deps)
      (fresh : ¬Claimed (c.lib.methods.lookup (relocate c.bodies n)) (i.rename (relocate c.bodies))) :
      Trace inputs img (relocate c.bodies n) (i.rename (relocate c.bodies))
  | transfer (path : Trace inputs prev n i) (same : img.methods = prev.methods) : Trace inputs img n i

theorem Trace.published (h : Trace inputs img n i) : Published img.methods n i := by
  induction h with
  | here c _ own fresh => exact (c.issued).mpr ⟨⟨_,_,.inl own,rfl,rfl⟩,fresh⟩
  | via c _ _ m fresh ih => exact (c.issued).mpr ⟨⟨_,_,.inr ⟨_,m,ih⟩,rfl,rfl⟩,fresh⟩
  | transfer _ same ih => rwa [same]

private theorem rename_twice (b : Binding) (f g : String → String) : (b.rename f).rename g = b.rename (g ∘ f) := by
  cases b <;> rfl

/-- The original declaration, its lexical scope, and the types and
    names transported from this binding to the requested image. -/
def Origin (inputs : Sources) (name : String) (item : Binding) :=
  ∃ modules ∈ inputs, ∃ deps img, ∃ c : Contribution modules deps img, ∃ b ∈ c.source.program.bindings,
    ∃ key before m dest f, Authorizes c.source.program.records c.bodies.sourceScope b key before m dest ∧
      name = f key ∧ item = before.rename f

theorem Trace.origin (h : Trace inputs img n i) : Origin inputs n i := by
  induction h with
  | here c own decl _ =>
    obtain ⟨b,member,m,d,rule⟩ := decl
    exact ⟨_,own,_,_,c,b,member,_,_,m,d,relocate c.bodies,rule,rfl,rfl⟩
  | via c _ _ _ _ ih =>
    obtain ⟨_,src,_,_,prev,b,m,name,item,M,D,f,rule,rfl,rfl⟩ := ih
    exact ⟨_,src,_,_,prev,b,m,name,item,M,D,relocate c.bodies ∘ f,rule,rfl,rename_twice _ _ _⟩
  | transfer _ _ ih => exact ih

/-- An input set is grounded when every published binding has a source
    derivation. It may contain repeated, reordered, or refreshed images. -/
def Grounded (inputs : Sources) (units : Images) := ∀ u ∈ units, ∀ n i, Published u.methods n i → Trace inputs u n i

theorem Grounded.empty (inputs : Sources) : Grounded inputs [] := by simp [Grounded]

theorem Grounded.subset (base : Grounded inputs units) (sub : deps ⊆ units) : Grounded inputs deps :=
  fun _ used => base _ (sub used)

theorem Grounded.admit (base : Grounded inputs units) (used : deps ⊆ units) (src : modules ∈ inputs)
    (ok : Vive.Compiler.Package.admit identity modules deps prev origins hidden refine_ edits symbols = .ok product) :
    Grounded inputs (product.image :: units) := by
  intro u present n i pub
  rcases List.mem_cons.mp present with rfl | m
  · obtain ⟨c⟩ := admitted ok
    obtain ⟨⟨key,item,decl | ⟨dep,m,read⟩,rfl,rfl⟩,fresh⟩ := c.issued.mp pub
    · exact .here c src decl fresh
    · exact .via c src (base dep (used m) _ _ read) m fresh
  exact base u m n i pub

theorem Grounded.refresh (base : Grounded inputs units) (prev : img ∈ units)
    (ok : Vive.Compiler.Package.refresh img deps = .ok new) : Grounded inputs (new :: units) := by
  obtain ⟨_,_,ok⟩ := Result.bind_ok ok
  obtain ⟨_,_,ok⟩ := Result.bind_ok ok
  cases ok
  intro u m n i pub
  rcases List.mem_cons.mp m with rfl | mem
  · exact .transfer (base _ prev n i pub) rfl
  exact base u mem n i pub

theorem Grounded.linked (base : Grounded inputs units) (hit : link units = .ok graph) :
    Stored (get graph.methods n) i ↔ ∃ u ∈ units, Trace inputs u n i := by
  rw [binding_iff hit]
  constructor
  · rintro ⟨u,m,own⟩; exact ⟨u,m,base _ m _ _ own⟩
  · rintro ⟨u,m,path⟩; exact ⟨u,m,path.published⟩

def Binding.HasTypes : Binding → Prop
  | .tuple ts _ => ts ≠ []
  | _ => True

theorem Binding.renamed_types (i : Binding) (f : String → String) : (i.rename f).HasTypes ↔ i.HasTypes := by
  cases i <;> rfl

theorem Local.hasTypes (h : Local p scope b n i) : i.HasTypes := by
  cases i with
  | tuple => exact h.nonempty
  | receiver | family => trivial

theorem Origin.hasTypes (h : Origin inputs n item) : item.HasTypes := by
  obtain ⟨_,_,_,_,c,b,_,name,i,_,_,_,auth,_,rfl⟩ := h
  rw [Binding.renamed_types]
  exact Local.hasTypes (p := c.source.program) ⟨_,_,auth⟩

theorem Trace.widen (h : Trace inputs img n i) (sub : inputs ⊆ more) : Trace more img n i := by
  induction h with
  | here c owned decl fresh => exact .here c (sub owned) decl fresh
  | via c owned _ used fresh ih => exact .via c (sub owned) ih used fresh
  | transfer _ same ih => exact .transfer ih same

theorem Grounded.extend (prior : Grounded inputs units) (used : deps ⊆ units)
    (ran : Vive.Compiler.Package.admit identity modules deps prev origins hidden refine_ edits symbols = .ok product) :
    Grounded (modules :: inputs) (product.image :: units) := by
  apply Grounded.admit _ used List.mem_cons_self ran
  exact fun _ m _ _ pub => (prior _ m _ _ pub).widen fun {_} h => List.mem_cons_of_mem _ h

theorem Grounded.combine (left : Grounded as xs) (right : Grounded bs ys) : Grounded (as ++ bs) (xs ++ ys) := by
  intro _ h _ _ pub
  rcases List.mem_append.mp h with h | h
  · exact (left _ h _ _ pub).widen fun {_} m => List.mem_append_left _ m
  · exact (right _ h _ _ pub).widen fun {_} m => List.mem_append_right _ m

end ViveProofs.Packages.Resolution
