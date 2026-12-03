-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Physical.Local
import ViveProofs.Effects.Package.Implementation.Link
import ViveProofs.Effects.Package.Scope
import ViveProofs.Effects.Package.Names

/-! Local definitions have priority. A physical key absent from the
    source table may be supplied by the one module owning that key. -/
namespace ViveProofs.Effects.Package.Physical
open Vive.Surface
open Vive.Surface.Package
open Forwarding
open Resolve (Authored Declarations)
open Vive.Core.Result (bind_ok)
open Std (HashMap)

abbrev Listing := Interface × String

abbrev symbol (row : Listing) := key row.1 row.2

def Stub (s : Scope) (row : Listing) (a : Authored) :=
  external s row.1 row.2 = .ok a.decl ∧
    a.owner = owner row.1.path {name := textToken row.1.name,imports := #[],declarations := #[]}

def Source (s : Scope) (rows : List Listing) (n : String) (a : Authored) :=
  ∃ row ∈ rows, symbol row = n ∧ Stub s row a

structure Filled (s : Scope) (base : Declarations) (rows : List Listing) (out : Declarations) : Prop where
  retains : ∀ (n : String) (a : Authored), base[n]? = some a → out[n]? = some a
  origin : ∀ (n : String) (a : Authored), out[n]? = some a → base[n]? = some a ∨ Source s rows n a
  includes : ∀ row ∈ rows, ∃ a, out[symbol row]? = some a

theorem Filled.refl : Filled s base [] base := ⟨fun _ _ => id,fun _ _ pick => .inl pick,by simp⟩

theorem Filled.append (first : Filled s base xs mid) (last : Filled s mid ys out) : Filled s base (xs++ys) out := by
  refine ⟨fun n a hit => last.retains _ _ (first.retains n a hit),?_,?_⟩
  · intro n a hit
    rcases last.origin n a hit with earlier|⟨row,mem,rest⟩
    · rcases first.origin n a earlier with old|⟨row,mem,rest⟩
      · exact .inl old
      · exact .inr ⟨row,List.mem_append_left _ mem,rest⟩
    · exact .inr ⟨row,List.mem_append_right _ mem,rest⟩
  intro row mem
  rcases List.mem_append.mp mem with hit|hit
  · obtain ⟨a,pick⟩ := first.includes row hit
    exact ⟨a,last.retains _ _ pick⟩
  · exact last.includes row hit

private theorem filled_fold {xs : List α} {f : Declarations → α → Result Declarations}
    (more : α → List Listing) (pass : xs.foldlM f ds = .ok out)
    (step : ∀ a x b, f a x = .ok b → Filled s a (more x) b) : Filled s ds (xs.flatMap more) out := by
  induction xs generalizing ds with
  | nil => cases pass; exact .refl
  | cons x xs ih =>
    obtain ⟨mid,apply_,pass⟩ := bind_ok pass
    rw [List.flatMap_cons]
    exact (step ds x mid apply_).append (ih pass)

private theorem already (row : Listing) (ok : (ds : Declarations).contains (symbol row)) : Filled s ds [row] ds := by
  rw [HashMap.contains_eq_isSome_getElem?] at ok
  exact ⟨fun _ _ => id,fun _ _ => Or.inl,by simpa using Option.isSome_iff_exists.mp ok⟩

private theorem inserted (row : Listing) (fresh : ¬(ds : Declarations).contains (symbol row)) (stub : Stub s row a) :
    Filled s ds [row] (ds.insert (symbol row) a) := by
  refine ⟨?_,?_,by simp⟩
  · intro n item hit
    have different : symbol row ≠ n := by
      intro eq; apply fresh; simp [HashMap.contains_eq_isSome_getElem?,eq,hit]
    simpa [HashMap.getElem?_insert,different]
  intro n item found
  by_cases same : symbol row = n
  · subst n
    cases Option.some.inj (by simpa only [HashMap.getElem?_insert_self] using found)
    exact .inr ⟨row,.head _,rfl,stub⟩
  · exact .inl (by simpa [HashMap.getElem?_insert,same] using found)

def listing (m : Interface) := m.order.toList.map fun n => (m,n)

theorem add_module (ok : addModule s ds m = .ok out) : Filled s ds (listing m) out := by
  rw [addModule,←Array.foldlM_toList] at ok
  have h := filled_fold (s := s) (fun n => [(m,n)]) ok (by
    intro a n b step
    dsimp only at step
    split at step <;> rename_i hit
    · cases step; exact already (m,n) hit
    simp only [pure_bind] at step
    obtain ⟨_,stub,step⟩ := bind_ok step
    cases step
    exact inserted (m,n) hit ⟨stub,rfl⟩)
  simpa only [listing,List.map_eq_flatMap] using h

def imports (s : Scope) := s.modules.toList.flatMap fun (_,m) => listing m

theorem imported_iff : (m,n) ∈ imports s ↔ (∃ k : String, s.modules[k]? = some m) ∧ n ∈ m.order := by
  simp [imports,listing,HashMap.mem_toList_iff_getElem?_eq_some]

theorem filled (ok : Forwarding.declarations units s = .ok ds) : Filled s (units.foldl addUnit {}) (imports s) ds := by
  rw [Forwarding.declarations,HashMap.foldM_eq_foldlM_toList] at ok
  apply filled_fold (fun x : String × Interface => listing x.2) ok
  rintro _ ⟨_,m⟩ _ step
  exact add_module (s := s) (m := m) step

theorem local_kept (run : Forwarding.declarations units s = .ok table) (hit : local? units k = some a) :
    table[k]? = some a := (filled run).retains _ _ (by rw [local_lookup]; exact hit)

theorem provenance (run : Forwarding.declarations units s = .ok table) (n : String) (hit : table[n]? = some a) :
    local? units n = some a ∨ (local? units n = none ∧ Source s (imports s) n a) := by
  cases pick : local? units n with
  | some local_ => exact .inl ((local_kept run pick).symm.trans hit)
  | none =>
    rcases (filled run).origin n a hit with no|stub
    · rw [local_lookup,pick] at no; cases no
    · exact .inr ⟨rfl,stub⟩

theorem symbol_inj (coh : Coherent s) (a : x ∈ imports s) (b : y ∈ imports s) (eq : symbol x = symbol y) : x = y := by
  obtain ⟨m,n⟩ := x
  obtain ⟨r,k⟩ := y
  obtain ⟨⟨p,first⟩,_⟩ := imported_iff.mp a
  obtain ⟨⟨q,second⟩,_⟩ := imported_iff.mp b
  rw [coh.origin p m first] at first
  rw [coh.origin q r second] at second
  obtain ⟨rfl,rfl⟩ := same (name := n) (next := k) first second eq
  rfl

theorem imported_lookup (coh : Coherent s) (run : Forwarding.declarations units s = .ok table)
    (mem : row ∈ imports s) (fresh : local? units (symbol row) = none) :
    ∃ a, table[symbol row]? = some a ∧ Stub s row a := by
  obtain ⟨a,hit⟩ := (filled run).includes row mem
  rcases provenance run _ hit with local_|⟨_,other,seen,eq,stub⟩
  · cases fresh.symm.trans local_
  · exact ⟨a,hit,symbol_inj coh seen mem eq ▸ stub⟩

end ViveProofs.Effects.Package.Physical
