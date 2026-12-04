-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Manifest.Inventory
import ViveProofs.Inference.Package.Nominal.Names
import ViveProofs.Packages.Enumeration

/-! Only declarations of domains, records, sums and resources
    enter the type-unit supplement. Every linked callable belongs
    to the explicitly selected source prefix. -/
namespace ViveProofs.Effects.Package.Grants
open Vive.Surface Vive.Surface.Package
open Inference.Package.Nominal (tables decoded)
open Std (HashMap)
open Vive.Core.Result (bind_ok)
open Catalog (nominal)

def Data (s : Scope) := ∀ m, Known s m → ∀ (k : String) d, m.types[k]? = some d → nominal d.value

private theorem tagged {f : String → Lean.Json → Result DeclValue} {arr : Array Lean.Json}
    (h : (match arr with | #[.str label,fields] => f label fields | _ => .error msg) = .ok v) :
    ∃ label fields, f label fields = .ok v := by
  rcases arr with ⟨_ | ⟨a,_ | ⟨b,_ | _⟩⟩⟩ <;> try contradiction
  cases a <;> try contradiction
  exact ⟨_,_,h⟩

private theorem domain {bounds : Array Int} (h : (match bounds with
    | #[lo,hi] => pure (DeclValue.domain lo hi)
    | _ => throw "invalid domain bounds") = (.ok v : Result DeclValue)) : nominal v := by
  rcases bounds with ⟨_ | ⟨a,_ | ⟨b,_ | _⟩⟩⟩ <;> try contradiction
  change Except.ok (DeclValue.domain a b) = .ok v at h
  cases h
  rfl

private theorem value (h : typeDeclFrom j = .ok v) : nominal v := by
  unfold typeDeclFrom at h
  obtain ⟨arr,_,h⟩ := bind_ok h
  obtain ⟨_,_,run⟩ := tagged h
  split at run <;> try contradiction
  · obtain ⟨_,_,run⟩ := bind_ok run
    exact domain run
  all_goals
    repeat' obtain ⟨_,_,run⟩ := bind_ok run
    cases run
    rfl

private theorem archived (pass : Interface.fromApi j = .ok m) {k : String} (slot : m.types[k]? = some d) : nominal d.value := by
  obtain ⟨_,_,read⟩ := (tables pass).types
  obtain ⟨_,found⟩ := decoded read slot
  obtain ⟨_,shape,done_⟩ := bind_ok found
  cases done_
  exact value shape

theorem data {M : Type → Type} [Monad M] [MonadExceptOf IO.Error M] {o : Manifest.Observation M} {trace : Manifest.Trace M}
    (cap : Manifest.Captured o pkg ordinary specs docs trace i) : Data i.scope := by
  intro m known k d hit
  by_cases found : m.origin ∈ (Manifest.Inventory.mk pkg specs docs).owned
  · obtain ⟨_,_,_,list_⟩ := Inference.Package.Nominal.sources cap (cap.local_ known found)
    exact ((list_ k d).mp hit).2.1
  obtain ⟨_,_,load⟩ := (cap.external_iff found).mp known
  exact archived load hit

private theorem mapped (src : nominal d.value) (run : resolveTypeDecl ctx d = .ok out) : nominal out.value := by
  unfold resolveTypeDecl at run
  cases eq : d.value <;> simp only [eq,pure_bind] at run <;> simp [nominal,eq] at src
  all_goals
    repeat' obtain ⟨_,_,run⟩ := bind_ok run
    cases run
    rfl

private theorem typed (src : Data s) (known : Known s m) (run : typeUnit s m = .ok u) (hit : d ∈ u.declarations) : nominal d.value := by
  unfold typeUnit at run
  obtain ⟨decls,all_,ret⟩ := bind_ok run
  cases ret
  have seen : d ∈ decls := by simpa using hit
  obtain ⟨⟨k,raw⟩,slot,ok⟩ := (Packages.mapM_iff all_).mp seen
  exact mapped (src m known k raw (HashMap.mem_toList_iff_getElem?_eq_some.mp slot)) ok

private def step (s : Scope) (v : String × Interface) (arr : Forwarding.Units) : Result (ForInStep Forwarding.Units) := do
  return .yield <| arr.push (v.2.path,← typeUnit s v.2)

private theorem collect (vs : List (String × Interface)) (ok : forIn vs init (step s) = .ok out) (mem : (p,u) ∈ out) :
    (p,u) ∈ init ∨ ∃ v ∈ vs, typeUnit s v.2 = .ok u := by
  induction vs generalizing init with
  | nil => cases ok; exact .inl mem
  | cons v vs ih =>
    rw [List.forIn_cons] at ok
    obtain ⟨_,one,rest⟩ := bind_ok ok
    obtain ⟨m,run,result⟩ := bind_ok one
    cases result
    rcases ih rest with prev|⟨owner,hit,record⟩
    · rcases Array.mem_push.mp prev with old|e
      · exact .inl old
      · exact .inr ⟨v,.head _,(Prod.mk.inj e).2.symm ▸ run⟩
    · exact .inr ⟨owner,.tail _ hit,record⟩

theorem imported (coh : Coherent s) (ok : ImportedTypes.load s = .ok out) (mem : (p,u) ∈ out.units) :
    ∃ m, Known s m ∧ typeUnit s m = .ok u := by
  unfold ImportedTypes.load at ok
  obtain ⟨units,entries,ok⟩ := bind_ok ok
  obtain ⟨_,_,ok⟩ := bind_ok ok
  obtain ⟨_,_,ok⟩ := bind_ok ok
  cases ok
  rw [HashMap.forIn_eq_forIn_toList] at entries
  change forIn s.modules.toList #[] (step s) = .ok units at entries
  rcases collect _ entries mem with empty|⟨⟨k,m⟩,slot,run⟩
  · simp at empty
  have hit := HashMap.mem_toList_iff_getElem?_eq_some.mp slot
  rw [coh.origin k m hit] at hit
  exact ⟨m,hit,run⟩

theorem supplement (src : Data s) (coh : Coherent s) (ok : ImportedTypes.load s = .ok out)
    (has : Physical.Present (CheckedSources.supplement out.units keys) p d) : nominal d.value := by
  obtain ⟨_,unit,decl⟩ := has
  unfold CheckedSources.supplement at unit
  obtain ⟨⟨q,u⟩,found,made⟩ := Array.mem_filterMap.mp unit
  dsimp only at made
  split at made <;> try contradiction
  cases made
  obtain ⟨m,known,read⟩ := imported coh ok found
  exact typed src known read (Array.mem_filter.mp decl).1

theorem authored (src : Data s) (coh : Coherent s) (ok : ImportedTypes.load s = .ok hdr)
    (has : Physical.Present (Preparation.augmented source hdr) p d) (proc : d.value = .function fn) : Physical.Present source p d := by
  obtain ⟨u,unit,mem⟩ := has
  rcases Array.mem_append.mp unit with here|added
  · exact ⟨u,here,mem⟩
  have shape := supplement src coh ok ⟨u,added,mem⟩
  simp [nominal,proc] at shape

end ViveProofs.Effects.Package.Grants
