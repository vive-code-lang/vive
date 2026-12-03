-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Header

namespace ViveProofs.Codes
open Vive.Surface.Frame
open Vive.Core.Result (bind_ok)

def Implicit (tokens : List String) : Prop := ∀ t ∈ tokens, t.contains '=' = false

private def series (n : Nat) : List String → List Entry
  | [] => []
  | k::xs => (k,n) :: series (n+1) xs

private theorem series_at (start : Nat) (ks : List String) :
    (k,i) ∈ series start ks ↔ ∃ j, ks[j]? = some k ∧ i = start+j := by
  induction ks generalizing start with
  | nil => simp [series]
  | cons x xs ih =>
    rw [series,List.mem_cons,ih]
    constructor
    · rintro (eq | ⟨j,hit,rfl⟩)
      · cases eq
        exact ⟨0,rfl,rfl⟩
      · exact ⟨j+1,hit,by omega⟩
    · rintro ⟨_ | j,hit,rfl⟩
      · exact .inl (by cases hit; rfl)
      · exact .inr ⟨j,hit,by omega⟩

private theorem in_order (parsed : Reads xs start raw out stop) (plain : Implicit raw) :
    out = xs ++ series start raw := by
  induction parsed with
  | done => simp [series]
  | @member t _ _ _ _ _ _ _ assign _ _ ih =>
    simp [Assigned,plain t (by simp)] at assign
    obtain ⟨rfl,rfl⟩ := assign
    simpa [series] using ih (fun t mem => plain t (List.mem_cons_of_mem _ mem))

/-- Without explicit assignments, each value is its zero-based position. -/
theorem ordinal {d : Vive.Source.Declaration} (head : d.header.words = "codes" :: f :: opts)
    (ok : Codes.add prior d = .ok out) (plain : Implicit (names d.body)) (key : String) (n : Nat) :
    lookup out f key = some n ↔ (names d.body)[n]? = some key := by
  obtain ⟨g,scope,model⟩ := family head ok
  obtain ⟨_,_,read⟩ := model.numbered
  simp only [lookup,scope,Option.bind,model.index.get,in_order read plain,List.nil_append,series_at]
  simp

end ViveProofs.Codes
