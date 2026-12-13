-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Parser

/-!
# Origin of a parsed worker

A symbol resolves in an emitted worker family or in a declaration
containing generated recursive cleanup helpers. The same preprocessing
profile selects the raw text and its C type environment.
-/
namespace Vive.C.Service.Body.Parser

def Declared (u : C.TranslationUnit) (p : Vive.C.Service.Profile) (w : Function) :=
  (∃ text ∈ u.definitions, ∃ fs, family text (catalogOfUnit u p) p = some fs ∧ w ∈ fs) ∨
  (∃ text ∈ u.declarations, ∃ ts, lex text p = some ts ∧ w ∈ Recursive.helpers (catalogOfUnit u p) ts)

private theorem workerMember (m : w ∈ ((select u p).definitions.flatMap
    (fun text => (selectedFamily (catalogOfUnit u p) text).getD []))) : Declared u p w := by
  obtain ⟨t,h,mem⟩ := List.mem_flatMap.mp m
  obtain ⟨raw,found,src⟩ := List.mem_filterMap.mp h
  cases eq : selectedFamily (catalogOfUnit u p) t with
  | none => simp [eq] at mem
  | some fs =>
    simp only [eq,Option.getD_some] at mem
    exact .inl ⟨raw,found,fs,by simpa [family,src] using eq,mem⟩

private theorem helperMember (m : w ∈ ((select u p).declarations.flatMap
    (fun text => (tokens text).elim [] (Recursive.helpers (catalogOfUnit u p))))) : Declared u p w := by
  obtain ⟨t,h,mem⟩ := List.mem_flatMap.mp m
  obtain ⟨raw,found,src⟩ := List.mem_filterMap.mp h
  cases eq : tokens t with
  | none => simp [eq] at mem
  | some ts =>
    exact .inr ⟨raw,found,ts,by simp [lex,src,eq],by simpa [eq] using mem⟩

def bindCleanup (u : C.TranslationUnit) (w : Function) := if hasWalker u then Recursive.link w else w

theorem translation_found (h : find? (translationAt u p) name = some f) :
    f.symbol = name ∧ ∃ w, Declared u p w ∧ bindCleanup u w = f := by
  refine ⟨by simpa using List.find?_some h,?_⟩
  have m := List.mem_of_find?_eq_some h
  unfold translationAt compile compileWith linkWorkers at m
  cases walker : hasWalker u
  · simp only [walker,Bool.false_eq_true,↓reduceIte] at m
    exact ⟨f,workerMember m,by simp [bindCleanup,walker]⟩
  · simp only [walker,↓reduceIte] at m
    obtain ⟨w,m,fn⟩ := List.mem_map.mp m
    refine ⟨w,?_,by simpa [bindCleanup,walker] using fn⟩
    rcases List.mem_append.mp m with m|m
    · exact workerMember m
    · exact helperMember m

end Vive.C.Service.Body.Parser
