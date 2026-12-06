-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Import.Grammar
import ViveProofs.CoreSyntax.Header.Names

/-! Each name on a sibling-import row contributes one unqualified file
    at that row, in the order written, including repeated names. -/
namespace ViveProofs.CoreSyntax.Import
open Vive.Source (FileImport siblingImports? lineTokens)
open Vive.Source.Rows (Row)

def Stems (names : List String) := names ≠ [] ∧ ∀ n ∈ names, Header.Name n

def sibling (line : Nat) (stem : String) : FileImport := ⟨stem ++ ".vive",none,line⟩

def Group (line : Nat) (ws : List String) (deps : List FileImport) :=
  ∃ names, ws = "imports" :: names ∧ Stems names ∧ deps = names.map (sibling line)

theorem group_iff (r : Row) : (siblingImports? r).map Array.toList = some deps ↔
    Group r.number (lineTokens r.slice) deps := by
  unfold siblingImports? Group
  generalize lineTokens r.slice = ws
  cases ws with
  | nil => simp
  | cons head names =>
    by_cases h : head = "imports"
    · subst head
      cases names with
      | nil => simp [Stems]
      | cons first rest =>
        have ok (ns : List String) : ns.all (fun n => Vive.Identifier.valid n true) ↔
            ∀ n ∈ ns, Header.Name n := by simp [Header.Name,Grammar.Lexical.name_iff]
        have valid : Stems (first::rest) ↔ (first::rest).all (fun n => Vive.Identifier.valid n true) := by
          simp only [Stems,List.cons_ne_nil,ne_eq,not_false_eq_true,true_and,ok]
        simp only [List.cons.injEq,true_and,exists_eq_left']
        rw [valid]
        split
        · rename_i h
          change some ((first::rest).toArray.map (sibling r.number)).toList = some deps ↔ _
          simp only [h,true_and,Option.some.injEq,Array.toList_map,List.toList_toArray]
          exact eq_comm
        · rename_i h
          change none = some deps ↔ _
          simp only [h,reduceCtorEq,false_and]
    · simp [h]

theorem Group.number (h : Group line ws deps) (mem : d ∈ deps) : d.line = line := by
  obtain ⟨_,_,_,rfl⟩ := h
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
  rfl

theorem Group.direct (h : Group line ws deps) (mem : d ∈ deps) :
    Form line ["import",d.name] d := by
  obtain ⟨_,_,_,rfl⟩ := h
  obtain ⟨stem,_,rfl⟩ := List.mem_map.mp mem
  exact .direct (.inl ⟨stem.toList,by simp [sibling]⟩)

end ViveProofs.CoreSyntax.Import
