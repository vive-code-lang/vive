-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Import.Grammar
import ViveProofs.CoreSyntax.Header.Names

/-! Each directive contributes the indicated files in order, preserving
    the line and public visibility of every dependency. -/
namespace ViveProofs.CoreSyntax.Import
open Vive.Source (FileImport fileGroup? lineTokens)
open Vive.Source.Rows (Row)

def GroupNames (names : List String) := names ≠ [] ∧ ∀ n ∈ names, Header.Name n ∨ Path n

def groupFile (line : Nat) (kind : Vive.Source.ImportKind) (name : String) : FileImport :=
  ⟨if name.endsWith ".vive" then name else name ++ ".vive",none,line,kind⟩

inductive Group (line : Nat) : List String → List FileImport → Prop where
  | plain (valid : GroupNames names) : Group line ("imports" :: names) (names.map (groupFile line .plain))
  | provider (valid : GroupNames names) : Group line ("providers" :: names) (names.map (groupFile line .provider))
  | public_ (valid : GroupNames names) : Group line ("pub" :: "imports" :: names) (names.map (groupFile line .publish))
  | file (valid : Path path) : Group line ["pub","import",path] [⟨path,none,line,.publish⟩]

private theorem groupNames_iff : (FileImport.group? n vis names).map Array.toList = some deps ↔
    GroupNames names ∧ deps = names.map (groupFile n vis) := by
  have valid : (!names.isEmpty && names.all (fun n => Vive.Identifier.valid n true || FileImport.isPath n)) ↔ GroupNames names := by
    simp [GroupNames,Header.Name,Grammar.Lexical.name_iff,FileImport.isPath,←path_iff]
  unfold FileImport.group?
  split
  · rename_i h
    change some (names.toArray.map (groupFile n vis)).toList = some deps ↔ _
    simp only [valid.mp h,true_and,Option.some.injEq,Array.toList_map,List.toList_toArray]
    exact eq_comm
  · rename_i h
    simp [←valid,h]

def WrittenGroup (line : Nat) (raw : List String) (deps : List FileImport) :=
  Decoded raw (fun words => Group line words deps)

theorem group_iff (r : Row) : (fileGroup? r).map Array.toList = some deps ↔
    WrittenGroup r.number (lineTokens r.slice) deps := by
  unfold fileGroup? WrittenGroup Decoded
  cases Vive.Source.PathLiteral.read (lineTokens r.slice)
  case error => simp [Except.toOption]
  rename_i ws
  simp only [Except.toOption,bind,Option.bind,Except.ok.injEq,exists_eq_left']
  constructor
  · intro h
    split at h
    · obtain ⟨ok,rfl⟩ := groupNames_iff.mp h
      exact .plain ok
    · obtain ⟨ok,rfl⟩ := groupNames_iff.mp h
      exact .provider ok
    · obtain ⟨ok,rfl⟩ := groupNames_iff.mp h
      exact .public_ ok
    · simp [FileImport.parse?,FileImport.isPath] at h
      obtain ⟨path,rfl⟩ := h
      exact .file ((path_iff _).mp (Bool.or_eq_true_iff.mpr path))
    · cases h
  · intro h
    cases h with
    | plain ok | provider ok => exact groupNames_iff.mpr ⟨ok,rfl⟩
    | public_ ok => exact groupNames_iff.mpr ⟨ok,rfl⟩
    | file ok => simp [FileImport.parse?,FileImport.isPath,(path_iff _).mpr ok]

theorem Group.number (h : Group line ws deps) (mem : d ∈ deps) : d.line = line := by
  cases h with
  | file _ => rw [List.mem_singleton.mp mem]
  | plain _ | public_ _ | provider _ =>
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
    rfl

theorem Group.direct (h : Group line ws deps) (mem : d ∈ deps) :
    Form line ["import",d.name] {d with kind := .plain} := by
  cases h with
  | file valid => rw [List.mem_singleton.mp mem]; exact .direct valid
  | plain _ | public_ _ | provider _ =>
    obtain ⟨name,_,rfl⟩ := List.mem_map.mp mem
    apply Form.direct
    unfold groupFile
    split
    · rename_i suffix
      exact .inl ((Text.endsWith_iff _ _).mp suffix)
    · exact .inl ⟨name.toList,by simp⟩

theorem Group.public_iff (h : Group line ws deps) (mem : d ∈ deps) :
    d.public_ = true ↔ ws.head? = some "pub" := by
  cases h with
  | file _ => rw [List.mem_singleton.mp mem]; simp [FileImport.public_] <;> rfl
  | plain _ | public_ _ | provider _ =>
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
    simp [groupFile,FileImport.public_] <;> rfl

theorem Group.provider_iff (h : Group line ws deps) (mem : d ∈ deps) :
    d.kind = .provider ↔ ws.head? = some "providers" := by
  cases h with
  | file _ => rw [List.mem_singleton.mp mem]; simp
  | plain _ | public_ _ | provider _ =>
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
    simp [groupFile]

end ViveProofs.CoreSyntax.Import
