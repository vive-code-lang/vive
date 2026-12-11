-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Frame.Linked.Inert
import Vive.Source.FileNames

/-! Frame headers and checked clause rows are fixed points of
    lexical module-name substitution. Renaming a procedure's name
    also keeps its declaration kind. -/
namespace ViveProofs.CoreSyntax.Schemas.Linked
open Vive.Source (Declaration Module FileNames)

/-- Even a private procedure keeps its defining symbol when file paths
    supply other declarations of the same spelling. -/
theorem local_target (names : FileNames) {unit : Module} (at_ : d ∈ unit.declarations.toList)
    (declared : d.procedure = some p) :
    (names.inModule unit).symbol (Vive.Source.Targets.name p.name) =
      names.declarationSymbol (Vive.Source.Targets.name p.name) := by
  let n := Vive.Source.Targets.name p.name
  let owns := fun (d : Declaration) => d.procedure.any fun q => Vive.Source.Targets.name q.name == n
  let step := fun (ns : FileNames) (d : Declaration) =>
    match d.procedure with
    | none => ns
    | some q => ns.shadow (Vive.Source.Targets.name q.name)
  have walk (ds : List Declaration) (ns : FileNames) :
      (ds.foldl step ns).procedures = ns.procedures ∧
      (ds.foldl step ns).opened[n]? = if ds.any owns then none else ns.opened[n]? := by
    induction ds generalizing ns with
    | nil => simp
    | cons d ds ih =>
      obtain ⟨kept,entries⟩ := ih (step ns d)
      rw [List.foldl_cons,kept,entries,List.any_cons]
      cases hit : d.procedure with
      | none => simp [step,owns,hit]
      | some q =>
        simp only [step,owns,hit,Option.any_some,FileNames.shadow,Std.HashMap.getElem?_erase]
        cases ds.any owns <;> simp
  have absent : (names.inModule unit).procedures = names.procedures ∧
      (names.inModule unit).opened[n]? = none := by
    unfold FileNames.inModule
    split
    · exact ⟨rfl,Std.HashMap.getElem?_of_isEmpty (by assumption)⟩
    have found : unit.declarations.toList.any owns := List.any_eq_true.mpr ⟨d,at_,by simp [owns,n,declared]⟩
    simpa only [Array.foldl_toList,found,↓reduceIte,step] using walk unit.declarations.toList names
  change (names.inModule unit).symbol n = names.declarationSymbol n
  simp [FileNames.symbol,FileNames.declarationSymbol,absent.1,absent.2,Std.HashMap.getD_eq_getD_getElem?]

def Framed (words : List String) := ∃ n fields, Heading n fields words

private theorem restore {ws : List String} (key : k = "proc" ∨ k = "method")
    (after_ : Framed (ws.set (ws.idxOf k+1) replacement)) : Framed ws := by
  obtain ⟨n,fields,form⟩ := after_
  cases ws with
  | nil => simp [Heading] at form
  | cons a tail =>
    change Heading n fields (a :: tail.set ((a::tail).idxOf k) replacement) at form
    rcases form with h | h
    · obtain ⟨rfl,more⟩ := List.cons.inj h
      cases tail with
      | nil => simp at more
      | cons x xs => exact ⟨x,xs,.inl rfl⟩
    · obtain ⟨rfl,more⟩ := List.cons.inj h
      have old : ("policy" == k) = false := by rcases key with rfl | rfl <;> decide
      rw [List.idxOf_cons,old] at more
      cases tail with
      | nil => simp at more
      | cons b bs =>
        change b :: bs.set _ _ = "frame" :: n :: fields at more
        obtain ⟨rfl,more⟩ := List.cons.inj more
        cases bs with
        | nil => simp at more
        | cons x xs => exact ⟨x,xs,.inr rfl⟩

theorem renamed (d : Declaration) (h : Framed (d.renameProcedure sym).header.words) : Framed d.header.words :=
  restore (by split <;> simp) h

theorem Framed.block {d : Declaration} (h : Framed d.header.words) : File.FrameBlock d := by
  obtain ⟨n,fields,form | form⟩ := h <;> exact ⟨n,fields,by simp [Declaration.words,form]⟩

theorem framed (spec : Declared path d f) : Framed d.header.words := by
  obtain ⟨fs,form,vis,_⟩ := spec
  exact ⟨_,_,heading form vis⟩

def UntypedFrames (m : Module) := ∀ d ∈ m.declarations.toList, File.FrameBlock d → d.procedure = none

theorem member (input : UntypedFrames m) (names : FileNames) (has : d ∈ (names.link m).declarations.toList)
    (spec : Declared path d f) : d ∈ m.declarations.toList := by
  have form := framed spec
  simp only [FileNames.link,Id.run,pure,bind,Id.instMonad,Array.toList_map] at has
  obtain ⟨raw,mem,eq⟩ := List.mem_map.mp has
  split at eq
  · rw [←eq] at form
    obtain ⟨_,_,imp | imp⟩ := form <;> have bad := (List.cons.inj imp).1 <;> simp at bad
  split at eq
  · rename_i p parsed
    rw [←eq] at form
    split at form
    · have blk : Framed raw.header.words := form
      rw [input raw mem blk.block] at parsed
      cases parsed
    · have blk := renamed raw form
      rw [input raw mem blk.block] at parsed
      cases parsed
  · let fn : String → Id String := pure ∘ (names.inModule m).symbol
    change {raw with header := rename fn raw.header,body := raw.body.map (rename fn)} = d at eq
    obtain ⟨hdr,body⟩ := metadata spec
    rw [←eq] at hdr body
    have same : rename fn raw.header = raw.header := line hdr
    have all : raw.body.map (rename fn) = raw.body := lines body
    rw [same,all] at eq
    exact eq ▸ mem

end ViveProofs.CoreSyntax.Schemas.Linked

