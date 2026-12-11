-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Captured.Identity
import Vive.Source.FileNames
import ViveProofs.CoreSyntax.Linked.Ordinary

/-! Locate original procedure declarations and rows before import alias substitution. -/
namespace ViveProofs.Diagnostics.Captured
open Vive.Core

open Vive.Source (Declaration Module FileNames)
open ViveProofs.CoreSyntax.Layouts (Matches)
open CoreSyntax.Linked (Physical)

private theorem plain (w : String) (ws : List String) :
    Physical (w :: ws) ↔ w = "proc" ∨ (w = "private" ∨ w = "policy") ∧ ws.head? = some "proc" := by
  constructor
  · intro h; cases h <;> simp
  · rintro (rfl|⟨h,tail⟩)
    · exact .exported
    cases ws with
    | nil => contradiction
    | cons x xs =>
      cases Option.some.inj tail
      rcases h with rfl|rfl
      · exact .local_
      · exact .policy

private theorem unchanged (w : String) (ws : List String) (ne : w ≠ k) :
    (ws.set ((w :: ws).idxOf k) name).head? = ws.head? := by
  have h : (w == k) = false := by simp [ne]
  rw [List.idxOf_cons,h]
  cases ws <;> rfl

private theorem restore {ws : List String} (key : k = "proc" ∨ k = "method")
    (now : Physical (ws.set (ws.idxOf k + 1) name)) : Physical ws := by
  cases ws with
  | nil => cases now
  | cons w ws =>
    change Physical (w :: ws.set ((w :: ws).idxOf k) name) at now
    rw [plain] at now ⊢
    rcases now with h | ⟨head,tail⟩
    · exact .inl h
    have ne : w ≠ k := by rcases head with rfl|rfl <;> rcases key with rfl|rfl <;> decide
    exact .inr ⟨head,(unchanged w ws ne).symm.trans tail⟩

private theorem renamed {d : Declaration} (h : Physical (d.renameProcedure sym).header.words) : Physical d.header.words :=
  restore (by split <;> simp) h

structure Row (initial linked : Vive.Source.Line) : Prop where
  number : linked.number = initial.number
  file : linked.file = initial.file
  kept : Same initial.words linked.words

theorem Row.refl (l : Vive.Source.Line) : Row l l := ⟨rfl,rfl,.refl _⟩

theorem Row.trans (a : Row src mid) (b : Row mid dst) : Row src dst :=
  ⟨b.number.trans a.number,b.file.trans a.file,a.kept.trans b.kept⟩

structure Body (before after_ : Declaration) : Prop where
  form : after_.procedure.isSome → Physical after_.header.words → Physical before.header.words
  header : after_.header.number = before.header.number
  file : after_.header.file = before.header.file
  lines : Matches Row before.body.toList after_.body.toList
  name : SameName before after_
  frame : after_.procedure.map (·.frame) = before.procedure.map (·.frame)

theorem Body.refl (d : Declaration) : Body d d := ⟨fun _ h => h,rfl,rfl,.refl Row.refl _,fun h => h,rfl⟩

theorem Body.rows (h : Body before after_) (i : Nat) (row : Vive.Source.Line) (hit : after_.body[i]? = some row) :
    ∃ raw, before.body[i]? = some raw ∧ Row raw row := by
  obtain ⟨r,pos,s⟩ := h.lines.index (i := i) (by simpa using hit)
  exact ⟨r,by simpa using pos,s⟩

private def rename (names : FileNames) (l : Vive.Source.Line) :=
  {l with content := Id.run (Vive.Source.Targets.mapInstruction l.content (pure ∘ names.symbol))}

private theorem renamedRows {rows : Array Vive.Source.Line} (names : FileNames) :
    Matches Row rows.toList (rows.map (rename names)).toList := by
  rw [Array.toList_map]
  exact Matches.map (fun l => ⟨rfl,rfl,instruction l.content _⟩) _

structure Linked (before after_ : Module) : Prop where
  file : after_.file = before.file
  each : ∀ d ∈ after_.declarations.toList, ∃ raw ∈ before.declarations.toList, Body raw d

theorem Linked.refl (unit : Module) : Linked unit unit := ⟨rfl,fun d m => ⟨d,m,.refl d⟩⟩

theorem link (names : FileNames) (unit : Module) : Linked unit (names.link unit) := by
  refine ⟨rfl,?_⟩
  intro d m
  simp only [FileNames.link,Id.run,pure,bind,Id.instMonad,Array.toList_map] at m
  obtain ⟨raw,mem,rfl⟩ := List.mem_map.mp m
  refine ⟨raw,mem,?_⟩
  split
  · refine ⟨?_,rfl,rfl,(Body.refl raw).lines,fun h => h,rfl⟩
    intro _ imp
    have bad := (plain "import" _).mp imp
    simp at bad
  split
  · rename_i p parsed
    split
    · exact ⟨fun _ h => h,rfl,rfl,renamedRows (names.inModule unit),fun h => h,rfl⟩
    · exact ⟨fun _ h => renamed h,rfl,rfl,renamedRows (names.inModule unit),SameName.renamed parsed rfl,
        by simp [Declaration.renameProcedure,parsed]⟩
  refine ⟨?_,rfl,rfl,renamedRows (names.inModule unit),fun h => h,rfl⟩
  rename_i none_
  intro impossible
  change raw.procedure.isSome at impossible
  obtain ⟨p,h⟩ := Option.isSome_iff_exists.mp impossible
  exact (none_ p h).elim

end ViveProofs.Diagnostics.Captured
