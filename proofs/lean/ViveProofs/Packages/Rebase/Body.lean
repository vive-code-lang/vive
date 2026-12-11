-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Rebase
import Vive.Compiler.Package.Frames

/-! The packed worker depends on its original body and the installed
    names in its calls and metadata. Unrelated names can change freely. -/
namespace ViveProofs.Packages.Rebase
open Vive.Core Vive.Compiler.Package

structure Names (q : CheckedProc) (f g : String → String) : Prop where
  name : f q.decl.name = g q.decl.name
  call : ∀ (pc : Nat) n ts args windows yes no,
    q.code[pc]? = some (.step (.call n ts args windows) yes no) → f n = g n
  callback : ¬q.LocalBody → ∀ n ts, q.decl.callback = some (n,ts) → f n = g n
  mapper : ∀ m, q.decl.byteMap = some m → f m.mapper = g m.mapper

theorem Names.callee (h : Names q f g) (hit : n ∈ calls q) : f n = g n := by
  obtain ⟨_,ts,⟨_,pc,_,_,_,_,_,read⟩ | ⟨driver,call⟩⟩ := (Environment.calls_iff _ _).mp hit
  · exact h.call pc _ _ _ _ _ _ read
  · exact h.callback driver _ _ call

private theorem same_site (h : Names q f g) (pc : Nat) (line : Line) :
    renameLine f q.code[pc]? line = renameLine g q.code[pc]? line := by
  unfold renameLine
  split
  · rename_i hit
    rw [h.call pc _ _ _ _ _ _ hit]
  · rfl

private theorem any_renamed (q : CheckedProc) (f : String → String) :
    q.callSites.toOption.any (fun sites => sites.any fun (n,_) => f n != n) =
      (calls q).any (fun n => f n != n) := by
  unfold calls
  cases q.callSites.toOption <;> simp [List.any_map, Function.comp_def]

private theorem change (h : Names q f g) :
    (calls q).any (fun n => f n != n) = (calls q).any (fun n => g n != n) := by
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true,List.any_eq_true]
  constructor <;> rintro ⟨n,m,d⟩ <;> exact ⟨n,m,by simpa only [h.callee m] using d⟩

theorem declaration_eq (h : Names q f g) : workerDecl f q = workerDecl g q := by
  have loc := funext fun pc => funext fun line => same_site h pc line
  have cb (driver : ¬q.LocalBody) : q.decl.callback.map (fun (n,ts) => (f n,ts)) = q.decl.callback.map (fun (n,ts) => (g n,ts)) := by
    cases r : q.decl.callback
    · rfl
    rename_i site
    obtain ⟨name,ts⟩ := site
    simp [h.callback driver _ _ r]
  have mapper : q.decl.byteMap.map (fun m => {m with mapper := f m.mapper}) =
      q.decl.byteMap.map (fun m => {m with mapper := g m.mapper}) := by
    cases r : q.decl.byteMap
    · rfl
    rename_i m
    simp [h.mapper _ r]
  unfold workerDecl
  rw [h.name, any_renamed q f, any_renamed q g, change h, loc, mapper]
  by_cases active : q.LocalBody
  · simp [active.1,active.2]
  · rw [cb active]

theorem code_eq (h : Names q f g) : q.code.map (renameCall f) = q.code.map (renameCall g) := by
  apply Array.ext
  · simp
  intro pc a b
  simp only [Array.size_map] at a b
  simp only [Array.getElem_map,renameCall]
  split
  · rename_i hit
    rw [h.call pc _ _ _ _ _ _ (Array.getElem?_eq_some_iff.mpr ⟨a,hit⟩),hit]
  · rfl

theorem packed (q : CheckedProc) (f g : String → String) (a b : SSA.Signatures) (keys : Names q f g) :
    Body.pack (renameWorker f a q) = Body.pack (renameWorker g b q) := by
  simp only [Body.pack,SavedFrame.body,SavedFrame.capture,renameWorker_code,code_eq keys]
  simp only [renameWorker,CheckedProc.unwind,CheckedProc.occupied,declaration_eq keys]

end ViveProofs.Packages.Rebase
