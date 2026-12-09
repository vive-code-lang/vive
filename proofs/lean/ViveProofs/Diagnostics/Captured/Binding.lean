-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Captured.Physical
import ViveProofs.CoreSyntax.File.Names.Original
import Vive.Core.Result.Lists
import ViveProofs.Diagnostics.Signatures.Origin

/-! Lexical binding and frame preparation preserve the raw document and its physical rows. -/
namespace ViveProofs.Diagnostics.Captured
open Vive.Core

open Vive.Source
open Vive.Core.Result

def Named (before after_ : Files) :=
  after_.texts = before.texts ∧ after_.preparedFrames = before.preparedFrames ∧
    after_.surfaceModules = before.surfaceModules ∧ ∀ k : String, before.frames[k]? = none → after_.frames[k]? = none

theorem Named.refl (fs : Files) : Named fs fs := ⟨rfl,rfl,rfl,fun _ x => x⟩

def Installed (before after_ : Files) :=
  Named before after_ ∧ after_.dependencies = before.dependencies ∧
    ∀ k : String, after_.frames[k]?.isSome = before.frames[k]?.isSome

theorem Installed.refl (fs : Files) : Installed fs fs := ⟨.refl fs,rfl,fun _ => rfl⟩

private theorem update (h : Installed fs acc) (original : fs.frames[key]? = some p) :
    Installed fs {acc with frames := acc.frames.insert key next} := by
  obtain ⟨h,deps,frames⟩ := h
  refine ⟨?_,deps,?_⟩
  · refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
    intro k missing
    have neq : key ≠ k := by rintro rfl;rw [original] at missing;contradiction
    simp [Std.HashMap.getElem?_insert,neq,h.2.2.2 _ missing]
  · intro k
    by_cases same : key = k
    · subst k; simp [original]
    · simp [Std.HashMap.getElem?_insert,same,frames]

theorem Installed.publicImports (h : Installed before after_) : after_.publicImports = before.publicImports := by
  have declared (k : String) : (after_.declaredModule? k).isNone = (before.declaredModule? k).isNone := by
    unfold Files.declaredModule?
    rw [h.1.2.2.1]
    have same := h.2.2 k
    cases a : after_.frames[k]? <;> cases b : before.frames[k]? <;> simp_all
  simp only [Files.publicImports,Files.publicEdges,Files.importOrder,h.1.1,h.2.1,declared]

theorem installed (ok : Files.bindFileNames start = .ok out) : Installed start out := by
  simp only [Files.bindFileNames,pure_bind] at ok
  split at ok
  · cases ok; exact .refl _
  obtain ⟨_,_,ok⟩ := bind_ok ok
  obtain ⟨_,iteration,ok⟩ := bind_ok ok
  cases Except.ok.inj ok
  refine forIn_inv iteration (Installed start) (.refl _) ?_
  rintro ⟨file,src⟩ _ prev step kept ok
  repeat' first
    | (cases Except.ok.inj ok
       first
         | exact kept
         | exact update kept (key := file) (by assumption))
    | obtain ⟨_,_,ok⟩ := bind_ok ok
    | simp only [pure_bind] at ok
    | split at ok

theorem named (ok : Files.bindFileNames start = .ok out) : Named start out := (installed ok).1

private theorem choice {cond : Prop} [Decidable cond] {l r : Except String α}
    (ok : (if cond then l else r) = .ok v) : l = .ok v ∨ r = .ok v := by split at ok <;> simp [ok]

theorem bound_scope (ok : Files.bindFrameImports start focus calls symbol types = .ok out) :
    ∃ linked, start.bindFileNames = .ok linked ∧ out.names = linked.names ∧ out.texts = start.texts := by
  unfold Files.bindFrameImports at ok
  obtain ⟨linked,names,ok⟩ := bind_ok ok
  have kept := (named names).1
  refine ⟨linked,names,?_⟩
  rcases choice ok with done | ok
  · cases Except.ok.inj done; exact ⟨rfl,kept⟩
  repeat' obtain ⟨_,_,ok⟩ := bind_ok ok
  cases Except.ok.inj ok
  exact ⟨rfl,kept⟩

theorem bound (ok : Files.bindFrameImports start focus calls symbol types = .ok out) : out.texts = start.texts := by
  obtain ⟨_,_,_,same⟩ := bound_scope ok
  exact same

theorem Named.reads (h : Named x y) (raw : Reads x key) : Reads y key :=
  ⟨h.2.2.2 _ raw.frame,by rw [h.2.2.1];exact raw.braces⟩

private def Clean (key : String) (cache : Std.HashMap String FrameSource) := CoreSyntax.File.Original cache[key]?

private theorem Clean.empty : Clean key ∅ := by simp [Clean,CoreSyntax.File.Original.none]

def native (docs : Texts) (key : String) := ∀ t, (key,t) ∈ docs → CoreSyntax.File.direct t

private theorem Clean.insert (old : Clean key cache) (raw : native docs key) (member : (path,src) ∈ docs)
    (make : prepareFrame src file fam exports types imported = .ok p) : Clean key (cache.insert path p) := by
  unfold Clean
  rw [Std.HashMap.getElem?_insert]
  split
  · rename_i eq
    have same := beq_iff_eq.mp eq
    rw [same] at member
    exact .prepared (raw _ member) make
  · exact old

theorem binding_preserves {start : Files} {key : String} (direct : native start.texts key) (read : Reads start key)
    (cache : CoreSyntax.File.Original start.preparedFrames[key]?)
    (fmt : CoreSyntax.File.standalone text) (bind_ : Files.bindFrameImports start focus calls sym ty = .ok out) :
    Textual out key text := by
  unfold Files.bindFrameImports at bind_
  obtain ⟨linked,install,bind_⟩ := Result.bind_ok bind_
  have r := named install
  have found := r.reads read
  rcases choice bind_ with early | ok
  · cases Except.ok.inj early
    exact ⟨found,fmt,.inr (by rw [r.2.1];exact cache)⟩
  obtain ⟨_,_,ok⟩ := Result.bind_ok ok
  obtain ⟨_,_,ok⟩ := Result.bind_ok ok
  obtain ⟨_,_,ok⟩ := Result.bind_ok ok
  obtain ⟨state,headers,ok⟩ := Result.bind_ok ok
  simp only [Files.expansions,List.forIn_map] at headers
  have stored := SourceRows.loop (fun s => Clean key s.2.2.1) headers Clean.empty (by
    rintro ⟨path,src⟩ mem ⟨codes,views,frames,calls,shapes⟩ old
    rw [r.1] at mem
    unfold Result.Ensures
    intro after_ step
    dsimp only at step
    split at step
    · obtain ⟨_,_,step⟩ := Result.bind_ok step
      cases Except.ok.inj step
      exact old
    obtain ⟨_,made,step⟩ := Result.bind_ok step
    cases Except.ok.inj step
    exact old.insert direct mem made)
  obtain ⟨codes,hs,frames,calls,shapes⟩ := state
  repeat' obtain ⟨_,_,ok⟩ := Result.bind_ok ok
  cases Except.ok.inj ok
  exact ⟨⟨found.frame,found.braces⟩,fmt,.inr stored⟩

end ViveProofs.Diagnostics.Captured
