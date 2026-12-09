-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Captured.Physical
import ViveProofs.CoreSyntax.File.Names.Original
import ViveProofs.Parser.Family.Loader.Cache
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

def native (docs : Texts) (key : String) := ∀ t, (key,t) ∈ docs → CoreSyntax.File.direct t

private theorem bound_reads (read : Reads start key) (run : Files.bindFrameImports start focus calls sym ty = .ok out) :
    Reads out key := by
  unfold Files.bindFrameImports at run
  obtain ⟨linked,install,run⟩ := bind_ok run
  have found := (named install).reads read
  rcases choice run with early | ok
  · cases Except.ok.inj early
    exact found
  repeat' obtain ⟨_,_,ok⟩ := bind_ok ok
  cases Except.ok.inj ok
  exact ⟨found.frame,found.braces⟩

theorem binding_preserves {start : Files} {key : String} (direct : native start.texts key) (read : Reads start key)
    (cache : CoreSyntax.File.Original start.preparedFrames[key]?)
    (fmt : CoreSyntax.File.standalone text) (bind_ : Files.bindFrameImports start focus calls sym ty = .ok out) :
    Textual out key text := by
  refine ⟨bound_reads read bind_,fmt,.inr ?_⟩
  obtain ⟨_,install,keep|fresh⟩ := Parser.Family.Loader.bound bind_
  · rw [keep.2,(named install).2.1]
    exact cache
  cases hit : out.preparedFrames[key]? with
  | none => exact .none
  | some p =>
    obtain ⟨_,_,_,stored,_⟩ := fresh
    obtain ⟨⟨file,src⟩,mem,rfl,_,ready⟩ := Parser.Family.Scope.Last.hit ((stored key p).mp hit)
    rw [(named install).1] at mem
    exact .prepared (direct src mem) (Parser.Family.Loader.prepare_iff.mpr ready)

end ViveProofs.Diagnostics.Captured
