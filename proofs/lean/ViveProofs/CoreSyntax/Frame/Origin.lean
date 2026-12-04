-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Frame.Collection
import ViveProofs.CoreSyntax.Layouts.Rules.Parameter

/-! The collector covers every frame declaration and associates each
    schema with the defining file, header fields and ordered clauses.
    In the absence of frames the full layout pass is physical inference. -/
namespace ViveProofs.CoreSyntax.Schemas
open Vive.FrameSyntax (Frame)
open Vive.Source (Module)
open Vive.Frontend.Layouts (frames)
open Layouts.Index (entries authored)

theorem Ordered.member (o : Ordered es fs) (hit : f ∈ fs) :
    ∃ path d, (path,d) ∈ es ∧ Declared path d f := by
  induction o with
  | done => contradiction
  | skip _ _ ih =>
    obtain ⟨path,d,mem,decl⟩ := ih hit
    exact ⟨_,_,List.mem_cons_of_mem _ mem,decl⟩
  | frame spec _ ih =>
    rcases List.mem_cons.mp hit with rfl | m
    · exact ⟨_,_,List.mem_cons_self,spec⟩
    obtain ⟨path,d,mem,decl⟩ := ih m
    exact ⟨_,_,List.mem_cons_of_mem _ mem,decl⟩

theorem Ordered.includes (o : Ordered es fs) (mem : (path,d) ∈ es) (type_ : IsFrame d) :
    ∃ f ∈ fs, Declared path d f := by
  induction o with
  | done => contradiction
  | skip no _ ih =>
    rcases List.mem_cons.mp mem with e | m
    · cases e; contradiction
    · exact ih m
  | frame spec _ ih =>
    rcases List.mem_cons.mp mem with e | m
    · cases e
      exact ⟨_,List.mem_cons_self,spec⟩
    · obtain ⟨_,hit,read⟩ := ih m
      exact ⟨_,List.mem_cons_of_mem _ hit,read⟩

def Origin (ms : List Module) (f : Frame) :=
  ∃ m ∈ ms, ∃ d ∈ m.declarations.toList, Declared (m.file.getD "") d f

theorem Collection.origin (c : Collection ms fs) (hit : f ∈ fs) : Origin ms f := by
  obtain ⟨path,d,mem,decl⟩ := c.1.member hit
  obtain ⟨m,mm,rfl,dd⟩ := authored.mp mem
  exact ⟨_,mm,_,dd,decl⟩

theorem Origin.ready (src : Origin ms f) : Ready f := by
  obtain ⟨_,_,_,_,spec⟩ := src
  exact spec.ready

theorem Collection.declared (c : Collection ms fs) (module_ : m ∈ ms)
    (hit : d ∈ m.declarations.toList) (h : IsFrame d) :
    ∃ f ∈ fs, f.origin = m.file.getD "" ∧ Declared (m.file.getD "") d f := by
  obtain ⟨f,mem,parse⟩ := c.1.includes (authored.mpr ⟨_,module_,rfl,hit⟩) h
  exact ⟨_,mem,parse.origin,parse⟩

theorem Collection.ready (c : Collection ms fs) (mem : f ∈ fs) : Ready f := (c.origin mem).ready

theorem Collection.unshadowed (c : Collection ms fs) (x : f ∈ fs) (y : g ∈ fs) (same : f.name = g.name) : f = g :=
  projected c.2 x y same

def Physical (ms : List Module) := ∀ m ∈ ms, ∀ d ∈ m.declarations.toList, ¬IsFrame d

private theorem plain (off : ∀ e ∈ es, ¬IsFrame e.2) : Ordered es [] := by
  induction es with
  | nil => exact .done
  | cons e es ih =>
    simp only [List.forall_mem_cons] at off
    cases e
    exact .skip off.1 (ih off.2)

theorem physical_iff : frames ms = .ok [] ↔ Physical ms := by
  rw [frames_iff]
  constructor
  · intro c m mem d hit k
    obtain ⟨_,no,_⟩ := c.declared mem hit k
    contradiction
  · intro h
    refine ⟨plain ?_,by simp [Unique]⟩
    rintro ⟨_,d⟩ mem
    obtain ⟨m,mm,_,dd⟩ := authored.mp mem
    exact h m mm d dd

theorem inferred_iff (src : Physical ms) (plain : Vive.Frontend.Layouts.usesGroups ms = false) (hole : Layouts.Rules.Hole ms a key f) (ok : Layouts.Rules.Consistent ms) :
    (∃ ns, Vive.Frontend.Layouts.resolve ms = .ok ns ∧ Layouts.Rules.Parameter ns a key {f with type := some ty}) ↔
      Layouts.Rules.Deduces ms (key,ty) :=
  Layouts.Rules.resolved_iff (physical_iff.mpr src) plain hole ok

end ViveProofs.CoreSyntax.Schemas
