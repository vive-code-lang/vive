-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Codec.Memo.Receipt
import ViveProofs.Packages.Codec.Memo.Rows
import ViveProofs.Packages.Codec.Issued.Loader
import ViveProofs.Cost.Cache.Edits

namespace ViveProofs.Packages.Codec.Memo
open Lean (Json ToJson FromJson fromJson? toJson)
open Vive.Core

open Vive.Compiler.Package (SourceRequest Admitted admitSources refineMember editPositions)
open Diagnostics.Editor (Returned)
open Cost.Cache (Refine Request History)

def job (source : SourceRequest) (deps : List Image) (p : Admitted) : Request :=
  ⟨source.identity,p.modules,deps,Loader.origins source.identity p.sources,Loader.hidden p.sources,
    editPositions p.sources,source.memoRecords,source.dataSymbols.getD []⟩

def refinement (p : Admitted) : Refine := refineMember (Loader.surface p.sources) (Loader.contracts p.sources)

/-- The remaining source checks inspect the resulting image, after
    reading the same files and preparing the same surface declarations. -/
theorem replace_product (ran : Returned (admitSources r deps prior overlay) u a v)
    (accepted : (job r deps a).produce old (refinement a) = .ok p) (same : p.image = a.product.image) :
    Returned (admitSources r deps old overlay) u {a with product := p} v := by
  unfold admitSources at ran ⊢
  obtain ⟨input,t,files,run⟩ := Returned.then_.mp ran
  refine Returned.then_.mpr ⟨input,t,files,?_⟩
  obtain ⟨_,ms,_,_,src,_⟩ := input
  dsimp only [Vive.Compiler.Package.LoadedSources.admit] at run ⊢
  obtain ⟨q,_,done⟩ := Returned.before.mp run
  have info : a.product = q ∧ a.modules = ms ∧ a.sources = src := by
    repeat' first
      | (cases (Returned.given.mp done).1; exact ⟨rfl,rfl,rfl⟩)
      | obtain ⟨_,_,_,done⟩ := Returned.then_.mp done
      | split at done
  unfold job refinement at accepted
  rw [info.2.1,info.2.2] at accepted
  rw [info.1] at same
  refine Returned.before.mpr ⟨p,?_,?_⟩
  · exact congrArg (Except.mapError _) accepted
  dsimp only
  rw [same]
  repeat' first
    | (obtain ⟨rfl,rfl⟩ := Returned.given.mp done; rfl)
    | (obtain ⟨x,y,w,done⟩ := Returned.then_.mp done; refine Returned.then_.mpr ⟨x,y,w,?_⟩)
    | (split at done <;> simp_all only [↓reduceIte])

theorem issued (ran : Returned (admitSources r deps prior overlay) u a v)
    (valid : History (job r deps a) prior) : History (job r deps a) a.product.cache :=
  valid.publish ordinary (Loader.admitted_product ran)

theorem load_eligible (cold : Returned (admitSources r deps [] overlay) u a v)
    (valid : Cost.Cache.Eligible (job r deps a) saved) :
    ∃ p, Returned (admitSources r deps saved overlay) u {a with product := p} v ∧
      Cost.Cache.result p = Cost.Cache.result a.product ∧ History (job r deps a) p.cache := by
  have ok : (job r deps a).produce [] (refinement a) = .ok a.product := Loader.admitted_product cold
  have eq := Cost.Cache.replay valid (refinement a)
  rw [ok] at eq
  cases success : (job r deps a).produce saved (refinement a) <;> rw [success] at eq
  · contradiction
  have same := Except.ok.inj eq
  have img := congrArg Vive.Compiler.Package.AdmissionReport.image same
  exact ⟨_,replace_product cold success img,same,.certified valid ordinary success⟩

/-- Resolve and validate the source once with a cold memo. Supplying
    authentic entries at the same starting file state returns identical
    checked modules, image, dependency observations and source index. -/
theorem loaded_history (cold : Returned (admitSources r deps [] overlay) u a v)
    (valid : History (job r deps a) saved) :
    ∃ p, Returned (admitSources r deps saved overlay) u {a with product := p} v ∧
      Cost.Cache.result p = Cost.Cache.result a.product ∧ History (job r deps a) p.cache :=
  load_eligible cold valid.eligible

/-- An edit may invalidate earlier workers. If each actual hit
    preserves the inputs read by flow analysis, resuming from the
    previous memo agrees with a cold check of the new files. -/
theorem after_edit {source_ : Request} (h : History source_ cache) (read_ : Receipt cache lines)
    (cold : Returned (admitSources r deps [] overlay) u a v)
    (before : source_.prepare = .ok prior) (after : (job r deps a).prepare = .ok next)
    (reused_ : Cost.Cache.Hits prior next read_.contents.previous.toList) :
    ∃ p, Returned (admitSources r deps read_.contents.previous.toList overlay) u {a with product := p} v ∧
      Cost.Cache.result p = Cost.Cache.result a.product ∧ History (job r deps a) p.cache :=
  load_eligible cold ((read_.history h).update before after reused_)

theorem reopen_source (cold : Returned (admitSources r deps [] overlay) u a v)
    (read_ : Receipt a.product.cache docs) :
    ∃ p, Returned (admitSources r deps read_.contents.previous.toList overlay) u {a with product := p} v ∧
      Cost.Cache.result p = Cost.Cache.result a.product ∧ History (job r deps a) p.cache :=
  loaded_history cold (read_.history (issued cold .empty))

end ViveProofs.Packages.Codec.Memo
