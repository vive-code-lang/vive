-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Snapshot.Mapping

/-! A successful recursive import visit adds its root, preserves earlier files and selects each supplied buffer over disk. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Capture
open Vive.Source
open Returned

open Lean.Order
open scoped Vive.Analysis.IOOrder
open _root_.System (FilePath)

structure After (tab : Table) (prior : Snapshot) (key : String) (out : Snapshot) : Prop where
  valid : Recorded tab out
  extends_ : Extends prior out
  present : has out.sourceTexts key

theorem After.added (valid : Recorded tab prior) (missing : ¬prior.seen.contains key) (value : Reading tab key text)
    (parsed : Update (add prior key text) next) :
    After tab prior key next := by
  refine ⟨(valid.new missing value).copy parsed.1,(Extends.add ..).trans parsed.2,?_⟩
  rw [parsed.1.source]
  exact List.mem_cons_self

theorem After.descend (parent : After tab prior name state) (same : Update state t)
    (child : After tab t dep final_) : After tab prior name final_ := by
  have kept := same.2.trans child.extends_
  exact ⟨child.valid,parent.extends_.trans kept,kept.keep parent.present⟩

def Law (tab : Table) (key : String) (s : Snapshot) (action : IO Snapshot) :=
  ∀ initial out finish, Returned action initial out finish → Recorded tab s → After tab s key out

private theorem admissible_law (tab : Table) (key : String) (s : Snapshot) : admissible (Law tab key s) :=
  Vive.Analysis.IOOrder.success (fun _ z _ => Recorded tab s → After tab s key z)

abbrev Walker := FilePath → Snapshot → ImportContext → IO Snapshot

private def Safe (tab : Table) (f : Walker) := ∀ key s site, Law tab key.toString s (f key s site)

private theorem admissible_safe (tab : Table) : admissible (Safe tab) := by
  unfold Safe
  apply admissible_pi_apply (fun (key : FilePath) (g : Snapshot → ImportContext → IO Snapshot) => ∀ s site, Law tab key.toString s (g s site))
  intro key
  apply admissible_pi_apply (fun (s : Snapshot) (g : ImportContext → IO Snapshot) => ∀ site, Law tab key.toString s (g site))
  intro s
  exact admissible_pi_apply (fun _ => Law tab key.toString s) (fun _ => admissible_law tab key.toString s)

private theorem visits (tab : Table) (choices : Implementations) : Safe tab (fun k s site => Snapshot.visit k s tab choices site) := by
  apply Snapshot.visit.fixpoint_induct tab choices (Safe tab) (admissible_safe tab)
  intro go ih path prior site u z v run valid
  simp only [proceed] at run
  split at run
  · rename_i already
    cases (given.mp run).1
    exact ⟨valid,.refl _,(valid.index _).mp already⟩
  rename_i missing
  obtain ⟨text,_,fetch,run⟩ := then_.mp run
  obtain ⟨source,_,prepare,run⟩ := then_.mp run
  have clean := (lifted.mp prepare).1
  simp only [Comments.read] at clean
  split at clean
  · cases clean
  cases Except.ok.inj clean
  obtain ⟨_,_,_,run⟩ := then_.mp run
  obtain ⟨out,_,steps,run⟩ := then_.mp run
  cases (given.mp run).1
  rw [←Array.forIn_toList] at steps
  refine loop steps (After tab prior path.toString) ?_ ?_
  · exact After.added valid missing ⟨_,_,_,fetch⟩ ⟨⟨rfl,rfl,rfl⟩,.unchanged rfl rfl⟩
  · intro dep state a move b prev step
    split at step
    · cases (given.mp step).1
      exact ⟨prev.valid.copy ⟨rfl,rfl,rfl⟩,⟨prev.extends_.added,prev.extends_.prepared⟩,prev.present⟩
    split at step
    obtain ⟨selector,_,_,step⟩ := then_.mp step
    all_goals
      obtain ⟨⟨parent,child⟩,_,sel,step⟩ := then_.mp step
      obtain ⟨next,_,call,done⟩ := then_.mp step
      cases (given.mp done).1
      have same := resolved sel
      exact prev.descend (same.edge _) (ih _ _ _ _ _ _ call (prev.valid.copy (same.edge _).1))

theorem visit (run : Returned (Snapshot.visit path s tab choices site) u z v) (before : Recorded tab s) :
    After tab s path.toString z :=
  visits tab choices path s site _ _ _ run before

theorem requested_text (run : Returned (Snapshot.visit path s tab choices site) u z v) (before : Recorded tab s)
    (supply : tab[path.toString]? = some source) : (path.toString,source) ∈ z.sourceTexts := by
  have after_ := visit run before
  obtain ⟨text,mem⟩ := has_iff.mp after_.present
  have same := after_.valid.text _ mem _ supply
  exact same ▸ mem

end Capture

end ViveProofs.Diagnostics.Editor
