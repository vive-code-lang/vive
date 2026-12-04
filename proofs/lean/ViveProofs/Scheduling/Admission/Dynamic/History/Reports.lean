-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.History.Reader
import ViveProofs.Scheduling.Admission.Dynamic.History.Grants
import ViveProofs.Scheduling.Admission.Dynamic.Workers

namespace ViveProofs.Scheduling.Admission.Dynamic.History
open Vive.Core Reference

open Scheduler (Task Activation World)
open Vive.Runtime.Service (RunOptions)
open Interleaving

variable {p : Checked} {cfg : RunOptions} {policy : RunPolicy} {d : Hosted.Driver σ}
open Vive.Compiler.Correspondence.Scheduling (driven turn)
open Vive.Compiler.Correspondence.Tasks.History (Recorded Stamp stamp at_leaf child)


/-- Compare actual and lexical decisions in their chronological
    order. Each concrete stamp retains its worker path. -/
def Aligned (policy : RunPolicy) (actual : List OfferAt) (authored : Record) :=
  actual.map OfferAt.bit = votes authored ∧ ∀ item ∈ actual, Effective policy item

theorem Aligned.length (h : Aligned policy actual authored) : actual.length = authored.length := by
  simpa [votes] using congrArg List.length h.1

private theorem read {α β γ : Type} {f : α → γ} {g : β → γ} {xs : List α} {ys : List β} {i : Nat} {a : α}
    (eq : xs.map f = ys.map g) (pick_ : xs[i]? = some a) : ∃ b, ys[i]? = some b ∧ f a = g b := by
  have h := congrArg (fun vs : List γ => vs[i]?) eq
  simp only [List.getElem?_map,pick_,Option.map_some] at h
  obtain ⟨b,at_,same⟩ := Option.map_eq_some.mp h.symm
  exact ⟨b,at_,same.symm⟩

/-- The named request at position i corresponds to a real
    activation with the same proposed and effective decision. -/
theorem Aligned.physical {i : Nat} (h : Aligned policy actual authored) (sel : authored[i]? = some label) :
    ∃ item a, actual[i]? = some item ∧ item.mark.before = .active a ∧ request a.frame ∧
      item.bit = label.vote ∧ issued item.mark.after = (policy.admitParallel && label.vote) := by
  obtain ⟨item,hit,bit⟩ := read h.1.symm sel
  obtain ⟨a,before,gate_,after_⟩ := h.2 _ (List.mem_of_getElem? hit)
  exact ⟨item,a,hit,before,gate_,bit.symm,bit ▸ after_⟩

theorem Aligned.lexical {i : Nat} (h : Aligned policy actual authored) (sel : actual[i]? = some item) :
    ∃ label, authored[i]? = some label ∧ item.bit = label.vote ∧ issued item.mark.after = (policy.admitParallel && label.vote) := by
  obtain ⟨label,hit,bit⟩ := read h.1 sel
  obtain ⟨_,_,_,after_⟩ := h.2 _ (List.mem_of_getElem? sel)
  exact ⟨label,hit,bit,bit ▸ after_⟩

/-- A completed hosted run with the exact proposed grant list. -/
def Observed (e : Session σ) (ts : List Nat) (values : List Bool) (tag : Machine.Stop) (mem : Memory) :=
  ∃ vote log held banks w,
    RecordedAt e.driver e.graph e.cfg e.policy vote e.start e.initial ts log (.returned tag held banks) (w,e.host) ∧
      proposals vote ts log = values ∧ w.memory = mem

theorem Observed.finished (h : Observed e ts values tag mem) (tail : Bits) : e.Finished (pack values tail) ts tag mem tail := by
  obtain ⟨_,_,_,_,_,r,rfl,done⟩ := h
  exact ⟨_,_,_,recorded_script r tail,done⟩

theorem observed_iff (fresh : ts.Nodup) : Observed e ts values tag mem ↔ e.Finished (pack values marker) ts tag mem marker := by
  constructor
  · exact fun r => r.finished _
  · rintro ⟨_,_,_,run,done⟩
    obtain ⟨f,log,actual,eq⟩ := recorded run fresh
    exact ⟨_,log,_,_,_,actual,packed eq.symm,done⟩

end ViveProofs.Scheduling.Admission.Dynamic.History
