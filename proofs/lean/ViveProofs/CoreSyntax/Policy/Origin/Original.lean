-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Policy.Origin.Reader
import ViveProofs.CoreSyntax.Policy.Origin.Review
import ViveProofs.CoreSyntax.Linked.FileWorker

/-! A source selector and the checker's effect review describe
    the same argument at the same lexical call site, allowing
    imported names, expanded operand groups and scalar staging. -/
namespace ViveProofs.CoreSyntax.Policy.Origin
open Vive.Core (Program Proc Checked Result)
open Vive.Source (Module Declaration Files statement)
open Vive.Frontend (Vocabulary)
open Call.Forwarding (atLine actual inputs Selected)
open CoreSyntax.Linked (Physical AuthoredWorker PolicySite FileWorker)
open Diagnostics.Captured (Textual)

def marker {w : AuthoredWorker ms v unit d p} (s : PolicySite w i ln op target args) : Marker :=
  ⟨s.pc,s.emitted,s.policy⟩

def SelectedInputs {w : AuthoredWorker ms v unit d p} (s : PolicySite w i ln op target args)
    (r : Witness g p (marker s)) :=
  let slots := inputs (atLine s.previous) s.slots
  ∀ ps ∈ s.policy, Selected slots op ps ∧
    ∃ input j, slots[ps.slot]? = some input ∧ r.issue.places[ps.slot]? = some j ∧
      r.worker.decl.slots[j]?.map (·.name) = some (actual target (atLine s.previous).body.size input)

theorem Witness.selected {w : AuthoredWorker ms v unit d p} {s : PolicySite w i ln op target args}
    (r : Witness g p (marker s)) : r.issue.app.name = Vive.Source.Targets.name target ∧ SelectedInputs s r := by
  obtain ⟨eq,_,c,parsed,name,roots_⟩ := r.pairing
  obtain ⟨target_,supplied⟩ := s.bound parsed
  have hdr := congrArg Proc.args s.scope
  change (atLine s.previous).args = p.args at hdr
  unfold Call.Forwarding.formals at supplied
  rw [hdr] at supplied
  refine ⟨by rw [←name,target_],fun permit mem => ⟨s.supplied permit mem,?_⟩⟩
  have present : permit ∈ r.issue.src.permits := by rw [←eq]; exact mem
  obtain ⟨key,j,hit,place,at_⟩ := roots_ _ present
  rw [given,supplied,List.getElem?_map] at hit
  obtain ⟨slot,read,rfl⟩ := Option.map_eq_some'.mp hit
  exact ⟨slot,j,read,place,at_⟩

def CoveredWorker (g : Checked) (p : Proc) := ∀ m, Pending p m → Nonempty (Witness g p m)

theorem CoveredWorker.site {w : AuthoredWorker ms v unit d p} (cover : CoveredWorker g p)
    (s : PolicySite w i ln op target args) : Nonempty (Witness g p (marker s)) :=
  cover _ ⟨s.present,s.policy_eq⟩

theorem CoveredWorker.physical {target : String} {i : Nat} {w : AuthoredWorker ms v unit d p}
    (cover : CoveredWorker g p) (f : FileWorker text path w) (hit : f.lexical.raw.body[i]? = some ln)
    (shape : (statement ln.words).2 = op :: target :: args) (perm : op.startsWith "call.permit[") :
    ∃ row dst, Diagnostics.Captured.Row ln row ∧ ∃ s : PolicySite w i row op dst args,
      Nonempty (Witness g p (marker s)) := by
  obtain ⟨row,dst,same,⟨s⟩⟩ := f.policy hit shape perm
  exact ⟨row,dst,same,s,cover.site s⟩

theorem files {files : Files} (ok : fromFiles files cfg = .ok g) :
    ∃ ms ds, files.modules = .ok ms ∧ Vive.Frontend.declarations ms = .ok ds ∧
      CoreSyntax.Linked.PhysicalWorkers files (Textual files) ms ds ∧
      ∀ p ∈ ds.program.procs, CoveredWorker g p := by
  obtain ⟨loaded,linked⟩ := fromFiles_iff.mp ok
  obtain ⟨ms,ds,_,ordered,decl,_,_,workers⟩ := CoreSyntax.Linked.fromFiles_physical loaded
  have read := (Surface.modules_iff ..).mpr ordered
  exact ⟨ms,ds,read,decl,workers,fun _ member _ hit =>
    (linked ms read ds decl).witness (Policy.fromFiles loaded) member hit⟩

theorem source (ok : fromSource text = .ok g) :
    ∃ m ds, Vive.Source.parse text = .ok m ∧ Vive.Frontend.declarations [m] = .ok ds ∧
      ∀ p ∈ ds.program.procs, CoveredWorker g p := by
  obtain ⟨loaded,linked⟩ := fromSource_iff.mp ok
  obtain ⟨m,read,checked⟩ := Header.bind_iff.mp loaded
  obtain ⟨ds,decl,_⟩ := Header.bind_iff.mp checked
  exact ⟨m,ds,read,decl,fun _ member _ hit =>
    (linked m read ds decl).witness (Policy.fromSource loaded) member hit⟩

end ViveProofs.CoreSyntax.Policy.Origin
