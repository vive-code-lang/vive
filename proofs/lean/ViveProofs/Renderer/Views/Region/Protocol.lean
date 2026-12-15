-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Region.Island
import ViveProofs.Renderer.Floating.Hosted.Records
import ViveProofs.Renderer.Floating.Ambient.Leaves.Exit

/-!
A declared numerical reply supplies the typed output row on its selected exit. Recommitting the returned values to their published slots yields precisely that row, including the retained arguments.
-/

namespace ViveProofs.Renderer.Views.Region

open Vive Core Reference
open Native.FloatingC.Ambient (FrameShape)
open Native.FloatingC.Hosted (NumericShape)
open Native.ViewC.Group (Staged)
open IEEE.Ambient (Supplied)
open Renderer.Floating.Ambient.Leaves (Fit packet frame_length frame_size frame_slot frame_parameters retained)
open Renderer.Floating.Hosted (serves_rows)

private theorem staged (shape : FrameShape d ins outs) (valid : Supplied ins xs) (fit : Fit outs vals) :
    packet ins outs xs vals = Provider.commit d (packet ins outs xs none) (packet ins outs xs vals) vals.isSome := by
  let out := packet ins outs xs vals
  let before := packet ins outs xs none
  have len : out.size = d.args.length := (frame_size valid fit).trans (frame_length shape).symm
  have typed : Typed.Parameters [] d (d.liveOnExit vals.isSome) out := frame_parameters shape valid fit
  change out = Provider.commit d before out vals.isSome
  apply Array.ext
  · simp [Provider.commit,len]
  intro i left right
  have pos := getElem?_pos d.args i (len ▸ left)
  rw [←getElem!_pos out i left,←getElem!_pos (Provider.commit d before out vals.isSome) i right,Provider.commit_at pos]
  split
  · split
    · obtain ⟨_,_,role⟩ := frame_slot shape pos
      have live : d.args[i].live = true := by assumption
      have index : i < ins.length := of_decide_eq_true (role.entry.symm.trans live)
      have eq : out[i]? = before[i]? := retained valid index
      simpa only [CallInventory.value_eq_join] using congrArg Option.join eq
    · rfl
  · have off := (typed i _ pos).present
    cases hit : out[i]! <;> simp_all

theorem supplied {p : Checked} {q : CheckedProc} (found : p.findProc? name = some q) (native : q.decl.nativeLeaf = some (.ambient op))
    (sig : NumericShape q.decl) (served : Reference.Ambient.serve host (.ambient op) args m st reply after) :
    Typed.Parameters p.records q.decl (q.decl.liveOnExit reply.ok) reply.slots ∧ Staged p q.decl args reply.ok reply.slots := by
  obtain ⟨ins,outs,_,_,profile,valid,fit,rfl,rfl⟩ := serves_rows served
  simp only [NumericShape,native,profile] at sig
  have shape := sig _ List.mem_cons_self
  have lookup : p.procs.find? (·.decl.name == name) = some q := by simpa using found
  have key : q.decl.name = name := by simpa using List.find?_some lookup
  have arity := (frame_size valid (show Fit outs none from fun _ bad => by contradiction)).trans (frame_length shape).symm
  exact ⟨frame_parameters shape valid fit,q,key ▸ found,rfl,by simp [native],arity,_,staged shape valid fit⟩

end ViveProofs.Renderer.Views.Region
