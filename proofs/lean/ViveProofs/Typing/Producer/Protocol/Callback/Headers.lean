-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Body.Position
import ViveProofs.CoreSyntax.Linked.Program
import Vive.Core.Result.Lists
import Vive.Core.Requirements.Faults

/-! The lexical frontend attaches callback metadata to native declarations. -/
namespace ViveProofs.Typing.Producer.Protocol

open Vive.Core

namespace Callback

open Vive.Frontend
open Result

/-- Only a native provider can name a callback in parsed declarations. -/
def Provider (d : Proc) : Prop := d.nativeLeaf = none → d.callback = none

abbrev Declared (ds : List Proc) := ∀ d ∈ ds, Provider d

abbrev Providers (p : Checked) := ∀ q ∈ p.procs, Provider q.decl

theorem Providers.calls (only : Providers p) : Requirements.Callbacks p := by
  intro q mem cb body
  rw [only q mem body.1] at cb
  contradiction

theorem map_spec (s : MapSpec) (n o l : String) (v b : Bool) : Provider (s.procedure n o l v b) := by
  cases h : s.inPlace <;> cases b <;> simp [Provider,MapSpec.procedure,h,Id.run]

private theorem table (read : WordTable.procedure name file loc private_ width rows = .ok d) : Provider d := by
  obtain ⟨_,_,read⟩ := bind_ok read
  split at read <;> try contradiction
  cases read
  exact fun _=>rfl

private theorem header (read : Header.read resolve imports loc file name private_ signature = .ok d) : Provider d := by
  unfold Header.read at read
  repeat' obtain ⟨_,_,read⟩ := bind_ok read
  cases read
  exact fun _=>rfl

private theorem issued (read : procedure resolve rs fs file imports raw = .ok d) : Provider d := by
  simp only [procedure,pure_bind,bind_pure] at read
  split at read
  · cases read; exact map_spec _ _ _ _ _ _
  split at read
  · exact table (by simpa only [bind_pure] using read)
  obtain ⟨_,_,read⟩ := bind_ok read
  obtain ⟨_,made,read⟩ := bind_ok read
  have clean := header (of_mapError made)
  split at read
  · cases read; exact clean
  split at read
  · obtain ⟨_,_,read⟩ := bind_ok read
    obtain ⟨_,_,read⟩ := bind_ok read
    cases read
    intro bad; cases bad
  have preserved := congrArg Provider (CoreSyntax.Body.finished read).header
  change Provider d = Provider _ at preserved
  rw [preserved]
  exact clean

theorem linked (read : parseLinked modules = .ok out) : Declared out.program.procs := by
  obtain ⟨_,_,plan⟩ := CoreSyntax.Linked.parseLinked_iff.mp read
  intro d mem
  obtain ⟨_,_,_,_,_,_,_,_,_,_,built⟩ := plan.members.mp mem
  exact issued built

theorem modules (read : declarations ms = .ok out) : Declared out.program.procs := by
  obtain ⟨_,_,done⟩ := bind_ok read
  exact linked done

theorem file (read : Vive.Frontend.fromFiles fs = .ok out) : Declared out.program.procs := by
  obtain ⟨_,_,done⟩ := bind_ok read
  exact modules done

end Callback

end ViveProofs.Typing.Producer.Protocol
