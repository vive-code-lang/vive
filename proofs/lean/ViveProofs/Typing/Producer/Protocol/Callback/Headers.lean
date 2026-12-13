-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Frontend
import ViveProofs.CoreSyntax.Body.Position
import ViveProofs.CoreSyntax.Resolved.ResultOrigins
import ViveProofs.Typing.Producer.Protocol.Callback.Authored
import Vive.Core.Result.Lists
import Vive.Core.Requirements.Faults

/-! The lexical frontend issues fresh external frames and attaches callbacks only to native declarations. -/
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

/-- Raw Core callers can supply just the callback discipline. The lexical
    frontend also establishes the external frame discipline. -/
inductive Claim where
  | callback
  | authored
  | foreign

private def chooseClaim (claim : Claim) (cb frame : Prop) :=
  match claim with
  | .callback | .foreign => cb
  | .authored => frame

/-- For lexical providers the callback is part of a foreign or region contract. -/
def Claim.absent (claim : Claim) (d : Proc) :=
  match claim with | .foreign => d.foreignSymbol = none ∧ d.isRegion = false | _ => d.nativeLeaf = none

def Claim.closed (claim : Claim) (d : Proc) := claim.absent d → d.callback = none

def Claim.Holds (claim : Claim) (d : Proc) : Prop := chooseClaim claim (claim.closed d) (Authored d)
abbrev Claim.Inputs (claim : Claim) (ds : List Proc) := ∀ d ∈ ds, claim.Holds d
abbrev Claim.Issued (claim : Claim) (p : Checked) := ∀ q ∈ p.procs, claim.Holds q.decl

namespace Claim

variable {claim : Claim}

theorem local_ (leaf : d.nativeLeaf = none) : claim.absent d := by
  cases claim <;> simp [absent,Proc.isRegion,Proc.foreignSymbol,leaf]

theorem same (eq : d.nativeLeaf = q.nativeLeaf) (h : claim.absent q) : claim.absent d := by
  cases claim <;> simpa [absent,Proc.isRegion,Proc.foreignSymbol,eq] using h

theorem required (m : ProviderTarget d.nativeLeaf) : ¬claim.absent d := by
  rcases m with ⟨n,h|h⟩ | ⟨op,h⟩ <;> cases claim <;> simp [absent,Proc.isRegion,Proc.foreignSymbol,h]

theorem known (cb : claim.closed d) (meta : Authored d) : claim.Holds d := by cases claim <;> assumption

theorem move (ok : claim.Holds d) (cb : claim.closed d → claim.closed q) (meta : Authored d → Authored q) :
    claim.Holds q := by cases claim <;> first | exact cb ok | exact meta ok

theorem ordinary (leaf : d.nativeLeaf = none) (method : d.isMethod = false) (cb : d.callback = none)
    (mode : (d.foreignMode == .transport) = false) : claim.Holds d :=
  known (fun _ => cb) (Authored.local_ leaf method mode)

theorem map_spec (s : MapSpec) (n o l : String) (v b : Bool) : claim.Holds (s.procedure n o l v b) := by
  cases h : s.inPlace <;> cases b <;> simp only [MapSpec.procedure,h,Id.run,↓reduceIte,Bool.false_eq_true]
  all_goals exact ordinary rfl rfl rfl rfl

private theorem table (read : WordTable.procedure name file loc private_ width rows sourceName = .ok d) : claim.Holds d := by
  obtain ⟨_,_,read⟩ := bind_ok read
  split at read <;> try contradiction
  cases read
  exact ordinary rfl rfl rfl rfl

private theorem issued (read : procedure resolve rs fs file imports raw = .ok d) (info : RawHeader raw) :
    claim.Holds d := by
  simp only [procedure,pure_bind,bind_pure] at read
  split at read
  · rename_i spec _
    cases read
    exact map_spec spec raw.name file raw.header.location raw.isPrivate false
  split at read
  · exact table (by simpa only [bind_pure] using read)
  obtain ⟨_,_,read⟩ := bind_ok read
  obtain ⟨p,made,read⟩ := bind_ok read
  obtain ⟨leaf,method,mode,cb,args,locals⟩ := header (of_mapError made)
  have slots (sig : Vive.Source.Signature) (infer : Bool) :
      Clear (if infer then Header.resultOrigins sig p.args else p.args) ∧ Clear p.locals := by
    refine ⟨?_,by simp [Clear,locals]⟩
    split
    · obtain ⟨_,eq,_⟩ := CoreSyntax.Resolved.origin_map sig p.args
      simpa only [eq,Clear,List.forall_mem_map] using args
    · exact args
  split at read
  · cases read
    refine known (fun _ => cb) ⟨?_,fun _ => slots _ _,fun transport=>?_⟩
    · change Unlinked p.nativeLeaf
      simp [leaf,Unlinked]
    change (p.foreignMode == .transport) = true at transport
    rw [mode] at transport
    cases transport
  split at read
  · rename_i native hit
    obtain ⟨cb_,pick,read⟩ := bind_ok read
    repeat' obtain ⟨_,_,read⟩ := bind_ok read
    cases read
    obtain ⟨plain,src⟩ := info
    rw [hit] at plain src
    refine known ?_ ⟨plain,fun _ => slots _ _,fun _ => ⟨rfl,locals⟩⟩
    intro bad
    by_cases there : raw.callback = none
    · simp [there,Option.mapM,pure,Except.pure] at pick
      exact pick.symm
    exact (required (src there) bad).elim
  have preserve := (CoreSyntax.Body.finished read).header
  exact ordinary ((congrArg Proc.nativeLeaf preserve).trans leaf)
    ((congrArg Proc.isMethod preserve).trans method)
    ((congrArg Proc.callback preserve).trans cb)
    ((congrArg (fun q : Proc => q.foreignMode == .transport) preserve).trans mode)

theorem linked (read : parseLinked modules = .ok out) : claim.Inputs out.program.procs := by
  obtain ⟨_,_,plan⟩ := CoreSyntax.Linked.parseLinked_iff.mp read
  intro d mem
  obtain ⟨_,_,_,_,_,_,_,chosen,built⟩ := plan.members.mp mem
  have info := raw_header chosen
  exact issued built info

theorem modules (read : declarations ms = .ok out) : claim.Inputs out.program.procs := by
  obtain ⟨_,_,done⟩ := bind_ok read
  exact linked done

theorem file (read : Vive.Frontend.fromFiles fs = .ok out) : claim.Inputs out.program.procs := by
  obtain ⟨_,_,done⟩ := bind_ok read
  exact modules done

end Claim

theorem map_spec (s : MapSpec) (n o l : String) (v b : Bool) : Provider (s.procedure n o l v b) :=
  Claim.map_spec (claim := .callback) s n o l v b

theorem linked (read : parseLinked modules = .ok out) : Declared out.program.procs :=
  Claim.linked (claim := .callback) read

theorem modules (read : declarations ms = .ok out) : Declared out.program.procs :=
  Claim.modules (claim := .callback) read

theorem file (read : Vive.Frontend.fromFiles fs = .ok out) : Declared out.program.procs :=
  Claim.file (claim := .callback) read

end Callback
end ViveProofs.Typing.Producer.Protocol
