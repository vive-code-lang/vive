-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Origins.Package.Arguments
import ViveProofs.Inference.Origins.Package.Read
import ViveProofs.Effects.Package.Claims.Retention
import ViveProofs.Effects.Package.Manifest.Windows
import ViveProofs.Effects.Package.Grants.Nominal

/-! Source-variable binding sites survive the package forwarding pass in their exact original linked declaration. -/
namespace ViveProofs.Inference.Origins

open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)
open ViveProofs.Effects.Generation (Relates)

namespace Package
open Vive.Surface.Package
open Vive.Core.Result (bind_ok)
open ViveProofs.Surface

open Effects.Package.Manifest (Captured)
open Effects.Package.Preparation (Run)
open Effects.Package.Physical (Present Batch)
open Vive.Surface.Package.Forwarding (Units)
open ViveProofs.Effects.Package
variable {M : Type → Type} [Monad M] [MonadExceptOf IO.Error M] {o : Manifest.Observation M}

def Aliases (us : Units) := ∀ p d, Present us p d → Admissible d

theorem aliases (cap : Captured o pkg phys_ specs docs source_ i) (run : Run i provider retain deps st result) :
    Aliases st.inputs := by
  intro p d mem fn target args decl body
  have main_ := Grants.authored (Grants.data cap) cap.exported.1 run.imported mem decl
  obtain ⟨_,⟨file,_,_,_,has,raw,_,read⟩,_⟩ := Claims.local_alias cap run main_ ⟨fn,target,args,decl,body,rfl⟩
  obtain ⟨_,_,input⟩ := cap.file_read file has
  exact admissible (element input raw).valid read _ _ _ decl body

private theorem muted_slot {key : String} (good : Aliases us) (h : Batch s contracts us ds st out) (hit : st.resolved[key]? = some fn) :
    Muted fn := by
  have rest := (h.memo.1 _ _ hit)
  cases rest with
  | direct found terminal =>
    obtain ⟨_,t,bs,val,route⟩ := Effects.Forward.stored_alias h.collected (show key ∈ st.resolved by simpa using (show (st.resolved[key]?).isSome by simp [hit]))
    cases DeclValue.function.inj (val.symm.trans found)
    exact (terminal t bs route).elim
  | next found body _ made =>
    rcases Physical.original h.declarations found with ⟨_,picked,orig⟩ | ⟨_,_,_,_,shape,_⟩
    · obtain ⟨p,u,mem,d,raw,rfl⟩ := Physical.entries_iff.mp (Physical.local_source picked).1
      exact forward made (good p d ⟨u,mem,raw⟩ _ _ _ orig body)
    · cases body.symm.trans shape

private theorem previous (good : Aliases us) (h : Batch s contracts us ds st out)
    (edge : Edge (Vive.Surface.Resolve.forwardedDecl st d) k token_) : Vive.Surface.Resolve.forwardedDecl st d = d := by
  cases sel : st.resolved[d.name.text]? with
  | none => simp [Vive.Surface.Resolve.forwardedDecl,sel]
  | some f =>
    rw [Vive.Surface.Resolve.forwardedDecl,sel] at edge
    obtain ⟨loc,_,_,fn,binding⟩ := edge
    cases DeclValue.function.inj fn
    exact (loc (muted_slot good h sel _ _ binding)).elim

/-- An indexed binding survives forwarding in its original declaration.
    Generated forwarding bodies have no visible variable edges. -/
theorem before_forwards (src : Aliases us) (ok : resolveForwards us s labels = .ok out)
    (mem : Present out file d) (edge : Edge d k tok) : Present us file d := by
  by_cases e : Forwarding.requests us = #[]
  · rw [Physical.empty e] at ok
    cases ok; exact mem
  obtain ⟨_,_,h⟩ := (Physical.nonempty_iff e).mp ok
  rw [h.installed] at mem
  obtain ⟨u,hit,seen⟩ := mem
  obtain ⟨⟨p,m⟩,member,pair⟩ := Array.mem_map.mp hit
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair
  obtain ⟨g,loc,rfl⟩ := Array.mem_map.mp seen
  rw [previous src h edge]
  exact ⟨m,member,loc⟩

end Package

end ViveProofs.Inference.Origins
