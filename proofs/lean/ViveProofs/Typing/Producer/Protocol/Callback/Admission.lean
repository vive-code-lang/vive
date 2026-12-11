-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.Protocol.Callback.Lowered
import Vive.Core.Check.Visibility
import Vive.Core.Check.Permissions
import Vive.Compiler.Check

/-! Lexical checking preserves callback ownership, fresh external headers and the visibility of explicit faults. -/
namespace ViveProofs.Typing.Producer.Protocol

open Vive.Core

namespace Callback

open Admission Result

namespace Claim

variable {claim : Claim}

private theorem family (h : Check.floatImplementations s d = .ok ps) (ok : claim.Holds d) : claim.Inputs ps := by
  obtain ⟨_,_,h⟩ := bind_ok h
  obtain ⟨_,_,h⟩ := bind_ok h
  cases h
  intro q mem
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
  exact mapped ok _ _ (fun _=>rfl) (fun _=>rfl)

private theorem published (p : Publication scope u v) (ok : claim.Holds u) : claim.Holds v := by
  cases p with
  | ordinary _ decl absent =>
    refine move ok ?_ ?_
    · intro p leaf
      have same := congrArg Proc.nativeLeaf decl
      change v.nativeLeaf = u.nativeLeaf at same
      exact absent (p (Claim.same same.symm leaf))
    intro h
    rw [decl]
    exact h
  | family _ _ emit mem => exact family emit ok _ mem

private theorem lowered (done : Admission.lowerSlices again p [] {} none = .ok (l,w,a,r)) (valid : claim.Inputs p.procs) :
    claim.Inputs l.procs := by
  cases again
  · exact slices done valid
  cases done
  exact valid

theorem declarations (done : bindBodies p mode {} none = .ok bound) (valid : claim.Inputs p.procs) :
    claim.Inputs bound.source.procs := by
  obtain ⟨trace⟩ := scope_trace done
  have start : claim.Inputs trace.expanded := by
    intro d mem
    obtain ⟨s,source,made⟩ := mapM_produced trace.expand mem
    exact expand made (valid s source)
  have joined := parallel (p:={p with procs:=trace.expanded}) start trace.providers
  have parts := lowered trace.split joined
  have placed := installed parts trace.bind
  intro d mem
  obtain ⟨src,decl,worker⟩ := trace.owned mem
  exact published worker (placed src decl)

private theorem resolve_callback (done : resolveBody p scope methods d = .ok b) (ok : claim.closed d) : claim.closed b.decl := by
  intro leaf
  have eq := congrArg Proc.nativeLeaf (resolveBody_contract done)
  unfold declaredContract at eq
  have original : claim.absent d := by split at eq <;> exact Claim.same eq.symm leaf
  rcases resolveBody_callback done with same | ⟨n,ts,_,call,_⟩
  · exact same.trans (ok original)
  rw [ok original] at call
  contradiction

private theorem resolve_header (done : resolveBody p scope methods d = .ok b) (ok : Authored d) : Authored b.decl := by
  by_cases ext : d.nativeLeaf.isSome || d.isMethod
  · simp only [resolveBody,ext,↓reduceIte] at done
    repeat' split at done
    all_goals cases done; exact ok
  have local_ : d.nativeLeaf = none ∧ d.isMethod = false := by simpa using ext
  have same := resolveBody_contract done
  simp only [declaredContract,if_neg ext] at same
  exact Authored.local_ ((congrArg Proc.nativeLeaf same).trans local_.1)
    ((congrArg Proc.isMethod same).trans local_.2)
    ((congrArg (fun q : Proc => q.foreignMode == .transport) same).trans (ok.not_transport local_.1))

private theorem unpool_slot (s : Slot) : (unpool s).derivedForget = s.derivedForget := by
  unfold unpool
  split <;> rfl

private theorem before (d : Proc) : claim.Holds (beforePromising d) ↔ claim.Holds d := by
  cases claim <;> try rfl
  change Authored (beforePromising d) ↔ Authored d
  simp [Authored,beforePromising,Clear,unpool_slot]

theorem providers {o : Origin} (src : o.Produces raw mode excluded graph) (valid : claim.Inputs raw.procs) :
    claim.Issued graph := by
  obtain ⟨unit,bound,same,_⟩ := src.bound
  have raw_ := declarations bound valid
  rw [same] at raw_
  intro q mem
  obtain ⟨_,member,b,read_,frame⟩ := src.frame mem
  have header : claim.Holds b.decl := move (raw_ _ member) (resolve_callback read_) (resolve_header read_)
  rw [←before q.decl,frame.decl,before]
  have rewritten : frameContract (o.candidate b).decl = frameContract b.decl := Body.elaborate_frame b
  have lower := congrArg claim.Holds rewritten
  change claim.Holds (o.candidate b).decl = claim.Holds b.decl at lower
  rwa [lower]

end Claim

theorem providers {o : Origin} (src : o.Produces raw mode excluded graph) (valid : Declared raw.procs) :
    Providers graph := Claim.providers (claim:=.callback) src valid

def Unsuppressed (p : Checked) := ∀ q ∈ p.procs, q.excludesExplicitFault = false

structure Recorded (p : Checked) : Prop where
  providers : Providers p
  faults : Unsuppressed p

theorem Recorded.visible (r : Recorded p) (n) : Requirements.VisibleFaults p n :=
  fun q mem _ _ _=>r.faults q mem

theorem recorded {o : Origin} (paid : o.Produces raw mode {} graph) (valid : Declared raw.procs) : Recorded graph :=
  ⟨providers paid valid,fun _ h => (paid.excluded h).trans (by simp)⟩

theorem checked (h : Vive.Core.check raw = .ok p) (valid : Declared raw.procs) : Recorded p := by
  obtain ⟨_,issue⟩ := check_bodies h
  exact recorded issue valid

theorem fromFiles (h : Vive.Compiler.fromFiles files = .ok p) : Recorded p := by
  obtain ⟨_,_,h⟩ := bind_ok h
  obtain ⟨_,parse_,h⟩ := bind_ok h
  exact checked h (modules parse_)

/-- Metadata of workers issued from ordinary lexical declarations. -/
structure Lexical (p : Checked) : Prop extends Recorded p where
  headers : ∀ q ∈ p.procs, Authored q.decl

theorem Lexical.unlinked (ok : Lexical p) (h : q ∈ p.procs) : Unlinked q.decl.nativeLeaf := (ok.headers q h).1

theorem Lexical.external (ok : Lexical p) : Requirements.External p := by
  refine ⟨?_,fun q h mode => ((ok.headers q h).2.2 mode).2,ok.providers.calls⟩
  intro q h outside slot mem derived
  have ext : q.decl.nativeLeaf.isSome || q.decl.isMethod := by
    by_cases h : q.decl.nativeLeaf.isSome || q.decl.isMethod
    · exact h
    exact (outside (by simpa [CheckedProc.LocalBody] using h)).elim
  obtain ⟨args,locals⟩ := (ok.headers q h).2.1 ext
  have clear : Clear q.decl.slots := List.forall_mem_append.mpr ⟨args,locals⟩
  rw [clear slot mem] at derived
  contradiction

theorem Lexical.checked (ok : Vive.Core.check raw = .ok p) (cb : Declared raw.procs)
    (hdr : ∀ d ∈ raw.procs, Authored d) : Lexical p := by
  obtain ⟨o,src⟩ := check_bodies ok
  exact ⟨recorded src cb,Claim.providers (claim:=.authored) src hdr⟩

theorem Lexical.files (h : Vive.Compiler.fromFiles fs = .ok p) : Lexical p := by
  obtain ⟨_,_,h⟩ := bind_ok h
  obtain ⟨_,parse_,h⟩ := bind_ok h
  exact Lexical.checked h (modules parse_) (Claim.modules (claim:=.authored) parse_)

end Callback
end ViveProofs.Typing.Producer.Protocol
