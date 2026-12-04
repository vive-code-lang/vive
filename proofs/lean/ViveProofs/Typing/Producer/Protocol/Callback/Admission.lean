-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.Protocol.Callback.Lowered
import Vive.Core.Check.Visibility
import Vive.Core.Check.Permissions
import Vive.Compiler.Load

/-! Through checking, callbacks retain their owning native declaration. Ordinary source admission suppresses no explicit faults. -/
namespace ViveProofs.Typing.Producer.Protocol

open Vive.Core

namespace Callback

open Admission Result

private theorem family (h : Check.floatImplementations s d = .ok ps) (ok : Provider d) : Declared ps := by
  obtain ⟨_,_,h⟩ := bind_ok h
  obtain ⟨_,_,h⟩ := bind_ok h
  cases h
  intro q mem
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
  exact ok

private theorem published (p : Publication scope u v) (ok : Provider u) : Provider v := by
  cases p with
  | ordinary _ decl absent =>
    intro leaf
    have same := congrArg Proc.nativeLeaf decl
    change v.nativeLeaf = u.nativeLeaf at same
    exact absent (ok (same.symm.trans leaf))
  | family _ _ emit mem => exact family emit ok _ mem

private theorem lowered (done : Admission.lowerSlices again p [] {} none = .ok (l,w,a,r)) (valid : Declared p.procs) :
    Declared l.procs := by
  cases again
  · exact slices done valid
  cases done
  exact valid

private theorem declarations (done : bindBodies p mode {} none = .ok bound) (valid : Declared p.procs) :
    Declared bound.source.procs := by
  obtain ⟨trace⟩ := scope_trace done
  have start : Declared trace.expanded := by
    intro d mem
    obtain ⟨s,source,made⟩ := mapM_produced trace.expand mem
    exact expand made (valid s source)
  have joined := parallel (p:={p with procs:=trace.expanded}) start trace.providers
  have parts := lowered trace.split joined
  have placed := installed parts trace.bind
  intro d mem
  obtain ⟨src,decl,worker⟩ := trace.owned mem
  exact published worker (placed src decl)

private theorem resolved (done : resolveBody p scope methods d = .ok b) (ok : Provider d) : Provider b.decl := by
  intro leaf
  have eq := congrArg Proc.nativeLeaf (resolveBody_contract done)
  unfold declaredContract at eq
  have original : d.nativeLeaf = none := by split at eq <;> exact eq.symm.trans leaf
  rcases resolveBody_callback done with same | ⟨n,ts,_,call,_⟩
  · exact same.trans (ok original)
  rw [ok original] at call
  contradiction

theorem providers {o : Origin} (src : o.Produces raw mode excluded graph) (valid : Declared raw.procs) :
    Providers graph := by
  obtain ⟨unit,bound,same,_⟩ := src.bound
  have raw_ := declarations bound valid
  rw [same] at raw_
  intro q mem
  obtain ⟨_,member,b,read_,frame⟩ := src.frame mem
  have header := resolved read_ (raw_ _ member)
  have keep := congrArg Provider frame.decl
  change Provider q.decl = Provider (o.candidate b).decl at keep
  rw [keep]
  have rewritten : frameContract (o.candidate b).decl = frameContract b.decl := Body.elaborate_frame b
  have lower := congrArg Provider rewritten
  change Provider (o.candidate b).decl = Provider b.decl at lower
  rwa [lower]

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

end Callback

end ViveProofs.Typing.Producer.Protocol
