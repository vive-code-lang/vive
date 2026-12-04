-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Joined.Public

/-! The attainable handshake results have the protocol’s four outcomes and fresh non-null identities for any successful creations. The first two responses identify those creations even when the caller later refuses a launch. -/
namespace Vive.C.Sync.Joined

open Scheduled (Note Step History)
open Atomic (Heap)
variable {h k : Heap}

def permitted (base : Heap) : Option UInt64 → Prop
  | none => True
  | some k => base k = none ∧ k ≠ 0

def allocated (base : Heap) (xs : List Note) :=
  permitted base (xs[0]?.bind (·.reply.output)) ∧ permitted base (xs[1]?.bind (·.reply.output))

def Possible (cfg : Config) (seed : UInt64) (base : Heap) (log : List Note) (out : Option UInt64) :=
  Result cfg seed log out ∧ allocated base log

private theorem permit {id : UInt64} (s : Step text h (created v (some id)) k) : permitted h (some id) := by
  obtain ⟨_,ok,_⟩ := s
  cases ok
  exact ⟨by assumption,by assumption⟩

private theorem both (lib : Atomic.Checked text) (hist : History text h (opening seed a b ++ xs) k) (diff : a ≠ b) :
    allocated h (opening seed a b ++ xs) := by
  obtain ⟨_,first,tail⟩ := peel hist
  obtain ⟨_,second,_⟩ := peel tail
  obtain ⟨_,rfl⟩ := fresh lib first
  obtain ⟨free,pos⟩ := permit second
  rw [other diff.symm] at free
  exact ⟨permit first,free,pos⟩

theorem Result.possible (result : Result cfg seed log out) (lib : Atomic.Checked text) (hist : History text h log k) :
    Possible cfg seed h log out := by
  refine ⟨result,?_⟩
  cases result with
  | denied => exact ⟨True.intro,True.intro⟩
  | undone => obtain ⟨_,op,_⟩ := peel hist; exact ⟨permit op,True.intro⟩
  | refused d | launched d _ => exact both lib hist d

end Vive.C.Sync.Joined
