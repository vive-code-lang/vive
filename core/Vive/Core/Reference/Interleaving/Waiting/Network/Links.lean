-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Waiting.Protocol

/-! Project the publication component of a combined service call without
    changing its low-level operation, event, split or rejoin. -/
namespace Vive.Core.Reference.Interleaving.Waiting.Network
open Authority (Store runtime event resolve)

deriving instance Hashable for Publish.Message, Publish.Reader, Frame.Cut
deriving instance DecidableEq, Hashable for Publish.Raw, AtomicLibrary.Local

abbrev Reader := Option AtomicLibrary.Local
abbrev Cut := Frame.Cut Unit
abbrev pub := Frame.runtime (AtomicLibrary.runtime Standard.ticket)

variable {a : Language.Runtime X A C E G} {b : Language.Runtime Y B K F W}

theorem left (ran : (Link.runtime a b).prim (.inl op) x g e = some (.next ok y h)) :
    a.prim op x.1 g.1 e.1 = some (.next ok y.1 h.1) ∧ y.2 = x.2 ∧ h.2 = g.2 := by
  obtain ⟨eff,raw,same⟩ := Option.map_eq_some'.mp ran
  cases eff <;> cases same
  exact ⟨raw,rfl,rfl⟩

theorem right (ran : (Link.runtime a b).prim (.inr op) x g e = some (.next ok y h)) :
    b.prim op x.2 g.2 e.2 = some (.next ok y.2 h.2) ∧ y.1 = x.1 ∧ h.1 = g.1 := by
  obtain ⟨eff,raw,same⟩ := Option.map_eq_some'.mp ran
  cases eff <;> cases same
  exact ⟨raw,rfl,rfl⟩

private theorem splitLink (ran : (Link.runtime a b).split k x = some (l,r)) :
    a.split k.1 x.1 = some (l.1,r.1) ∧ b.split k.2 x.2 = some (l.2,r.2) := by
  obtain ⟨⟨_,_⟩,first,rest⟩ := Option.bind_eq_some.mp ran
  obtain ⟨⟨_,_⟩,last,done_⟩ := Option.bind_eq_some.mp rest
  cases done_
  exact ⟨first,last⟩

private theorem joinLink (ran : (Link.runtime a b).join k l r = some x) :
    a.join k.1 l.1 r.1 = some x.1 ∧ b.join k.2 l.2 r.2 = some x.2 := by
  obtain ⟨_,first,rest⟩ := Option.bind_eq_some.mp ran
  obtain ⟨_,last,done_⟩ := Option.bind_eq_some.mp rest
  cases done_
  exact ⟨first,last⟩

theorem splitReader (ran : Scheduler.partition k x = .ok (l,r)) :
    pub.split k.2.1 x.2.1 = some (l.2.1,r.2.1) := by
  change (runtime.split k x).elim _ pure = _ at ran
  cases ok : runtime.split k x <;> rw [ok] at ran <;> cases ran
  exact (splitLink (splitLink ok).2).1

theorem joinReader (ran : Scheduler.rejoin k l r = .ok x) :
    pub.join k.2.1 l.2.1 r.2.1 = some x.2.1 := by
  change (runtime.join k l r).elim _ pure = _ at ran
  cases ok : runtime.join k l r <;> rw [ok] at ran <;> cases ran
  exact (joinLink (joinLink ok).2).1

end Vive.Core.Reference.Interleaving.Waiting.Network
