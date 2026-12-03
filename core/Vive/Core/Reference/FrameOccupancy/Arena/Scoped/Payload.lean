-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Arena.Scoped.Exterior
import Vive.Core.Reference.FrameOccupancy.Arena.Recovery

namespace Vive.Core.Reference.Ownership.Arena.Scoped
open Machine
open FrameOccupancy.Composition (Inputs)

variable {c : Arena.Certificate src p entry} {x : Payload} {outside : Counts}

/-- Each observed serial instruction either retains the exact payload in
    place or recovers it at a concrete instruction into its declared slot. -/
theorem Serial.carried (s : Serial c policy args outside tags f ks m) (law : Certificate c)
    (supplied : Arena.Accounted p oracle) (step : Provider.Step p policy oracle f ks m host next after)
    (stored : x.stored m) :
    x.stored (memory next) ∨ ∃ g n, next = .next g ks n ∧ x.recovery f g m n := by
  cases step with
  | ordinary raw =>
    obtain ⟨_,here,_⟩ := s.active.now
    exact Arena.carried here stored s.store (s.access law) raw
  | foreign call =>
    cases call with
    | dispatch _ _ _ _ reply => exact .inl (Payload.keep stored (supplied.2 _ _ _ _ _ _ reply))

theorem Serial.lent (s : Serial c policy args outside tags f ks m) (law : Certificate c)
    (supplied : Arena.Accounted p oracle) (step : Provider.Step p policy oracle f ks m host next after)
    (stored : x.stored m) (owned : 0 < outside (.owner ⟨x.id,ty⟩)) : x.stored (memory next) := by
  rcases s.carried law supplied step stored with kept | ⟨g,n,rfl,_,_,_,_,_,_,taken⟩
  · exact kept
  obtain ⟨_,change_⟩ := law.step s.active s.rights s.store s.stack supplied step
  obtain ⟨_,_,ledger⟩ := change_.issued
  obtain ⟨_,_,open_⟩ := ledger.outsideOwner owned
  have still : ∃ xs, n.arenas[x.id]? = some xs := ⟨_,open_.arena⟩
  simp [taken.2.1] at still

/-- A caller-retained pool cannot be recovered by the callee. Every value
    it already holds, or has received at the cut, persists to the exit. -/
theorem Certificate.lentProvider (law : Certificate c) (typed : Inputs p.records c.root.decl args)
    (initial : Initial tags c.root.decl args m outside) (world : Valid p.records tags m)
    (funds : Asset.capacity.frame args + pending .capacity m ≤ m.held) (supplied : Arena.Accounted p oracle)
    (past : Provider.Prefix p policy oracle c.root args m host f ks mid middle)
    (stored : x.stored mid) (owned : 0 < outside (.owner ⟨x.id,ty⟩))
    (rest : Provider.Execution p policy oracle f ks mid middle stop n final) : x.stored n := by
  induction rest with
  | stop last =>
    obtain ⟨_,_,here,_⟩ := law.serialPrefix typed initial world funds supplied past
    exact here.lent law supplied last stored owned
  | next first _ ih =>
    obtain ⟨_,_,here,_⟩ := law.serialPrefix typed initial world funds supplied past
    exact ih (.next past first) (here.lent law supplied first stored owned)

theorem Certificate.lentPrefix (law : Certificate c) (typed : Inputs p.records c.root.decl args)
    (initial : Initial tags c.root.decl args m outside) (world : Valid p.records tags m)
    (funds : Asset.capacity.frame args + pending .capacity m ≤ m.held) (supplied : Arena.Accounted p oracle)
    (stored : x.stored m) (owned : 0 < outside (.owner ⟨x.id,ty⟩))
    (ran : Provider.Prefix p policy oracle c.root args m host f ks n final) : x.stored n := by
  induction ran with
  | begin => exact stored
  | next past step ih =>
    obtain ⟨_,_,here,_⟩ := law.serialPrefix typed initial world funds supplied past
    exact here.lent law supplied step ih owned

end Vive.Core.Reference.Ownership.Arena.Scoped
