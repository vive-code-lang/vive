-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Frozen
import Vive.C.Service.Body.Scheduling.Choices

/-!
# Protecting peer storage across actual turns

For each selector representative, consider every value of the
current deferred runtime question. Each turn must retain each
parked sibling's inputs and reachable storage.
-/
namespace Vive.C.Service.Body.Scheduling

def every (test : α → Bool) : Effect α → Bool
  | .fixed v => test v
  | .branch f | .channel f | .cancel f | .allocate _ f => test (f false) && test (f true)
  | .submit f => test (f false false) && test (f false true) && test (f true false) && test (f true true)

theorem run_ok (ok : every test e) : test (e.run cfg) := by
  cases e <;> simp only [Effect.run,every,Bool.and_eq_true] at *
  case fixed => assumption
  case branch => cases cfg.branch <;> simp_all
  case channel => cases cfg.channelIO <;> simp_all
  case cancel => cases cfg.cancel <;> simp_all
  case allocate tag f => cases admits cfg tag <;> simp_all
  case submit => cases cfg.deliver <;> cases cfg.ack <;> simp_all

private def protected_ (peers : List Peer) (s : State) : Option Turn → Bool
  | some turn => peers.all (·.intact s.2 (turn.apply s).2)
  | _ => true

def guardPeers (defs : Definitions) (s : State) (started := true) : Bool :=
  s.1.selectors.all fun i =>
    let peers := s.1.peers i
    peers.isEmpty || every (protected_ peers s) (visit defs i started s.2 s.1)

def Shield (defs : Definitions) (s : State) (started := true) :=
  ∀ cfg i t, (step defs i started s).run cfg = some t → ∀ p ∈ s.1.peers i, p.Frozen s.2 t.2

theorem shield (ok : guardPeers defs s started) : Shield defs s started := by
  intro cfg i t took p hold
  obtain ⟨j,mem,eq,others⟩ := representative_with_peers (defs := defs) (started := started) (w := s.2) s.1 i
  have hit := List.all_eq_true.mp ok j mem
  have used : (s.1.peers i).isEmpty = false := by
    cases ss : s.1.peers i <;> simp_all
  simp only [others,used,Bool.false_or,eq] at hit
  have good := run_ok (cfg := cfg) hit
  rw [step,Effect.run_map] at took
  obtain ⟨turn,ran,rfl⟩ := Option.map_eq_some'.mp took
  rw [ran] at good
  exact Peer.sound (List.all_eq_true.mp good p hold)

end Vive.C.Service.Body.Scheduling
