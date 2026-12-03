-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Interference.Action
import ViveProofs.Concurrency.Confluence.Bytes

/-! Writes require independence only against other currently enabled
    workers. A frame-local instruction commutes with every action on
    the shared store, even an action that can alter allocator state. -/
namespace ViveProofs.Concurrency.Interference
open Vive.Core Reference
open Confluence (Thread Job)

private theorem feasible {q : Proc} (simple : Confluence.basic i) : basic q i := by
  cases i <;> try rfl
  case step op _ _ => cases op <;> first | contradiction | rfl

theorem supported {d : Proc} (simple : Confluence.instruction i) : allowed d i := by
  cases i <;> try rfl
  case step op _ _ => cases op <;> first | contradiction | rfl

private theorem take {a : Thread} (simple : a.eligible) (ran : advance p cfg policy a m = .ok (u,z)) (other : Memory) :
    advance p cfg policy a other = .ok (u,Confluence.apply other a.write) := by
  cases pc : a.frame.proc.code[a.frame.pc]? <;> simp only [Thread.eligible,pc,Option.any] at simple
  · contradiction
  rcases Confluence.alternatives simple with simple | ⟨y,n,rfl⟩ | ⟨y,n,rfl⟩
  · have ok : a.frame.proc.code[a.frame.pc]?.any Confluence.basic := by rw [pc]; exact simple
    rw [ordinary pc (feasible simple)] at ran ⊢
    cases before : Machine.advance p policy a.frame a.stack m <;> simp only [before,Except.map] at ran
    · contradiction
    cases ran
    exact Confluence.replayed ok before other
  · simp only [advance,Interleaving.hit pc] at ran ⊢
    cases ran
    simp [Thread.write,pc,Confluence.record,Confluence.apply]
  · simp only [advance,Interleaving.hit pc] at ran ⊢
    cases before : Confluence.fork p policy a n <;> simp only [before,Except.map] at ran
    · contradiction
    cases ran
    simp [Thread.write,pc,Confluence.record,Confluence.apply,Except.map]

theorem vary {a : Thread} (simple : a.eligible) (ran : advance p cfg policy a m = .ok (u,z)) :
    z = Confluence.apply m a.write := congrArg Prod.snd (Except.ok.inj (ran.symm.trans (take simple ran m)))

def Compatible (m : Memory) (a b : Thread) := ∀ {x y}, a.write = some x → b.write = some y → x.view.region < m.regions.size → x.compatible y

theorem Commute.symm (c : Commute f a b m) : Commute f b a m := by
  intro _ _ _ _ x y
  obtain ⟨z,left,right⟩ := c y x
  exact ⟨z,right,left⟩

theorem Commute.frame {a : Thread} (allowed : a.eligible) (quiet : a.write = none) :
    Commute (advance p cfg policy) a b m := by
  intro _ _ _ after x y
  have same := vary allowed x
  simp only [quiet,Confluence.apply,Option.elim_none] at same
  subst_vars
  exact ⟨after,y,by simpa [quiet,Confluence.apply] using take allowed x after⟩

theorem Commute.stores {a b : Thread} (left : a.eligible) (right : b.eligible) (ok : Compatible m a b) :
    Commute (advance p cfg policy) a b m := by
  intro _ _ _ _ x y
  have le := vary left x
  have re := vary right y
  subst_vars
  have second := take left x (Confluence.apply m b.write)
  refine ⟨_,take right y (Confluence.apply m a.write),?_⟩
  rw [second]
  cases a_ : a.write <;> cases b_ : b.write <;> try rfl
  simp only [Confluence.apply,Option.elim_some,Confluence.Field.commute_present (ok a_ b_)]

end ViveProofs.Concurrency.Interference
