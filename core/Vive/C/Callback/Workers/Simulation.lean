-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Callback.Workers.Algebra
import Vive.C.Callback.Workers.Evaluate

/-! Transport a checked execution from symbolic values to concrete cells. Each selected branch and external response must hold under interpretation. The result identifies the actual calls, their arguments and edited referents. Larger derivation budgets preserve the result. -/
namespace Vive.C.Callback.Workers

structure Relates (f : Map W V X Y) (one : Host W V) (two : Host X Y) : Prop where
  relay : ∀ {sym params xs r}, one sym params xs = some r → two sym params (f.slots xs) = some (f.result r)

structure Lifts (f : Map W V X Y) (one : Step W V) (two : Step X Y) : Prop where
  lift : ∀ {w pc s out}, one w pc s = some out → two w pc (f.store s) = some (f.answer out)

namespace Lifts
variable {f : Map W V X Y} {g : Step W V} {k : Step X Y} {h : Host W V} {t : Host X Y}
variable (fg : Lifts f g k) (host : Relates f h t)

include fg in
theorem begin_ (ran : start g w ms xs = some out) : start k w ms (f.slots xs) = some (f.answer out) := by
  unfold start at *
  simp only [f.size,f.initial]
  split at ran
  · rw [if_pos ‹_›]; exact fg.lift ran
  · cases ran

include fg host in
theorem request (ran : lookup p h g site args = some out) :
    lookup p t k site (f.slots args) = some (f.answer out) := by
  simp only [lookup] at *
  cases found : find p site.symbol <;> rw [found] at ran
  · obtain ⟨r,reply,eq⟩ := Option.map_eq_some'.mp ran
    cases eq
    simp [host.relay reply,Answer.host,Map.answer,Map.leaf]
  · exact fg.begin_ ran

include fg host in
theorem invoke (ran : call p h g site w s = some out) :
    call p t k site w (f.store s) = some (f.answer out) := by
  unfold call at ran
  have valid : isolated s site.passing := by
    cases h : isolated s site.passing
    · rw [h] at ran; cases ran
    · rfl
  rw [if_pos valid] at ran
  obtain ⟨args,send,rest⟩ := Option.bind_eq_some.mp ran
  obtain ⟨result_,issued,rest⟩ := Option.bind_eq_some.mp rest
  obtain ⟨state,saved,more⟩ := Option.bind_eq_some.mp rest
  obtain ⟨last,back,finish⟩ := Option.bind_eq_some.mp more
  cases finish
  have to_ := fg.request host issued
  have resume_ := fg.lift back
  have returned : (f.answer result_).returned = ⟨result_.returned.status,f.slots result_.returned.slots⟩ := rfl
  simp [call,f.scope,valid,f.capture,send,to_,returned,f.restore,saved,resume_,f.join]

include fg host in
theorem next (alg : Preserves f a b) : Lifts f (step p h a g) (step p t b k) := by
  constructor
  intro w lbl s out ran
  unfold step at ran ⊢
  obtain ⟨block,fetch,body⟩ := Option.bind_eq_some.mp ran
  simp only [fetch,bind,Option.bind]
  cases block with
  | ret code =>
    cases body
    rw [f.params]
    rfl
  | extract i tag dst yes no =>
    obtain ⟨⟨l,r⟩,test,rest⟩ := Option.bind_eq_some.mp body
    simp [alg.extraction test,fg.lift rest]
  | call c => exact fg.invoke host body
  | fork _ => cases body
  | set writes l =>
    obtain ⟨next_,put_,rest⟩ := Option.bind_eq_some.mp body
    simp [alg.writes,put_,fg.lift rest]
  | borrow dst src next => simpa only [f.borrowed] using fg.lift body
  | head dst view y no =>
    obtain ⟨tag,test,rest⟩ := Option.bind_eq_some.mp body
    simp only [alg.compare test]
    cases tag <;> simp [f.borrowed,fg.lift rest]
  | branch pred x y yes no =>
    obtain ⟨tag,test,rest⟩ := Option.bind_eq_some.mp body
    simp [alg.compare test,fg.lift rest]
end Lifts

variable {f : Map W V X Y} (alg : Preserves f a b) (host : Relates f h t)
include alg host

theorem Preserves.run (n extra : Nat) : Lifts f (run p h a n) (run p t b (extra+n)) := by
  induction n with
  | zero => constructor; intro w pc s out impossible; cases impossible
  | succ n ih => exact ih.next host alg

theorem Preserves.exec (ran : exec p h a n sym ms args = some out) (enough : n ≤ fuel) :
    exec p t b fuel sym ms (f.slots args) = some (f.answer out) := by
  obtain ⟨w,found,body⟩ := Option.bind_eq_some.mp ran
  have fg := alg.run (p := p) host n (fuel-n)
  rw [Nat.sub_add_cancel enough] at fg
  simp only [Workers.exec,found,bind,Option.bind]
  exact Lifts.begin_ fg body

end Vive.C.Callback.Workers
