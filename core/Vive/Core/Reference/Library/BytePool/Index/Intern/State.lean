-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.BytePool.Index.Intern.Laws

namespace Vive.Core.Reference.Library.BytePool.Index.Intern
open WordMap
structure Phase where
  index : Write.Case
  appends : Bool
  deriving DecidableEq

namespace Phase
def all := Write.Case.all.flatMap fun c => [mk c false,mk c true]
theorem covers (s : Phase) : s∈all := by obtain ⟨k,v⟩ := s;cases k <;>cases v <;>decide
def hit (s : Phase) := s.index == .hit
def placed (s : Phase) := s.index.ok && !s.hit
def publish (s : Phase) := s.placed && s.appends
def ok (s : Phase) := s.hit || s.publish
end Phase

structure State (s : Phase) where
  x : Input
  sample : Write.Sample s.index Spelling
  plan : sample.r = x.write
  grant : x.append.ok = s.appends

namespace State
theorem covers (x : Input) : ∃ s, ∃ a : State s, a.x=x := by
  obtain ⟨k,v,h⟩ := Write.Sample.covers x.write
  exact ⟨⟨k,x.append.ok⟩,⟨x,v,h,rfl⟩,rfl⟩
variable (a : State s)
theorem hit : a.x.found=s.hit := by unfold Input.found;rw [←a.plan];exact a.sample.found
theorem alloc : a.x.write.allocation.ok=s.index.ok := by rw [←a.plan];exact a.sample.ok
theorem placed : a.x.placed=s.placed := by
  change (a.x.write.allocation.ok && !a.x.found)=_
  rw [a.alloc,a.hit];rfl
theorem published : a.x.published=s.publish := by unfold Input.published;rw [a.placed,a.grant];rfl
theorem ok : a.x.ok=s.ok := by unfold Input.ok;rw [a.hit,a.published];rfl
theorem found : a.x.toRequest.result=if s.hit then some a.x.write.old else none := by
  have h : a.x.toRequest.result.isSome=s.hit := a.hit
  change _=if s.hit then some (a.x.toRequest.result.getD 0) else none
  cases e:a.x.toRequest.result <;>simp_all
theorem stays (h : s.hit) : a.x.write.next=a.x.t ∧ a.x.write.allocation.mem=a.x.r.mem := by
  have e := a.x.write.local_ (.inl (a.hit.trans h))
  unfold Write.Request.next;rw [e];exact ⟨rfl,rfl⟩

end State
end Vive.Core.Reference.Library.BytePool.Index.Intern
