-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Linked.Split

/-! After a successful split, the larger partition still owns
    the original capacity. Rejoining the pieces succeeds under
    the same policy and recovers the original logical contents
    without a further allocation request. -/
namespace Vive.Core.Reference.Library.Collection

namespace Linked
open Transfer (Pair)
namespace Transfer.Pair
theorem capacity_ (x : Pair) (n : Nat) (b : Bool) : (x.step b n).src.arena.cap=x.src.arena.cap := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [step,ih]; exact Owned.pop_cap _ b
theorem policy_ (x : Pair) (n : Nat) (b : Bool) : (x.step b n).src.policy=x.src.policy := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [step,ih]; rfl
end Transfer.Pair
namespace Append
theorem sum_ (x : Pair) (b : Bool) : total (side x b)=total x := by cases b <;> first | rfl | exact Nat.add_comm ..
theorem environment (x : Pair) (b : Bool) : (side x b).src.mem=x.src.mem := by cases b <;> first | rfl | exact x.memory
theorem reserved (x : Pair) (h : total x ≤ x.dst.arena.cap) : ok x ∧ (prepare x).src.mem=x.src.mem := by
  have case_ : (request x).n.toNat≤(request x).arena.cap := by
    change (total x).toUInt64.toNat≤_; rw [UInt64.toNat_ofNat_of_lt' (fits x)]; exact h
  have eq : Reserve.after (request x)=Reserve.keep (request x) true := by rw [Reserve.after,if_pos case_]
  change (Reserve.after (request x)).ok=true ∧ (Reserve.after (request x)).state.mem=x.src.mem
  rw [eq]; exact ⟨rfl,x.memory⟩
theorem sending_ok (x : Pair) (b : Bool) (enough : total x≤(side x b).dst.arena.cap) :
    (sending x b).ok ∧ ((sending x b).result x).src.mem=x.src.mem := by
  let p := side x b
  obtain ⟨ok,stable⟩ := reserved (side x b) (by rw [sum_]; exact enough)
  simp only [sending,ok,Route.ok,Route.result]
  refine ⟨True.intro,?_⟩
  change (finish p b).dst.mem=_
  rw [(finish p b).memory,finish,Pair.step_mem]
  exact stable.trans (environment x b)
def enough (x : Pair) := total x≤(side x (reverse x)).dst.arena.cap
theorem admitted (h : enough x) : (route x).ok ∧ (result x).src.mem=x.src.mem := by
  unfold result route; split
  · exact ⟨rfl,rfl⟩
  split
  · exact ⟨rfl,x.memory⟩
  · exact sending_ok x _ h
end Append
namespace Split
theorem policy (x : Request) : (result x).src.policy=x.src.policy := by
  have p : (move x (backward x)).src.policy=x.src.policy := Transfer.Pair.policy_ ..
  unfold result response Append.side; split
  · exact p
  · exact (move x _).policy.trans p
theorem direction (x : Request) (h : inside x) : Append.reverse (result x)= !(backward x) := by
  obtain ⟨l,r⟩ := lengths x h
  rw [Append.reverse,l,r,backward]; by_cases yes : count x<tail x <;> simp [yes] <;> omega
private theorem original (x : Request) (h : inside x) :
    (Append.side (result x) (Append.reverse (result x))).dst=(move x (backward x)).src := by
  rw [direction x h,result,response]
  cases backward x <;> rfl
theorem reserve (x : Request) (h : inside x) : Append.enough (result x) := by
  obtain ⟨l,r⟩ := lengths x h
  rw [Append.enough,original x h,Append.total,l,r,move,Pair.capacity_]
  change count x+tail x≤x.src.arena.cap
  have p := x.src.capacity_le
  unfold inside length at h; unfold tail length
  omega
theorem rejoins (x : Request) (h : inside x) :
    let y := result x
    (Append.route y).ok ∧ (Append.result y).src.contents=x.src.contents ∧ (Append.result y).dst.contents=[] ∧
      (Append.result y).src.mem=(allocation x).final := by
  obtain ⟨l,r⟩ := parts x h
  obtain ⟨done,mem⟩ := Append.admitted (reserve x h)
  have joined := Append.concatenates (result x)
  rw [Append.expected,if_pos done,l,r,List.take_append_drop] at joined
  exact ⟨done,joined.1,joined.2,mem.trans (memory _)⟩
end Split
end Linked

end Vive.Core.Reference.Library.Collection
