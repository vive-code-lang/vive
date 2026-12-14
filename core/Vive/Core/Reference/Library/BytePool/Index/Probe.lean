-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.BytePool.Index.Model
import Vive.Core.Reference.Library.ByteProbe.Read

namespace Vive.Core.Reference.Library.BytePool.Index
open Machine Adapter
variable {p : Checked} {q : CheckedProc} (c : Certificate p q) (x : Request)

def spec (x : Request) : Call :=
  let v := x.probe
  ⟨v.args .borrow,x.r.mem,x.r.policy,v.search.depth,v.answer.isSome,
    v.result .borrow v.search.cursor v.answer,x.r.mem⟩

def Certificate.cost (c : Certificate p q) : Cost := ⟨c.price+17,c.price+12⟩

include c in
theorem runs : (spec x).runs p q (c.cost.bound x.probe.search.depth) := by
  let v := x.probe
  let s := v.search
  have votes := vote x c
  have valid : s.Valid := v.valid
  have back (i : Nat) (inside : i≤s.depth) (n : Nat) (rest : v.reaches .borrow p q n (s.pos i)) :
      v.reaches .borrow p q (n+(c.price+12)*i) (s.pos 0) := by
    induction i generalizing n with
    | zero => exact rest
    | succ i ih =>
      have lt : i<s.depth := by omega
      obtain ⟨y,hit,no⟩ := MapProbe.Search.before lt
      rw [←valid.advance lt] at rest
      have step_ := ByteProbe.passes v c votes _ _ hit (Bool.eq_false_iff.mp no) _ rest
      have more : v.reaches .borrow p q (n+(c.price+12)) (s.pos i) := by
        intro h k
        apply Returns.extend (step_ h k)
        unfold ByteProbe.fee;split <;>omega
      rw [Nat.mul_succ,show n+((c.price+12)*i+(c.price+12))=n+(c.price+12)+(c.price+12)*i by omega]
      exact ih (by omega) _ more
  have walk := back _ (Nat.le_refl _) _ (ByteProbe.stop v c votes)
  rw [valid.start] at walk
  have claim := ByteProbe.probe v c walk
  apply Returns.extend claim
  change c.price+10+(c.price+12)*s.depth+7 ≤ c.price+17+(c.price+12)*s.depth
  omega

end Vive.Core.Reference.Library.BytePool.Index
