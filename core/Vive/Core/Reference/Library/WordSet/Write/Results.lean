-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Write.Branch

/-! State reservation and insertion as operations on the
    logical set. A duplicate and a reservation already covered
    by the capacity preserve the entire state. Refusal preserves
    the owner and the retained allocation count. -/
namespace Vive.Core.Reference.Library.WordSet.Write
variable {K : Type} [Key K] [QueryKey K] [DecidableEq K]

variable {r : Request K}
def out (b : Bool) (x : Request K) (o : Rehash.Outcome K) (add : Bool) :=
  #[some o.t.owner,some (argument b x),word (flag (!o.ok)),word (flag add)]
def updates (insert : Bool) (x : Request K) := insert && (outcome insert x).ok && !x.has
theorem adds {k : Path b} (h : validPath r k) : k.adds=(b && k.ok && !r.has) := by
  cases b
  · cases k <;> rfl
  have eq := contains h; rw [eq]
  cases k <;> first | rfl | (rename_i v; cases v <;> rfl)
theorem form (b) (r : Request K) : output (path b r) r = out b r (outcome b r) (updates b r) := by
  unfold out output; rw [adds (chosen b r)]; rfl

theorem reserves (r : Request K) :
    let o := outcome false r
    o.t.items=r.t.items ∧ (o.ok→need r≤o.t.cap) := by
  have h := chosen false r
  unfold outcome
  cases e : path false r <;> rw [e] at h
  case overflow => exact ⟨rfl,fun yes => by contradiction⟩
  case size => exact ⟨rfl,fun yes => by contradiction⟩
  case issue b =>
    change (proposal false r).t.items=_ ∧ (b → need r ≤ (proposal false r).t.cap)
    refine ⟨items false r,fun ok => ?_⟩
    rw [approved (h.2.2.trans ok)]
    exact capacity h.2.1 h.1

theorem noSpace (r : Request K) (h : 2^64 ≤ need r) : outcome false r=⟨false,r.t,r.mem⟩ := by
  have no : ¬within r := Nat.not_lt.mpr h
  simp only [outcome,path,choose,reserve,dif_neg no]; rfl
theorem spare (r : Request K) (le : need r≤r.t.cap) : outcome false r=⟨true,r.t,r.mem⟩ := by
  have n : within r := Nat.lt_of_le_of_lt le (cap_fit r.valid.fits)
  have v : width false r=⟨true,r.t.cap⟩ := by
    change Growth.choose r.t.cap (need r).toUInt64.toNat=_
    rw [UInt64.toNat_ofNat_of_lt' n,Growth.choose,if_pos le]
  have eq : proposal false r=⟨true,r.t,r.mem⟩ := Rehash.keeps _ (congrArg Growth.Width.value v)
  have p : path false r=.issue true := by simp [path,choose,reserve,n,plan,v,eq]
  rw [outcome,p]
  change (Rehash.Outcome.mk true (proposal false r).t (proposal false r).mem)=_
  rw [eq]
theorem duplicate (r : Request K) (has : r.key∈r.t.items) : outcome true r=⟨true,r.t,r.mem⟩ := by
  have ok : r.has=true := decide_eq_true has
  simp only [outcome,path,choose,insert,dif_pos ok]; rfl

theorem inserted (r : Request K) (yes : (outcome true r).ok) (no : r.key∉r.t.items) :
    Added r.t.items (outcome true r).t.items r.key := by
  let k := path true r
  have ok : k.ok=true := yes
  have e : r.has=false := decide_eq_false no
  have v := adds (chosen true r)
  change k.adds=(true && k.ok && !r.has) at v
  rw [ok,e] at v
  change k.adds=true at v
  have h := base k r
  change Added r.t.items (result k r).t.items r.key
  simp only [result,v,↓reduceIte]
  rw [←h.2]; exact Supply.added h.1
theorem updated (r : Request K) (ok : (outcome true r).ok) (w) :
    w∈(outcome true r).t.items ↔ w=r.key ∨ w∈r.t.items := by
  by_cases mem : r.key∈r.t.items
  · rw [duplicate r mem]
    exact ⟨Or.inr,fun h => h.elim (fun e => e.symm ▸ mem) id⟩
  · exact (inserted r ok mem).mem w
theorem available (r : Request K) (room : Supply.available r.t) :
    let o := outcome true r
    o.ok ∧ o.mem=r.mem ∧ o.t.cap=r.t.cap := by
  have h : ¬wanted true r := by
    rintro ⟨_,z,eq⟩; rcases room with k | k <;> first | contradiction | omega
  have v := chosen true r
  unfold outcome
  cases e : path true r <;> rw [e] at v <;> first
    | exact False.elim (h v.1)
    | exact ⟨rfl,rfl,sized _ r⟩
theorem room (r : Request K) (le : r.t.len<r.t.cap) : Supply.available r.t := by
  by_cases e : r.t.holes=[]
  · right
    have eq : r.t.len=r.t.top := Supply.size (Supply.full r.valid e)
    rwa [←eq]
  · exact .inl e
theorem unchanged (r : Request K) (deny : (outcome b r).ok=false) :
    (outcome b r).t=r.t ∧ (outcome b r).mem.held=r.mem.held := by
  have old := changed (chosen b r) deny
  have n := held (path b r) r
  rw [old,Nat.sub_self,Nat.mul_zero,Nat.add_zero] at n
  exact ⟨old,n⟩

end Vive.Core.Reference.Library.WordSet.Write
