-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Linked.Topology

/-! Editing one forward or backward link preserves the opposite
    link and all unrelated nodes. Relinking a segment endpoint
    changes only its specified exterior neighbor. -/
namespace Vive.Core.Reference.Library.Collection

namespace Linked
variable {a : Arena}
theorem address_ne (x y : Link) (b c : Bool) (p : x≠0) (q : y≠0) (h : x≠y ∨ b≠c) :
    addr x b≠addr y c := by
  have eq := injective p q
  unfold addr
  cases b <;> cases c <;> simp_all <;> omega
namespace Arena
def space (a : Arena) (h : Link) (b : Bool) := addr h b<a.links.size
theorem exists_link (h : a.near l b=some x) : a.space l b := (Array.getElem?_eq_some_iff.mp h).1
def write (a : Arena) (n : Link) (b : Bool) (x : Link) := {a with links:=a.links.set! (addr n b) x}
@[simp] theorem sizes (a : Arena) (n b x) : (a.write n b x).links.size=a.links.size := by simp [write]
theorem stored (h : a.space n b) (x) : (a.write n b x).near n b=some x := by
  unfold space at h; simp [near,write,h]
theorem elsewhere (n m : Link) (b c : Bool) (x : Link) (p : n≠0) (q : m≠0) (d : n≠m ∨ b≠c) :
    (a.write n b x).near m c=a.near m c := by simp [near,write,address_ne _ _ _ _ p q d]
theorem At.stable (node : a.At p m q) (pos : n≠0) (d : n≠m.id) (b x) : (a.write n b x).At p m q := by
  have eq := fun c => elsewhere (a:=a) n m.id b c x pos node.valid.1 (.inl d)
  exact ⟨node.valid,node.item,by rw [eq,node.before],by rw [eq,node.after]⟩
theorem At.redirectPrev (node : a.At p m q) (x) : (a.write m.id true x).At x m q :=
  ⟨node.valid,node.item,stored (exists_link node.before) _,by rw [elsewhere _ _ _ _ _ node.valid.1 node.valid.1 (.inr (by decide)),node.after]⟩
theorem At.redirectNext (node : a.At p m q) (x) : (a.write m.id false x).At p m x :=
  ⟨node.valid,node.item,by rw [elsewhere _ _ _ _ _ node.valid.1 node.valid.1 (.inr (by decide)),node.before],stored (exists_link node.after) _⟩
theorem untouched (chain : a.chain p xs q) (pos : n≠0) (d : n ∉ ids xs) (b x) : (a.write n b x).chain p xs q :=
  copy chain (fun m h _ _ at_ => at_.stable pos (fun e => d (List.mem_map.mpr ⟨m,h,e.symm⟩)) b x)

def connectEnd (a : Arena) (n : Link) (b : Bool) (x : Link) :=
  if n=0 then (if b then {a with back:=x} else {a with front:=x}) else a.write n b x
theorem intact (chain : a.chain p xs q) (d : n≠0 → n ∉ ids xs) (b x) : (a.connectEnd n b x).chain p xs q := by
  unfold connectEnd; split
  · split <;> apply copy chain <;> intro _ _ _ _ at_ <;> exact ⟨at_.valid,at_.item,at_.before,at_.after⟩
  · rename_i nz; exact untouched chain nz (d nz) b x
theorem left (chain : a.chain p xs q) (uni : distinct xs) (x) :
    (a.connectEnd (first xs) true x).chain x xs q := by
  cases xs with
  | nil => exact True.intro
  | cons n ns =>
    obtain ⟨cur,tail⟩ := chain
    rw [head,connectEnd,if_neg cur.valid.1]
    exact ⟨cur.redirectPrev _,untouched tail cur.valid.1 (List.nodup_cons.mp uni).1 _ _⟩
theorem right (chain : a.chain p xs q) (uni : distinct xs) (x) :
    (a.connectEnd (last xs) false x).chain p xs x := by
  cases e : xs.reverse with
  | nil => have empty : xs=[] := by simpa using e
           rw [empty]; exact True.intro
  | cons n ns =>
    have shape : xs=ns.reverse++[n] := by rw [←List.reverse_reverse xs,e,List.reverse_cons]
    rw [shape] at chain uni ⊢
    obtain ⟨h,cur⟩ := (end_iff _ _).mp chain
    rw [end_snoc,connectEnd,if_neg cur.valid.1,end_iff]
    have new_ := (split_unique _ _).mp uni
    exact ⟨untouched h cur.valid.1 (new_.2.2.symm _ (by simp [ids])) _ _,cur.redirectNext _⟩
end Arena
end Linked

end Vive.Core.Reference.Library.Collection
