-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.FrameSequence
import ViveProofs.CoreSyntax.Ebnf.StorageOp.Roles

/-! An alternative of operator families derives precisely the
    opcode and required operand sequence of one family. -/
namespace ViveProofs.CoreSyntax.Ebnf.StorageOp
open CoreSyntax.StorageOp (Role Family Fits)
open Grammar (Rule)

private theorem repeated (one : Single g r p) : Accepts g (.many r) ws ↔ ∀ x ∈ ws, p x := by
  rw [series (emit := fun x => [x]) (P := p)
    (fun ts => (one ts).trans (by simp only [and_comm]))]
  simp

private theorem extend_iff (s : Link g) (first : Single g r p) (ks : List Role) :
    Accepts g (extend r ks tail_) ws ↔ ∃ x xs, ws = x::xs ∧ p x ∧ Fits ks tail_ xs := by
  induction ks generalizing ws r p with
  | nil =>
    cases tail_ with
    | none =>
      rw [extend,first]
      constructor
      · rintro ⟨x,rfl,h⟩; exact ⟨x,[],rfl,h,rfl⟩
      · rintro ⟨x,_,rfl,h,rfl⟩; exact ⟨x,rfl,h⟩
    | some k =>
      rw [extend,sequence]
      simp only [repeated (s.single k)]
      constructor
      · rintro ⟨_,xs,rfl,word,all⟩
        obtain ⟨x,rfl,ok⟩ := (first _).mp word
        exact ⟨x,xs,rfl,ok,all⟩
      · rintro ⟨x,xs,rfl,ok,all⟩
        exact ⟨[x],xs,rfl,(first _).mpr ⟨x,rfl,ok⟩,all⟩
  | cons k ks ih =>
    rw [extend,sequence]
    constructor
    · rintro ⟨_,_,rfl,a,b⟩
      obtain ⟨x,rfl,tag⟩ := (first _).mp a
      obtain ⟨y,xs,rfl,ok,rest⟩ := (ih (s.single k)).mp b
      exact ⟨x,y::xs,rfl,tag,ok,rest⟩
    · rintro ⟨x,xs,rfl,tag,h⟩
      cases xs with
      | nil => contradiction
      | cons y ys =>
        exact ⟨[x],y::ys,rfl,(first _).mpr ⟨x,rfl,tag⟩,(ih (s.single k)).mpr ⟨y,ys,rfl,h⟩⟩

theorem Link.family (s : Link g) (f : Family) : Accepts g (StorageOp.group f) ws ↔ f.accepts ws := by
  rw [StorageOp.group,extend_iff s verbs]
  cases ws <;> simp [Family.accepts,and_assoc]

theorem alternativesOf {f : α → Rule} (ys : List α) :
    Accepts g (either f x ys) ws ↔ ∃ y ∈ x::ys, Accepts g (f y) ws := by
  induction ys generalizing x with
  | nil => simp [either]
  | cons h t ih => rw [either,choice,ih]; simp

end ViveProofs.CoreSyntax.Ebnf.StorageOp
