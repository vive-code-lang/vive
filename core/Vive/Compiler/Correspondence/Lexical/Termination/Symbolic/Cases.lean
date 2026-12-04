-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Termination.Symbolic.Forms
import Vive.Compiler.Correspondence.Lexical.Assumptions

/-! A symbolic path carries the branch tests needed by its result.
    Combining paths conjoins their tests. Unknown predicates retain
    both alternatives. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace Termination
namespace Symbolic
abbrev Conditions := Tests
abbrev Holds (v : Inputs) (xs : Conditions) := xs.hold v

private def predicate (t : Term) : Test :=
  match t with
  | .select k x y p q => if p = .lit 1 ∧ q = .lit 0 then ⟨k,x,y⟩ else ⟨.equal,t,.lit 1⟩
  | _ => ⟨.equal,t,.lit 1⟩

private theorem predicate_holds (t : Term) : (predicate t).holds v ↔ t.eval v = 1 := by
  have plain (t : Term) : (Test.mk .equal t (.lit 1)).holds v ↔ t.eval v = 1 := UInt64.toNat_inj
  unfold predicate
  split
  · split
    · rename_i h
      rcases h with ⟨rfl,rfl⟩
      simp [Test.holds,Term.eval]
    · apply plain
  · apply plain

private def required (t : Term) (yes : Bool) := if yes then predicate t else (predicate t).other

private theorem guarded (v : Inputs) (t : Term) (h : (t.eval v == 1) = b) : (required t b).holds v := by
  cases b
  · exact (Test.holds_other _).mpr (fun ok => by rw [(predicate_holds t).mp ok] at h; cases h)
  · exact (predicate_holds t).mpr (beq_iff_eq.mp h)

theorem Holds.append (h : Holds v a) (g : Holds v b) : Holds v (a++b) := by
  intro p member
  exact (List.mem_append.mp member).elim (h p) (g p)

abbrev Cases (α : Type) := List (Conditions × α)

def unit (x : α) : Cases α := [([],x)]

def follow (left : Cases α) (right : α → Cases β) : Cases β :=
  left.flatMap fun (cs,v) => (right v).map fun (more,x) => (cs++more,x)

def assume_ (e : Option Term) (which : Bool) (xs : Cases α) : Cases α :=
  match e with
  | none => xs
  | some t => xs.map fun (cs,q) => ((required t which)::cs,q)

def Possible (v : Inputs) (choices : Cases α) (post : α → Prop) :=
  ∃ cond x, (cond,x) ∈ choices ∧ Holds v cond ∧ post x

namespace Possible
variable {post : α → Prop}

theorem unit (ok : post x) : Possible v (unit x) post := ⟨[],x,by simp [Symbolic.unit],by simp [Holds,Tests.hold],ok⟩

theorem follow {rest : α → Cases β} (h : Possible v cases_ post) (next : ∀ x, post x → Possible v (rest x) out) :
    Possible v (follow cases_ rest) out := by
  obtain ⟨cs,x,h,yes,one⟩ := h
  obtain ⟨ds,y,k,no,two⟩ := next x one
  exact ⟨_,y,List.mem_flatMap.mpr ⟨_,h,List.mem_map.mpr ⟨_,k,rfl⟩⟩,yes.append no,two⟩

theorem left (h : Possible v a p) : Possible v (a++b) p := by
  obtain ⟨cs,x,found,rest⟩ := h
  exact ⟨cs,x,List.mem_append_left _ found,rest⟩

theorem right (h : Possible v b p) : Possible v (a++b) p := by
  obtain ⟨cs,x,found,rest⟩ := h
  exact ⟨cs,x,List.mem_append_right _ found,rest⟩

theorem assume_ (h : Possible v xs p) (eq : Word v t w) (match_ : (w == 1) = b) :
    Possible v (assume_ t b xs) p := by
  cases t with
  | none => exact h
  | some a =>
    obtain ⟨cs,x,hit,holds,out⟩ := h
    refine ⟨_,x,List.mem_map.mpr ⟨_,hit,rfl⟩,?_,out⟩
    intro pair mem
    rcases List.mem_cons.mp mem with rfl|tail
    · exact guarded v a (by rwa [eq rfl])
    · exact holds _ tail

end Possible

def readOne (xs : Cases PacketForm) := follow xs fun form =>
  match form.scalar with
  | some t => unit t
  | none => []

theorem Possible.single (h : Possible v xs (fun p => PacketForm.Fits v p [x])) :
    Possible v (readOne xs) (fun t => Word v t x) := by
  apply Possible.follow h
  intro s ok
  obtain ⟨t,hit,w⟩ := ok.scalar
  simp only [hit]
  exact Possible.unit (@w)

end Symbolic

end Termination

end Vive.Compiler.Correspondence.Lexical
