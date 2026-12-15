-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.StructuralKeys.Sites.Invoke

namespace ViveProofs.Libraries.StructuralKeys

open Vive.Core Reference Library IndexedSort

open Vive.Compiler.Correspondence
open Sites (Holds put)

@[simp] theorem Plan.same_refl (k : Plan) (x : Value) : k.same x x := by simp [k.tied,k.order.refl]

theorem Answer.refl (op : Relation) (k : Plan) (x : Value) : Answer op k x x 1 := by
  cases op with
  | order => exact ⟨.inr (.inl rfl),by simp [k.order.refl],by simp [k.order.refl]⟩
  | equality => simp [Answer,bit]

def Relation.ofRef : RefRelation → Relation
  | .equal => .equality
  | .compare => .order

private theorem ofRef (rel : RefRelation) (valid : Meaning (Vive.Core.Keys.Kind.ofRef rel) p q k) :
    Related (.ofRef rel) p q k := by cases rel <;> exact valid

theorem Sites.Holds.unique (a : Holds s i x) (b : Holds s i y) : x = y := Option.some.inj (Option.some.inj (a.symm.trans b))

namespace Site

variable {t : Surface.Selected linked src catalog root} {s : Slots}
    (loc : Site t) (cert : Covered t.selection)

/-- Comparison of word slots permits the destination to alias either
    input. The direct operation reads both before writing the result. -/
theorem directWord (cmd : loc.instruction = .step (.compareKeys dst i j) y z) (ty : loc.typeAt i = .word)
    (left : Holds s i (.word x)) (right : Holds s j (.word v)) :
    loc.Effect pol m s y (put s dst (Words.rank x v)) := by
  have direct : loc.expansion = .immediate (.step (.bin .order dst (.reg i) (.reg j)) y y) := by
    unfold typeAt at ty
    simp [expansion,cmd,Selection.plan,ty]
  exact loc.effect (Sites.orderWord (loc.immediate direct) left right)

private theorem rankWord (a b : UInt64) : Rank (Plan.atom .word).order (.word a) (.word b) (Words.rank a b) := by
  refine IndexedSort.Rank.integerKeys a b ?_ ?_
  · change _ ↔ (a.toNat : Int) ≤ b.toNat
    rw [UInt64.le_iff_toNat_le]; omega
  · change _ ↔ (b.toNat : Int) ≤ a.toNat
    rw [UInt64.le_iff_toNat_le]; omega

include cert

theorem hashRef (cmd : loc.instruction = .step (.hashRef dst i) y z) (kind : loc.typeAt i = .ref ty)
    (key : Declared src.records .structural ty k) (arg : Holds s i (.reference x)) (ready : k.Ready x)
    (room : dst < s.size) (diff : dst ≠ i) :
    loc.Effect pol m s y (put s dst (k.hash x)) := by
  have request : loc.expansion = .worker .hashRef ty [.set dst (.lit 0)] [i,dst] y z := by
    unfold typeAt at kind
    simp [expansion,cmd,Selection.plan,kind]
  obtain ⟨call_,_,found,ordinary,worker_⟩ := loc.issued cert request key
  obtain ⟨_,done⟩ := worker_ pol m x ready 0
  exact loc.effect (Sites.assigned call_ found ordinary (Sites.single s arg room diff) (by simp) done)

theorem hash (cmd : loc.instruction = .step (.hash dst i) y z)
    (key : Declared src.records .structural (loc.typeAt i) k) (arg : Holds s i x) (ready : k.Ready x)
    (room : dst < s.size) (diff : dst ≠ i) :
    loc.Effect pol m s y (put s dst (k.hash x)) := by
  have request : loc.expansion = .worker .hash (loc.typeAt i) [.set dst (.lit 0)] [i,dst] y z := by
    simp [expansion,cmd,Selection.plan,diff,typeAt]
  obtain ⟨call_,_,found,ordinary,worker_⟩ := loc.issued cert request key
  obtain ⟨_,done⟩ := worker_ pol m x ready 0
  exact loc.effect (Sites.assigned call_ found ordinary (Sites.single s arg room diff) (by simp) done)

/-- Hashing into the operand copies its original word before resetting
    the accumulator. The temporary is outside the authored frame. -/
theorem snapshot (cmd : loc.instruction = .step (.hash i i) y z) (kind : loc.typeAt i = .word)
    (arg : Holds s i (.word x)) (input_ : i < loc.raw.decl.slots.length) (room : loc.temporary < s.size) :
    let digest := Vive.Collections.mixKey (update seed x)
    loc.Effect pol m s y (put (put s loc.temporary x) i digest) := by
  have request : loc.expansion = .worker .hash .word [.set loc.temporary (.reg i),.set i (.lit 0)] [loc.temporary,i] y z := by
    unfold typeAt at kind
    simp [expansion,cmd,Selection.plan,kind,temporary]
  obtain ⟨call_,_,found,ordinary,worker_⟩ := loc.issued cert request .word
  obtain ⟨_,done⟩ := worker_ pol m (.word x) ⟨x,rfl⟩ 0
  obtain ⟨pc,first,tail⟩ := call_.cons
  have bound : i < loc.temporary := by unfold temporary; omega
  have fits : i < (put s loc.temporary x).size := by simp; omega
  apply loc.effect
  apply (Sites.assign first arg.arg).append
  exact Sites.assigned tail found ordinary (Sites.single _ (Sites.holds_put room) fits (Nat.ne_of_lt bound)) (by simp) done

/-- Both worker and immediate self-equality return to the selected
    successor with the exact input slot file. -/
theorem equal (cmd : loc.instruction = .step (.equal i j) y z)
    (key : Declared src.records .structural (loc.typeAt i) k)
    (left : Holds s i x) (right : Holds s j v) (a : k.Ready x) (b : k.Ready v) :
    loc.Effect pol m s (if k.same x v then y else z) s := by
  by_cases self : i = j
  · subst j
    cases left.unique right
    have direct : loc.expansion = .immediate (.jump y) := by simp [expansion,cmd,Selection.plan]
    simp only [Plan.same_refl,↓reduceIte]
    exact loc.effect (Sites.jump (loc.immediate direct))
  by_cases word_ : loc.typeAt i = .word
  · rw [word_] at key
    cases key
    obtain ⟨a,rfl⟩ := a
    obtain ⟨b,rfl⟩ := b
    unfold typeAt at word_
    have direct : loc.expansion = .immediate (.step (.cmp .eq (.reg i) (.reg j)) y z) := by
      simp [expansion,cmd,Selection.plan,self,word_]
    have run := loc.effect (Sites.equalWord (pol:=pol) (m:=m) (loc.immediate direct) left right)
    simpa only [Plan.same,beq_iff_eq,←Atom.bits_eq,Atom.bits,IndexedSort.Keys.value] using run
  unfold typeAt at word_
  have request : loc.expansion = .worker .equal (loc.typeAt i) [] [i,j] y z := by
    simp [expansion,cmd,Selection.plan,self,word_,typeAt]
  obtain ⟨call_,_,found,ordinary,worker_⟩ := loc.issued cert request key
  obtain ⟨_,done⟩ := worker_ pol m x v a b
  exact loc.effect (Sites.test call_ found ordinary left right done)

/-- Owning comparison covers the direct word operation, the
    self-comparison shortcut and the full specialized traversal. -/
theorem compare (cmd : loc.instruction = .step (.compareKeys dst i j) y z)
    (key : Declared src.records .structural (loc.typeAt i) k)
    (left : Holds s i x) (right : Holds s j v) (a : k.Ready x) (b : k.Ready v)
    (room : dst < s.size) (diff : loc.typeAt i ≠ .word → i ≠ j → dst ≠ i ∧ dst ≠ j) :
    ∃ tag, Rank k.order x v tag ∧ loc.Effect pol m s y (put s dst tag) := by
  by_cases word_ : loc.typeAt i = .word
  · rw [word_] at key
    cases key
    obtain ⟨a,rfl⟩ := a
    obtain ⟨b,rfl⟩ := b
    exact ⟨_,rankWord a b,loc.directWord cmd word_ left right⟩
  by_cases self : i = j
  · subst j
    cases left.unique right
    have direct : loc.expansion = .immediate (.step (.set dst (.lit 1)) y y) := by
      unfold typeAt at word_
      simp [expansion,cmd,Selection.plan,word_]
    exact ⟨1,Answer.refl .order k x,loc.effect (Sites.assign (loc.immediate direct) rfl)⟩
  have request : loc.expansion = .worker .compare (loc.typeAt i) [.set dst (.lit 1)] [i,j,dst] y z := by
    unfold typeAt at word_
    simp [expansion,cmd,Selection.plan,word_,self,typeAt]
  obtain ⟨call_,_,found,ordinary,worker_⟩ := loc.issued cert request key
  obtain ⟨_,tag,done,rank⟩ := worker_ pol m x v a b
  obtain ⟨first,second⟩ := diff word_ self
  exact ⟨tag,rank,loc.effect <| Sites.assigned call_ found ordinary (Sites.triple s left right room first second) (by simp) done⟩

/-- Borrowed equality and comparison receive the identical reference
    descriptors back, including references into owned resources. -/
theorem relate (cmd : loc.instruction = .step (.relateRefs op dst i j) y z) (ty : loc.typeAt i = .ref formal)
    (key : Declared src.records (useOf (Vive.Core.Keys.Kind.ofRef op)) formal k)
    (left : Holds s i (.reference x)) (right : Holds s j (.reference v)) (a : k.Ready x) (b : k.Ready v)
    (room : dst < s.size) (first : dst ≠ i) (second : dst ≠ j) :
    ∃ tag, Answer (.ofRef op) k x v tag ∧ loc.Effect pol m s y (put s dst tag) := by
  unfold typeAt at ty
  by_cases self : i = j
  · subst j
    cases Value.reference.inj (left.unique right)
    have direct : loc.expansion = .immediate (.step (.set dst (.lit 1)) y y) := by
      simp [expansion,cmd,Selection.plan,ty]
    exact ⟨1,Answer.refl _ _ _,loc.effect (Sites.assign (loc.immediate direct) rfl)⟩
  have request : loc.expansion = .worker (Vive.Core.Keys.Kind.ofRef op) formal [.set dst (.lit 1)] [i,j,dst] y z := by
    simp [expansion,cmd,Selection.plan,self,ty]
  obtain ⟨call_,_,found,ordinary,worker_⟩ := loc.issued cert request key
  obtain ⟨_,tag,done,answer⟩ := ofRef op worker_ pol m x v a b
  exact ⟨tag,answer,loc.effect <| Sites.assigned call_ found ordinary (Sites.triple s left right room first second) (by simp) done⟩

end Site

end ViveProofs.Libraries.StructuralKeys
