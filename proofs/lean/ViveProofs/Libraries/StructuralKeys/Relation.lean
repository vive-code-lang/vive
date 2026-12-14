-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.IndexedSort.Keys.Members
import ViveProofs.Libraries.StructuralKeys.Declared

namespace ViveProofs.Libraries.StructuralKeys

open Vive.Core Reference Library IndexedSort

inductive Relation where
  | order
  | equality
  deriving Repr, DecidableEq

def bit (b : Bool) : UInt64 := if b then 1 else 0

def Answer (op : Relation) (k : Plan) (x y : Value) (r : UInt64) :=
  match op with
  | .order => Rank k.order x y r
  | .equality => r = bit (k.same x y)

theorem Answer.tied (h : Answer op k x y r) : r = 1 ↔ k.same x y := by
  cases op with
  | order => exact Plan.ranked h
  | equality =>
    unfold Answer at h
    change r = bit _ at h
    cases eq : k.same x y <;> simp [eq,bit] at h <;> simp [h]

theorem Answer.empty (op) (x y) : Answer op .empty x y 1 := by
  cases op
  · exact IndexedSort.Rank.tie x y
  · rfl

theorem Answer.hit (part : Answer op k (Keys.Field x i) (Keys.Field y i) 1) (more : Answer op tail x y r) :
    Answer op (.field i k tail) x y r := by
  have same := part.tied.mp rfl
  cases op with
  | order => exact IndexedSort.Rank.next (IndexedSort.Rank.on part) more
  | equality => simpa [Answer,Plan.same,same] using more

theorem Answer.skip (part : Answer op k (Keys.Field x i) (Keys.Field y i) r) (diff : r ≠ 1) :
    Answer op (.field i k tail) x y r := by
  have ne : ¬ k.same (Keys.Field x i) (Keys.Field y i) := fun eq => diff (part.tied.mpr eq)
  cases op with
  | order => exact IndexedSort.Rank.skip (IndexedSort.Rank.on part) diff
  | equality => simpa [Answer,Plan.same,ne] using part

def RelatedFrom (initial : UInt64) (op : Relation) (p : Checked) (q : CheckedProc) (k : Plan) :=
  ∀ pol m x y, k.Ready x → k.Ready y → ∃ fuel r,
    Returns p pol fuel (Machine.frame q (pair x y initial)) m true (pair x y r) m ∧ Answer op k x y r

abbrev Related := RelatedFrom 1

/-- Numeric comparison agrees with raw key order on an actual octet. -/
theorem Answer.octet (h : Answer op (.atom (.integer IntDomain.octet.rep)) (.octet a) (.octet b) r) :
    Answer op (.atom .octet) (.octet a) (.octet b) r := by
  cases op
  · refine ⟨h.values,h.left.trans ?_,h.right.trans ?_⟩
    all_goals simp [Order.on,Plan.order,Atom.number,Keys.value,ObjectCodec.raw?,IntDomain.decode_octet]
  · simpa [Answer,Plan.same,Atom.number,Keys.value,ObjectCodec.raw?,IntDomain.decode_octet] using h

theorem Related.octet (h : Related op p q (.atom (.integer IntDomain.octet.rep))) :
    Related op p q (.atom .octet) := by
  rintro pol m _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
  obtain ⟨fuel,r,run_,answer⟩ := h pol m _ _ (.octet a) (.octet b)
  exact ⟨fuel,r,run_,answer.octet⟩

def result (op : Relation) (plan : Plan) (x y : Value) (m : Memory) : Post := fun ok fields t =>
  ∃ r, ok = true ∧ fields = pair x y r ∧ t = m ∧ Answer op plan x y r

def Cursor (op : Relation) (p : Checked) (q : CheckedProc) (slots pc : Nat) (key : Plan) :=
  ∀ pol m x y, key.Ready x → key.Ready y →
    At p pol q (slots+3) pc m (Words.bank x y 1) (result op key x y m)

variable {pc idx last : Nat}

theorem Cursor.empty (last : q.code[pc]? = some (.ret true)) : Cursor op p q n pc .empty := by
  intro pol m x y _ _
  exact At.finish last (pair x y 1) (Keys.pair_prefix ..) ⟨1,rfl,rfl,rfl,Answer.empty op x y⟩

theorem Cursor.cons (worker : Target p) (sites : Keys.Sites q worker.name base idx pc cleanup rejected last)
    (room : base+1 < n) (child : Related op p worker.proc k)
    (more : Cursor op p q n (pc+4) tail) (end_ : q.code[last]? = some (.ret true)) :
    Cursor op p q n pc (.field idx k tail) := by
  intro pol m x y a b
  obtain ⟨fuel,r,ran,answer⟩ := child pol m _ _ a.2.1 b.2.1
  refine Keys.member_call worker sites room a.1 b.1 ran ?_
  refine At.eq sites.2.2.2.2 r (Keys.third n x y r) ?_ ?_
  · intro eq
    subst r
    apply (more pol m x y a.2.2 b.2.2).weaken
    rintro _ _ _ ⟨v,rfl,rfl,rfl,suffix_⟩
    exact ⟨v,rfl,rfl,rfl,answer.hit suffix_⟩
  · intro different
    exact At.finish end_ (pair x y r) (Keys.pair_prefix ..) ⟨r,rfl,rfl,rfl,answer.skip different⟩

theorem Cursor.related (walk : Cursor op p q n 1 k) (locals : VacantLocals q n)
    (begin_ : q.code[0]? = some (.step (.set 2 (.lit 1)) 1 1)) : Related op p q k := by
  intro pol m x y a b
  have r : Produces p pol (Machine.frame q (pair x y 1)) m (result op k x y m) := by
    simp only [Machine.frame,entry_vacant_locals locals,Keys.pair_bank]
    change At p pol q (n+3) 0 m (Words.bank x y 1) (result op k x y m)
    refine At.write begin_ 2 1 ?_ ?_
    · simp [runOp,readArg,bind,pure,Except.bind,Except.pure,packed_set,-Array.set!_eq_setIfInBounds]
    · rw [Keys.initialized]
      exact walk pol m x y a b
  obtain ⟨fuel,_,_,_,run_,v,rfl,rfl,rfl,rank⟩ := r
  exact ⟨fuel,v,run_,rank⟩

end ViveProofs.Libraries.StructuralKeys
