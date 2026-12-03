-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Regions

/-! An interpretation supplies a state transition for each event of a
    region. The interpretation threads state through the observed events
    in order. It commutes with composition, branching and repetition. -/
namespace Vive.Compiler.Correspondence.Region

abbrev Meaning (E σ : Type) := E → σ → σ → Prop

inductive Trace (r : Meaning E σ) : Region E σ σ where
  | nil : Trace r a [] a
  | cons (first : r x a b) (rest : Trace r b xs c) : Trace r a (x::xs) c

@[simp] theorem Trace.empty : Trace r a [] b ↔ a = b := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact .nil

theorem Trace.append (h : Trace r x a y) (k : Trace r y b z) : Trace r x (a++b) z := by
  induction h with
  | nil => exact k
  | cons s _ ih => exact .cons s (ih k)

theorem Trace.split (h : Trace r x (a++b) z) : ∃ y, Trace r x a y ∧ Trace r y b z := by
  induction a generalizing x with
  | nil => exact ⟨x,.nil,h⟩
  | cons hd tl ih =>
    cases h with
    | cons s rest =>
      obtain ⟨y,u,v⟩ := ih rest
      exact ⟨y,.cons s u,v⟩

abbrev Refines (f g : Meaning E σ) := ∀ {event a b}, f event a b → g event a b

theorem Trace.refine (imp : Refines f g) (h : Trace f x events y) : Trace g x events y := by
  induction h with
  | nil => exact .nil
  | cons s _ ih => exact .cons (imp s) ih

def interpreted (r : Region E α β) (meaning : Meaning E σ) : Region Empty (α×σ) (β×σ) :=
  fun (a,x) empty (b,y) => empty = [] ∧ ∃ trace, r a trace b ∧ Trace meaning x trace y

def withState (f : α → β) : α×σ → β×σ := fun (a,x) => (f a,x)

theorem interpreted_pure : (pure f).interpreted meaning = pure (withState f) := by
  funext ⟨a,x⟩ l ⟨b,y⟩
  simp [interpreted,pure,withState,and_assoc,eq_comm]

theorem interpreted_seq : (seq f g).interpreted m = seq (f.interpreted m) (g.interpreted m) := by
  funext ⟨a,x⟩ l ⟨c,z⟩
  apply propext; constructor
  · rintro ⟨rfl,_,⟨b,u,v,h,k,rfl⟩,t⟩
    obtain ⟨y,p,q⟩ := t.split
    exact ⟨(b,y),[],[],⟨rfl,u,h,p⟩,⟨rfl,v,k,q⟩,rfl⟩
  · rintro ⟨⟨b,y⟩,_,_,⟨rfl,u,h,p⟩,⟨rfl,v,k,q⟩,rfl⟩
    exact ⟨rfl,_,⟨b,u,v,h,k,rfl⟩,p.append q⟩

def distribute : (α⊕β)×σ → (α×σ)⊕(β×σ)
  | (.inl a,x) => .inl (a,x)
  | (.inr b,x) => .inr (b,x)

private theorem recur (h : Repeat f a l b) (run : Trace m x l y) :
    Repeat ((f.interpreted m).seq (.pure distribute)) (a,x) [] (b,y) := by
  induction h generalizing x with
  | stop last => exact .stop ⟨(.inr _,y),[],[],⟨rfl,_,last,run⟩,⟨rfl,rfl⟩,rfl⟩
  | more step _ ih =>
    obtain ⟨z,p,q⟩ := run.split
    exact Repeat.more (left := []) ⟨(.inl _,z),[],[],⟨rfl,_,step,p⟩,⟨rfl,rfl⟩,rfl⟩ (ih q)

private theorem unroll (h : Repeat ((f.interpreted m).seq (.pure distribute)) a l b) :
    (Repeat f).interpreted m a l b := by
  induction h with
  | stop last =>
    rcases last with ⟨⟨x|x,y⟩,_,_,⟨rfl,log,src,trace⟩,⟨rfl,eq⟩,rfl⟩ <;> cases eq
    exact ⟨rfl,log,.stop src,trace⟩
  | more step _ ih =>
    rcases step with ⟨⟨x|x,y⟩,_,_,⟨rfl,log,src,trace⟩,⟨rfl,eq⟩,rfl⟩ <;> cases eq
    obtain ⟨rfl,rest,done,suffix⟩ := ih
    exact ⟨rfl,log++rest,.more src done,trace.append suffix⟩

theorem interpreted_repeat : (Repeat f).interpreted m = Repeat ((f.interpreted m).seq (.pure distribute)) := by
  funext ⟨a,x⟩ l ⟨b,y⟩
  apply propext; constructor
  · rintro ⟨rfl,events,src,t⟩; exact recur src t
  · exact unroll

abbrev Tracks (m : Machine Empty ν) (meaning : Meaning E σ)
    (enter : α → σ → ν → Prop) (source : Region E α β) (leave : β → σ → ν → Prop) (cost := 0) :=
  Matches m (fun a => enter a.1 a.2) (source.interpreted meaning) (fun b => leave b.1 b.2) cost

namespace Tracks

variable {m : Machine Empty ν} {meaning : Meaning E σ}
  {pre : α → σ → ν → Prop} {mid : β → σ → ν → Prop} {post : γ → σ → ν → Prop}

theorem pure (h : ∀ {a state x}, pre a state x → mid (f a) state x) : Tracks m meaning pre (.pure f) mid := by
  unfold Tracks; rw [interpreted_pure]
  exact Matches.pure h

theorem seq (a : Tracks m meaning pre r mid k) (b : Tracks m meaning mid s post j) :
    Tracks m meaning pre (.seq r s) post (k+j) := by
  unfold Tracks; rw [interpreted_seq]; exact Matches.seq a b

theorem cases (a : Tracks m meaning pre r post) (b : Tracks m meaning mid s post) :
    Tracks m meaning (Sum.elim pre mid) (.cases r s) post where
  forward := by
    rintro ⟨u|v,w⟩ x trace out ready h
    · exact a.forward (a := (u,w)) ready h
    · exact b.forward (a := (v,w)) ready h
  backward := by
    rintro ⟨u|v,w⟩ x n trace z ready path stop
    · exact a.backward (a := (u,w)) ready path stop
    · exact b.backward (a := (v,w)) ready path stop

theorem loop (a : Tracks m meaning pre r (Sum.elim pre mid) 1) : Tracks m meaning pre (.Repeat r) mid := by
  unfold Tracks; rw [interpreted_repeat]
  apply Matches.consequence _ (fun h => h) (fun h => h) (Nat.zero_le 1)
  apply Matches.loop
  apply Matches.seq (j := 0) a
  apply Matches.pure
  rintro ⟨u|v,w⟩ x h <;> exact h

end Tracks
end Vive.Compiler.Correspondence.Region
