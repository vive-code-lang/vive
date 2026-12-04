-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Separator.Walk

/-! The mathematical split consists of all intervals
    between successive marked residents. Endpoints and
    consecutive marks can produce empty pieces. -/
namespace Vive.Core.Reference.Library.Collection

namespace Separator

abbrev Interval := Nat×Nat
def endpoints (w : Window) : Interval := (w.low,w.high)
inductive Parts (f : Nat→Bool) : Nat→Nat→List Interval→Prop where
  | whole (clean : clean f a b) : Parts f a b [(a,b)]
  | cut (at_ : a≤i ∧ i<b) (hit : f i) (clean : clean f a i)
      (rest : Parts f (i+1) b xs) : Parts f a b ((a,i)::xs)
theorem Parts.unique (h : Parts f a b xs) (s : Parts f a b ys) : xs=ys := by
  induction h generalizing ys with
  | whole clean =>
    cases s with
    | whole => rfl
    | cut v hit _ _ => rw [clean _ v.1 v.2] at hit;contradiction
  | @cut a i b rest v yes before _ ih =>
    cases s with
    | whole no => rw [no _ v.1 v.2] at yes;contradiction
    | @cut _ j _ _ w hit old more =>
      have e : i=j := by
        rcases Nat.lt_trichotomy i j with x|x|x
        · rw [old _ v.1 x] at yes;contradiction
        · exact x
        · rw [before _ w.1 x] at hit;contradiction
      subst j;rw [ih more]
theorem Parts.snoc (parts : Parts f a i xs) (mark : f i) (inside : a≤i ∧ i<b) (tail : clean f (i+1) b) :
    Parts f a b (xs++[(i+1,b)]) := by
  induction parts with
  | whole clean =>exact .cut inside mark clean (.whole tail)
  | cut valid yes clean _ ih =>exact .cut ⟨valid.1,by omega⟩ yes clean (ih mark (by omega) tail)
def collect (d : Bool) (v : Interval) (xs : List Interval) := if d then xs++[v] else v::xs
@[simp] theorem len : (collect d v xs).length=xs.length+1 := by cases d <;> simp [collect]
theorem only : collect d v []=[v] := by cases d <;> rfl

def Bounds.height (s : Bounds) := if s.active then s.len+1 else 0
theorem Scan.reduced (s : Scan) : s.out.height<s.bounds.height := by
  have low := s.valid.1
  have e := s.active
  unfold Bounds.height;rw [if_pos e]
  by_cases live : s.out.active
  · rw [if_pos live]
    by_cases h : s.hit
    · have := s.matched h
      cases b : s.back <;> simp [Bounds.len,out,Bounds.drop,h,b] <;>omega
    · simp [out,Bounds.stop,h,Bounds.active] at live
  · rw [if_neg live];omega
def turn (b : Bounds) (f : Predicate) (other : Bool) (h : b.active) := (Scan.start b other h).run f
theorem issued : (turn b f d h).bounds=b := (Scan.end_ ..).2.1
theorem tested : (turn b f d h).Examined f := Scan.examined _ _ (Scan.init ..)
theorem stops : (turn b f d h).stopped := (Scan.end_ ..).1
theorem short : (turn b f d h).out.height<b.height := by
  have v := (turn b f d h).reduced;rw [issued] at v;exact v
abbrev Direction := Bounds→Bool
def pieces (b : Bounds) (f : Predicate) (choose : Direction) : List Interval :=
  if h : b.active then
    let s := turn b f (choose b) h
    collect s.back (endpoints s.piece) (pieces s.out f choose)
  else []
termination_by b.height
decreasing_by exact short
theorem complete (f : Predicate) (choose : Direction) (b : Bounds) (uncapped : b.cap=false) (active : b.active) :
    Parts (mark f b.source) b.low b.high (pieces b f choose) := by
  let s := turn b f (choose b) active
  have basis : s.bounds=b := issued
  have cap : s.bounds.cap=false := by rw [basis,uncapped]
  have last : ¬s.bounds.last := by simp [Bounds.last,cap]
  have exam : s.Examined f := tested
  have ok := s.clear stops exam last
  rw [pieces,dif_pos active]
  change Parts _ _ _ (collect s.back (endpoints s.piece) (pieces s.out f choose))
  change Parts (mark f b.source) b.low b.high _
  rw [←basis]
  by_cases hit : s.hit
  · have on : s.out.active := by
      have h := s.active
      simp [Scan.out,hit,Bounds.drop,Bounds.active,cap,flag,Boundary.flag]
      exact h
    have no : s.out.cap=false := by simp [Scan.out,hit,Bounds.drop,cap]
    have after := complete f choose s.out no on
    have yes := exam.hit hit
    have pos : s.bounds.inside s.pos := ⟨s.valid.1,s.matched hit⟩
    generalize pieces s.out f choose=xs at *
    cases d : s.back <;> simp [Scan.out,Scan.piece,Bounds.drop,Bounds.piece,collect,endpoints,hit,d] at ok after ⊢
    · exact .cut pos yes ok after
    · exact after.snoc yes pos ok
  · have stop : ¬s.out.active := by simp [Scan.out,hit,Bounds.stop,Bounds.active]
    rw [pieces,dif_neg stop,only]
    simp only [Scan.piece,if_neg hit,endpoints] at ok ⊢
    exact .whole ok
termination_by b.height
decreasing_by exact short
theorem independence (s : Slice) (f : Predicate) (left right : Direction) (a z : Bool) :
    pieces ((Start.mk s 0).bounds a false) f left=pieces ((Start.mk s 0).bounds z false) f right := by
  have one (rev : Bool) (dir : Direction) :
      Parts (mark f s) 0 s.data.size (pieces ((Start.mk s 0).bounds rev false) f dir) :=
    complete f dir ((Start.mk s 0).bounds rev false) rfl (Nat.zero_lt_one)
  exact (one a left).unique (one z right)
theorem capped (s : Scan) (exam : s.Examined f) (h : s.bounds.last) :
    s.piece=s.bounds.toWindow ∧ s.out=s.bounds.stop := by
  have no : ¬s.hit := fun e=>exam.allowed e h
  simp [Scan.piece,Scan.out,no]
theorem atMost (f : Predicate) (choose : Direction) (b : Bounds) (cap : b.cap) :
    (pieces b f choose).length≤b.left := by
  by_cases active : b.active
  · let s := turn b f (choose b) active
    have basis : s.bounds=b := issued
    have v : s.out.cap := by unfold Scan.out; split <;> change s.bounds.cap=true <;> rw [basis,cap]
    have left : s.out.left<b.left := by
      unfold Scan.out;split
      · change s.bounds.left-flag s.bounds.cap<_
        rw [basis,cap];change b.left-1<b.left;unfold Bounds.active at active;omega
      · exact active
    have le := atMost f choose s.out v
    rw [pieces,dif_pos active,len]
    exact Nat.lt_of_le_of_lt le left
  · rw [pieces,dif_neg active];exact Nat.zero_le _
termination_by b.height
decreasing_by exact short
end Separator

end Vive.Core.Reference.Library.Collection
