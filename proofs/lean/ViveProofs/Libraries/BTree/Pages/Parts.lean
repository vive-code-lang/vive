-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Window

namespace ViveProofs.Libraries.BTree.Pages

open Resident.Stable (Indices)

namespace Side

def active (w : Indices) (h : Nat) : Side → Prop
  | empty => True
  | row r _ => Family w h r

def fore (w : Indices) (a h : Nat) : Side → Prop
  | empty => True
  | row r k => Read w a h r ∧ w.map (a+1+r.count)=k

def aft (w : Indices) (a h : Nat) : Side → Prop
  | empty => True
  | row r k => w.map (a+1)=k ∧ Read w (a+1) h r

theorem activeBefore (s : Side) : Family w h (s.before r) ↔ active w h s ∧ Family w h r := by
  cases s with
  | empty => simp [before,active]
  | row _ _ => exact ⟨fun x => ⟨x.before,x.after⟩,fun x => x.1.join x.2⟩

theorem activeAfter (s : Side) : Family w h (s.after r) ↔ Family w h r ∧ active w h s := by
  cases s with
  | empty => simp [after,active]
  | row _ _ => exact ⟨fun x => ⟨x.before,x.after⟩,fun x => x.1.join x.2⟩

theorem activeMove (x : active w h s) (e : Changed w u xs) (ok : Clear s.pages xs) : active u h s := by
  cases s with
  | empty => exact True.intro
  | row _ _ => exact Family.moved x e ok

theorem readBefore (s : Side) : Read w a h (s.before r) ↔ fore w a h s ∧ Read w (a+s.count) h r := by
  cases s with
  | empty => simp [before,fore,count]
  | row l k =>
    simp only [count,before,fore,←Nat.add_assoc]
    exact ⟨fun x => ⟨⟨x.before,x.middle⟩,x.after⟩,fun x => x.1.1.join x.1.2 x.2⟩

theorem readAfter (s : Side) : Read w a h (s.after r) ↔ Read w a h r ∧ aft w (a+r.count) h s := by
  cases s with
  | empty => simp [after,aft]
  | row l k =>
    simp only [after,aft,show a+r.count+1=a+1+r.count by omega]
    constructor
    · intro x
      exact ⟨x.before,x.middle,by rw [show a+1+r.count=a+r.count+1 by omega];exact x.after⟩
    intro x
    exact x.1.join x.2.1 (by rw [show a+r.count+1=a+1+r.count by omega];exact x.2.2)

end Side

namespace Window

theorem family (c : Window) : Family w h (c.wrap r) ↔
    Side.active w h c.left ∧ Family w h r ∧ Side.active w h c.right := by
  rw [wrap,Side.activeBefore,Side.activeAfter]

theorem read (c : Window) : Read w a h (c.wrap r) ↔
    Side.fore w a h c.left ∧ Read w (a+c.left.count) h r ∧ Side.aft w (a+c.left.count+r.count) h c.right := by
  rw [wrap,Side.readBefore,Side.readAfter]

def rest (c : Window) := c.left.pages ++ c.right.pages

theorem rejoin (c : Window) (x : Family w h (c.wrap r)) (e : Changed w u xs)
    (ok : Clear c.rest xs) (y : Family u h t) : Family u h (c.wrap t) := by
  obtain ⟨l,_,r⟩ := c.family.mp x
  exact c.family.mpr ⟨Side.activeMove l e (fun a mem => ok a (List.mem_append_left _ mem)),y,
    Side.activeMove r e (fun a mem => ok a (List.mem_append_right _ mem))⟩

end Window

end ViveProofs.Libraries.BTree.Pages
