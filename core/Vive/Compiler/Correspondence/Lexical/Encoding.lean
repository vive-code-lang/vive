-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Publication
import Vive.Compiler.Correspondence.Lexical.Layout
import Vive.Compiler.Correspondence.Lexical.Alternatives

/-! A split-exit procedure selects its constructor by its ordinary
    status. Payload positions name result places in declared field
    order. The complete logical value includes its tag and padding. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.IR Core.Reference

structure ExitMap where
  tag : UInt64
  fields : List Nat
  /-- Raw frame words passed in live and published by the exit. -/
  carried : List Nat := []
  deriving Repr, DecidableEq

structure Split where
  width : Nat
  yes : ExitMap
  no : ExitMap
  deriving Repr, DecidableEq

namespace Split

def edge (p : Split) (status : Bool) := if status then p.yes else p.no
def flag (p : Split) (tag : Option UInt64) := tag == some p.yes.tag

def fields (p : Split) (status : Bool) (base : Nat) :=
  let e := p.edge status
  e.carried ++ e.fields.map (base+·)

def capacity (p : Split) := max (p.yes.carried.length+p.yes.fields.length) (p.no.carried.length+p.no.fields.length)

def places (p : Split) (status : Bool) (base : Nat) : List Arg :=
  Packet.pack p.capacity (.lit (p.edge status).tag) (.lit 0) ((p.fields status base).map .reg)

def missing (p : Split) (status : Bool) (base : Nat) :=
  (List.range' base p.width).filter fun i => !(p.places status base).contains (.reg i)

def projects (p : Split) (status : Bool) (i : Nat) (ws : Packet) (s : Slots) :=
  represents s (p.places status i) ws ∧ vacant s (p.missing status i)

theorem tag {p : Split} (h : represents s (p.places status i) ws) :
    ws.head? = some (p.edge status).tag := by
  cases ws with
  | nil => cases h
  | cons x xs => exact congrArg some h.1.symm

theorem status {p : Split} (different : p.yes.tag ≠ p.no.tag) (h : represents s (p.places ok i) ws) :
    p.flag ws.head? = ok := by
  rw [tag h]
  cases ok <;> simp [flag,edge,Ne.symm different]

end Split

inductive Encoding where
  | packet
  | split (p : Split)
  deriving Repr, DecidableEq, Inhabited

namespace Encoding

def width : Encoding → Shape → Nat
  | .packet,d => d.width
  | .split p,_ => p.width

def flag : Encoding → Option Packet → Bool
  | .packet,r => r.isSome
  | .split p,r => p.flag (r.bind List.head?)

def status : Encoding → Option Row → Bool
  | .packet,r => r.isSome
  | .split p,r => p.flag ((r.bind List.head?).map Domain.lo)

def exposed (c : Encoding) (i n : Nat) (v : Option Packet) (slots : Slots) :=
  match c with
  | .packet => emitted i n v slots
  | .split p => n = p.width ∧ ∃ ws, v = some ws ∧ p.projects (c.flag v) i ws slots

def present (c : Encoding) (i : Nat) (s : Shape) (v : Option Packet) (slots : Slots) :=
  c.exposed i (c.width s) v slots ∧ ∀ ws ∈ v, s.contains ws

private theorem same {xs ys : Packet} (l : represents slots terms xs) (r : represents slots terms ys) : xs = ys := by
  induction terms generalizing xs ys with
  | nil => cases xs <;> cases ys <;> first | rfl | contradiction
  | cons arg args ih =>
    rcases xs with _|⟨x,xs⟩ <;> try contradiction
    rcases ys with _|⟨y,ys⟩ <;> try contradiction
    obtain ⟨l,a⟩ := l
    obtain ⟨r,b⟩ := r
    have h := ih a b
    have head : x = y := by cases arg <;> simp_all [atHome]
    rw [h,head]

theorem unique {c : Encoding} (l : c.exposed i n xs slots) (r : c.exposed i n ys slots)
    (ok : c.flag xs = c.flag ys) : xs = ys := by
  cases c with
  | packet => exact emitted.unique l r ok
  | split =>
    obtain ⟨_,_,rfl,a,_⟩ := l
    obtain ⟨_,_,rfl,b,_⟩ := r
    rw [ok] at a
    exact congrArg some (same a b)

def position : Encoding → Bool → Nat → Nat → Option Nat
  | .packet,ok,base,i => if ok && base ≤ i then some (i-base) else none
  | .split p,ok,base,i =>
    let lanes := p.places ok base
    if .reg i ∈ lanes then some (lanes.idxOf (.reg i)) else none

def restored (pos : Option Nat) (words : Packet) (slot : Option (Option Value)) :=
  match pos with
  | none => slot = some none
  | some k => ∃ x, words[k]? = some x ∧ slot = some (some (Value.word x))

private theorem here {j : Nat} (h : represents slots ops ws) (found : ops[j]? = some op) :
    ∃ x, ws[j]? = some x ∧ atHome slots x op := by
  induction ops generalizing j ws with
  | nil => simp at found
  | cons a xs ih =>
    cases ws with
    | nil => cases h
    | cons x ys =>
      cases j with
      | zero => cases found; exact ⟨_,rfl,h.1⟩
      | succ j => exact ih (j := j) (ws := ys) h.2 found

private theorem headAt {ops : List Arg} (hit : a ∈ ops) : ops[ops.idxOf a]? = some a := by
  induction ops with
  | nil => cases hit
  | cons b bs ih =>
    by_cases h : b = a
    · subst b; simp
    · simpa [List.idxOf_cons,show (b == a) = false by simp [h]] using ih ((List.mem_cons.mp hit).resolve_left (Ne.symm h))

theorem carried {c : Encoding} (h : c.exposed i n value ret) (arg : j < i)
    (hit : c.position (c.flag value) i j = some k) :
    restored (some k) (value.getD []) ret[j]? := by
  cases c with
  | packet => simp [position,Nat.not_le.mpr arg] at hit
  | split p =>
    obtain ⟨_,ws,rfl,copy,_⟩ := h
    unfold position at hit; dsimp at hit; split at hit
    · rename_i ok
      cases hit; exact here copy (headAt ok)
    · cases hit

theorem cell {c : Encoding} (h : c.exposed i n value ret) (room : j < n) :
    restored (c.position (c.flag value) i (i+j)) (value.getD []) ret[i+j]? := by
  cases c with
  | packet =>
    obtain ⟨size,out⟩ := h
    rw [out j room]
    cases value with
    | none => simp [position,flag,restored]
    | some xs =>
      have count := size xs rfl
      have loc : j < xs.length := by omega
      simp [position,flag,restored,loc,show i+j-i = j by omega]
  | split p =>
    obtain ⟨rfl,ws,rfl,copy,empty⟩ := h
    let ok := (Encoding.split p).flag (some ws)
    let ls := p.places ok i
    change restored (if .reg (i+j) ∈ ls then some (ls.idxOf (.reg (i+j))) else none) ws _
    split
    · rename_i hit
      exact here copy (headAt hit)
    · rename_i absent
      apply empty
      simp [Split.missing,room,show ¬.reg (i+j) ∈ p.places ok i from absent,ok]

end Encoding

structure Convention where
  nominal : Bool := false
  encoding : Encoding := .packet
  deriving Repr

abbrev Conventions := String → Convention
def Convention.uniform (p : Convention := {}) : Conventions := fun _ => p

end Vive.Compiler.Correspondence.Lexical
