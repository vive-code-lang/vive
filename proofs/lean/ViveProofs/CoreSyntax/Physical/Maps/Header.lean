-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Syntax.RawProc
import ViveProofs.CoreSyntax.Header.Frame

/-! Lexical map headers retain their optional reversal and captured
    context. A leading reverse marker is consumed before the
    source, destination and mapper operands. -/
namespace ViveProofs.CoreSyntax.Physical.Maps
open Vive.Core (MapCapture)
open Vive.Core.Syntax (MapHeader)
open Header (Name identifier_iff bind_iff)

def options : Option MapCapture → List String
  | none => []
  | some .word => ["with","word"]
  | some .bytes => ["with","bytes"]

theorem option_iff : MapHeader.readCapture ws = .ok cap ↔ ws = options cap := by
  constructor
  · intro h; unfold MapHeader.readCapture at h; split at h <;> cases h <;> rfl
  · rintro rfl
    cases cap with
    | none => rfl
    | some x => cases x <;> rfl

def reversal (rev : Bool) := if rev then ["reverse"] else []

def tail (cap : Option MapCapture) (a : Option Bool) := options cap ++ Header.authorityWords a

private theorem split_tail (cap : Option MapCapture) (a : Option Bool) :
    Vive.Source.splitSpawn (tail cap a) = (a,options cap) := by
  cases cap with
  | none => cases a with
    | none => rfl
    | some b => cases b <;> rfl
  | some c =>
    cases c <;> cases a with
    | none => rfl
    | some b => cases b <;> rfl

def words (h : MapHeader) := h.name :: (reversal h.reverseInput ++ [h.src,h.dst,h.mapper] ++ tail h.capture h.spawn?)

def HeaderForm (args : List String) (h : MapHeader) :=
  args = words h ∧ (h.reverseInput = false → h.src ≠ "reverse") ∧ Name h.mapper

private theorem flag (ys : List String) (hit : (if ys.head? == some "reverse" then ys.drop 1 else ys) = x::xs) :
    ys = reversal (ys.head? == some "reverse") ++ x::xs ∧ ((ys.head? == some "reverse") = false → x ≠ "reverse") := by
  cases ys with
  | nil => cases hit
  | cons hd t =>
    by_cases is : hd = "reverse"
    · subst hd; simp [reversal] at *; exact hit
    · simp [is] at hit
      obtain ⟨rfl,rfl⟩ := hit
      simp [reversal,is]

theorem header_iff : MapHeader.parse ws = .ok h ↔ HeaderForm ws h := by
  constructor
  · intro ok
    unfold MapHeader.parse at ok
    dsimp only at ok
    split at ok
    · rename_i n args
      split at ok
      · rename_i src dst mapper opts source
        simp only [Header.splitSpawn_eq] at ok
        obtain ⟨cap,read,more⟩ := bind_iff.mp ok
        obtain ⟨_,id,e⟩ := bind_iff.mp more
        obtain ⟨valid,rfl⟩ := identifier_iff.mp id
        cases e
        obtain ⟨prefix_,yes⟩ := flag _ source
        rw [←Header.suffix opts, option_iff.mp read] at prefix_
        exact ⟨by simpa [words,tail] using congrArg (n :: ·) prefix_,yes,valid⟩
      · cases ok
    · cases ok
  · rintro ⟨rfl,flag_,id⟩
    obtain ⟨n,a,b,worker,cap,rev,grant⟩ := h
    have key := identifier_iff.mpr ⟨id,rfl⟩
    have params := option_iff.mpr (rfl : options cap = options cap)
    cases rev
    · have no := flag_ rfl
      simp [MapHeader.parse,words,split_tail,reversal,no,key,params,bind,Except.bind,pure,Except.pure]
    · simp [MapHeader.parse,words,split_tail,reversal,key,params,bind,Except.bind,pure,Except.pure]

end ViveProofs.CoreSyntax.Physical.Maps
