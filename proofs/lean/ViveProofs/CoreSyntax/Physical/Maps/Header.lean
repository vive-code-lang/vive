-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Syntax.RawProc
import ViveProofs.CoreSyntax.Header.Symbols
import ViveProofs.CoreSyntax.Header.Frame

/-! Lexical map headers retain their optional reversal and captured
    context. A leading reverse marker is consumed before the
    source, destination and mapper operands. -/
namespace ViveProofs.CoreSyntax.Physical.Maps
open Vive.Core (MapCapture)
open Vive.Core.Syntax (MapHeader)
open Header (Symbol declaration_iff bind_iff)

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
  args = words h ∧ (h.reverseInput = false → h.src ≠ "reverse") ∧ Symbol h.name ∧ (Vive.SourceSlots.symbol h.mapper || (h.mapper.splitOn ".").all (Vive.Identifier.valid · true))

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
        obtain ⟨name,id,e⟩ := bind_iff.mp more
        obtain ⟨valid,eq⟩ := declaration_iff.mp id
        subst name
        split at e
        case isFalse => cases e
        rename_i good
        cases Except.ok.inj e
        obtain ⟨prefix_,yes⟩ := flag _ source
        rw [←Header.suffix opts, option_iff.mp read] at prefix_
        exact ⟨by simpa [words,tail] using congrArg (n :: ·) prefix_,yes,valid,by simpa [Grammar.Lexical.namePath_eq] using good⟩
      · cases ok
    · cases ok
  · rintro ⟨rfl,flag_,id,valid⟩
    obtain ⟨n,a,b,worker,cap,rev,grant⟩ := h
    have key := declaration_iff.mpr ⟨id,rfl⟩
    have params := option_iff.mpr (rfl : options cap = options cap)
    cases rev
    · have no := flag_ rfl
      simp [MapHeader.parse,Grammar.Lexical.namePath_eq,words,split_tail,reversal,no,key,valid,params,bind,Except.bind,pure,Except.pure]
    · simp [MapHeader.parse,Grammar.Lexical.namePath_eq,words,split_tail,reversal,key,valid,params,bind,Except.bind,pure,Except.pure]

open Vive.Core (ByteLayout MapSpec Line)
open Vive.Core.Syntax (RawProc)

def Resolved (h : MapHeader) (hidden : Bool) (s : MapSpec) :=
  ∃ dst src, ByteLayout.parse h.dst = .ok dst ∧
    (if h.src = "inplace" then src = dst else ByteLayout.parse h.src = .ok src) ∧
    s = {input := src, separateOutput := if h.src = "inplace" then none else some dst,
         mapper := h.mapper, capture := h.capture, reverseInput := h.reverseInput,
         spawn? := Vive.Source.spawnPermission hidden h.spawn?}

theorem spec_iff : h.spec hidden = .ok s ↔ Resolved h hidden s := by
  by_cases ip : h.src = "inplace" <;>
    simp only [MapHeader.spec,Resolved,beq_iff_eq,ip,↓reduceIte,bind_iff,pure,Except.pure,Except.ok.injEq] <;>
    simp only [eq_comm,exists_and_left]

def worker (ln : Line) (hidden : Bool) (sourceName? : Option String) (h : MapHeader) (s : MapSpec) : RawProc :=
  {header := ln, name := h.name, sourceName?, sig := [], isPrivate := hidden, byteMap := some s}

theorem mapping_iff : RawProc.mapping ln hidden sourceName? args = .ok out ↔
    ∃ h s, HeaderForm args h ∧ Resolved h hidden s ∧ out = worker ln hidden sourceName? h s := by
  simp only [RawProc.mapping,worker,bind_iff,header_iff,spec_iff,pure,Except.pure,Except.ok.injEq]
  simp only [exists_and_left,eq_comm]

end ViveProofs.CoreSyntax.Physical.Maps
