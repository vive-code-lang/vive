-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Grammar.Catalog
import ViveProofs.Parser.Family.Grammar.Layout
import ViveProofs.Grammar.Layout.Spacing

/-! Produce a header certificate from the bounded production
    scanner and family reader. The extra test verifies the
    bracket positions needed by the layout derivation. -/
namespace ViveProofs.Parser.Family
open Grammar (Rules Rule Supplies)
open Grammar.Rule (ref literal optional many)
local infixr:60 " ⋅ " => Rule.seq
namespace Form
open Vive.Surface
open Grammar.Layout (spaced spaced_iff)

structure Checked (g : Rules) (path : String) (rows : Array String) (start : Nat) where
  tokens : Array Token
  first : Nat
  family : Vive.Surface.Frame.Family
  capture : Block.Capture path rows start tokens first
  read : Whole (Header none) path tokens family
  grammar : Placed g tokens.toList.dropLast

theorem Checked.block (c : Checked g path rows start) (live : start < rows.size) :
    Frame.StaticBlock.read path rows start = .ok b ↔ b.family = c.family ∧ Body rows c.first b.body := by
  rw [Block.read_iff live]
  constructor
  · rintro ⟨ts,cap,header,body⟩
    have eq := Except.ok.inj (((Block.capture_iff live).mpr cap).symm.trans ((Block.capture_iff live).mpr c.capture))
    obtain ⟨rfl,at_⟩ := Prod.mk.inj eq
    rw [at_] at body
    have term := (c.capture.scan live).terminal
    obtain ⟨u,a⟩ := (whole_header term).mpr header
    obtain ⟨v,b⟩ := (whole_header term).mpr c.read
    exact ⟨(Prod.mk.inj (Except.ok.inj (a.symm.trans b))).1,body⟩
  · rintro ⟨family,body⟩
    rw [Block,body.1,family]
    exact ⟨_,c.capture,c.read,body⟩

def checkTable (schema_ : StaticSchema g) (path : String) (rows : Array String) (start : Nat)
    (live : start < rows.size) : Except String (Checked g path rows start) :=
  match h : Frame.StaticBlock.header path rows start with
  | .error e => .error e
  | .ok (ts,first) =>
    let cap := (Block.capture_iff live).mp h
    let scan := cap.scan live
    match p : Pass.finish (Frame.familyHeader none <* expect "<eof>") {path,tokens:=ts} with
    | .error e => .error e
    | .ok (family,_) =>
      let read := (whole_header scan.terminal).mp ⟨_,p⟩
      if h : spaced ts.toList.dropLast then
        .ok ⟨ts,first,family,cap,read,static_placed schema_ scan read (spaced_iff.mp h)⟩
      else .error "expected a declaration table with line breaks after '[' and before ']'"

end Form

end ViveProofs.Parser.Family
