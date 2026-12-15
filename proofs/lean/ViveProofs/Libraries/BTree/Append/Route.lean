-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Append.Bank

namespace ViveProofs.Libraries.BTree.Append

open Vive.Core Reference Library IndexedSort

def fields (right : Bool) := if right then [38,39,40,41,42,43,44] else [30,31,32,33,34,35,36]

def Jump (q : CheckedProc) (x y : Nat) := x=y ∨ q.code[x]? = some (.jump y)

theorem Jump.follow (j : Jump q x y) (h : At p pol q n y m s P) : At p pol q n x m s P := by
  rcases j with rfl|jump
  · exact h
  · exact At.jump jump h

/-- Six call sites pack a side, request one original resident and
    reopen the side on either outcome. Some exits use a jump. -/
structure Route (q : CheckedProc) (name : String) (right : Bool) (pc full empty : Nat) where
  yes : Nat
  no : Nat
  pack : q.code[pc]? = some (.step (.pack (recSlot right) (fields right)) (pc+1) (pc+1))
  call : q.code[pc+1]? = some (.step (.call name [] [recSlot right,pairSlot right] []) (pc+2) (pc+3))
  unpack : q.code[pc+2]? = some (.step (.unpack (recSlot right) (fields right)) yes yes)
  spent : q.code[pc+3]? = some (.step (.unpack (recSlot right) (fields right)) no no)
  pass : Jump q yes full
  stop : Jump q no empty

def Fetch.route (g : Layout p q k) (f : Fetch) : Route q g.take.name f.right f.pc f.full f.empty :=
  match f with
  | .first => ⟨33,62,g.body.site 29,g.body.site 30,g.body.site 31,g.body.site 32,
      .inl rfl,.inr (g.body.site 62)⟩
  | .second => ⟨38,37,g.body.site 33,g.body.site 34,g.body.site 35,g.body.site 36,
      .inl rfl,.inr (g.body.site 37)⟩
  | .nextLeft => ⟨56,57,g.body.site 52,g.body.site 53,g.body.site 54,g.body.site 55,
      .inr (g.body.site 56),.inr (g.body.site 57)⟩
  | .nextRight => ⟨48,49,g.body.site 44,g.body.site 45,g.body.site 46,g.body.site 47,
      .inr (g.body.site 48),.inr (g.body.site 49)⟩
  | .drainLeft => ⟨73,75,g.body.site 69,g.body.site 70,g.body.site 71,g.body.site 72,
      .inl rfl,.inl rfl⟩
  | .drainRight => ⟨67,75,g.body.site 63,g.body.site 64,g.body.site 65,g.body.site 66,
      .inl rfl,.inl rfl⟩

end ViveProofs.Libraries.BTree.Append
