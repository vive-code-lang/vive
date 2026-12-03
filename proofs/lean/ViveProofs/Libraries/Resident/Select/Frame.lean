-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Workers.Extreme
import ViveProofs.Libraries.Resident.Search.Range

namespace ViveProofs.Libraries.Resident

open Vive.Core Reference Library IndexedSort

namespace Select

def code (endpoint exchange search : String) : List Instr :=
  [.step (.set 12 (.reg 4)) 1 1,
   .step (.set 7 (.reg 2)) 2 2,
   .step (.cmp .lt (.reg 4) (.reg 2)) 3 21,
   .step (.cmp .eq (.reg 4) (.lit 0)) 6 4,
   .step (.bin .sub 8 (.reg 2) (.lit 1)) 5 5,
   .step (.cmp .eq (.reg 4) (.reg 8)) 8 15,
   .step (.set 9 (.lit 0)) 7 7,
   .jump 9,
   .step (.set 9 (.lit 2)) 9 9,
   .step (.openSlice 6 0 (.reg 1) (.reg 2)) 10 21,
   .step (.call endpoint [] [6, 3, 7, 9, 5] []) 11 20,
   .step (.drop 6) 12 12,
   .step (.cmp .eq (.reg 4) (.reg 5)) 19 13,
   .step (.call exchange [] [0, 1, 2, 12, 5] []) 14 21,
   .ret true,
   .step (.set 10 (.lit 0)) 16 16,
   .step (.bin .add 11 (.reg 2) (.reg 2)) 17 17,
   .step (.select .lt 11 (.reg 11) (.reg 2) (.lit 18446744073709551615) (.reg 11)) 18 18,
   .step (.call search [] [0, 1, 2, 3, 10, 7, 12, 11] []) 19 21,
   .ret true,
   .step (.drop 6) 21 21,
   .ret false]

abbrev comparator (s : Search.Layout p) := s.engine.child.view_.cmp
abbrev decoder (s : Search.Layout p) := s.engine.child.view_.decode

structure Layout (p : Checked) (q : CheckedProc) where
  range : Search.Layout p
  extreme : Target p
  body : Body q (code extreme.name range.engine.swapAt.name range.search.name) 8
  endpoint : Body extreme.proc (Endpoint.code (comparator range).name (decoder range).name range.engine.child.view_.fallible) 8

def inspect [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let search ← target p q 18
  let range ← Search.inspect search
  let extreme ← target p q 10
  let endpoint ← body? extreme.proc (Endpoint.code (comparator range).name (decoder range).name range.engine.child.view_.fallible) 8
  let body ← body? q (code extreme.name range.engine.swapAt.name range.search.name) 8
  return ⟨range,extreme,body.down,endpoint.down⟩

def Layout.edge (g : Layout p q) : Endpoint.Layout p g.extreme.proc :=
  ⟨comparator g.range,decoder g.range,g.range.engine.child.view_.fallible,g.endpoint,g.range.engine.child.view_.decoder⟩

def args (w : Window) (xs : Storage) (k : Nat) := w.childArgs xs ++ #[reg k]

def state (w : Window) (k : Nat) (b : Bank) :=
  ((((w.child w.initial b).set 4 (reg k)).set 5 none).set 7 (reg w.n)).set 12 (reg k)

structure Result (w : Window) (k : Nat) (ok : Bool) (ys : Storage) : Prop where
  valid : w.Valid ys
  selection : Selection w.order (w.read w.initial) 0 k w.n ok (w.read ys)
  denied : ok = false → w.n ≤ k ∨ w.mayRefuse
  outside : w.n ≤ k → ys = w.initial

theorem Result.inside (fits : k < w.n) (live : w.Valid ys) (allowed : ok = false → w.mayRefuse)
    (picked : Selection w.order (w.read w.initial) 0 k w.n ok (w.read ys)) : Result w k ok ys :=
  ⟨live,picked,fun fail => .inr (allowed fail),by omega⟩

theorem Result.returns_iff (r : Result w k ok ys) (never : ¬w.mayRefuse) : ok = true ↔ k < w.n := by
  refine ⟨fun done => (r.selection.ranked done).inside.2,fun low => ?_⟩
  cases ok with
  | false =>
    rcases r.denied rfl with high | denied
    · omega
    · exact (never denied).elim
  | true => rfl

theorem Result.whole (r : Result w k ok ys) :
    Edits w.start w.stop (contents w.initial) (contents ys) :=
  w.whole r.valid r.selection.edits.moves

def post (w : Window) (k : Nat) (m : Memory) : Post := fun ok out exit =>
  ∃ ys, out = args w ys k ∧ exit = m ∧ Result w k ok ys

end Select

end ViveProofs.Libraries.Resident
