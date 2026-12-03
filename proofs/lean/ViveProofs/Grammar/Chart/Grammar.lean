-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Chart.Span
import ViveProofs.Grammar.Chart.Query

/-! Only references and repetitions need their own chart entries.
Evaluate finite subexpressions directly, requesting results for each
continuation at the possible endpoints of its preceding expression. -/
namespace ViveProofs.Grammar.Chart

variable {α : Type} {c : Input α}

abbrev Plan (c : Input α) (r : Rule) (i : Pos c) := Query (@At _ c) (List (Span c r i))

def ask (h : Form c r) (i : Pos c) : Plan c r i := Query.request (δ := @At _ c) ⟨r,i,h⟩

def follow (cont : ∀ j, Plan c b j)
    (join : (x : Span c a i) → Span c b x.stop → Span c r i)
    (acc : List (Span c r i)) : List (Span c a i) → Plan c r i
  | [] => pure acc
  | x :: xs => do
    let ys ← cont x.stop
    follow cont join (ys.map (join x) ++ acc) xs

def query (c : Input α) : (r : Rule) → Form c r → (i : Pos c) → Plan c r i
  | .literal s, _, i => pure (literal i s)
  | .token k, _, i => pure (token i k)
  | .seq a b, h, i => do
    let first ← query c a h.seqL i
    follow (query c b h.seqR) Span.seq [] first
  | .alt a b, h, i => do
    let left ← query c a h.altL i
    let right ← query c b h.altR i
    return left.map Span.left ++ right.map Span.right
  | .optional a, h, i => do
    let xs ← query c a h.opt i
    return Span.absent i :: xs.map Span.present
  | .ref _, h, i | .many _, h, i => ask h i

def expand (c : Input α) : (r : Rule) → Form c r → (i : Pos c) → Plan c r i
  | .ref n, _, i =>
    match hit : c.index[n]? with
    | none => pure []
    | some r => do
      have found := (c.lookup n).symm.trans hit
      let body ← query c r (.body found) i
      return body.map (Span.ref found)
  | .many a, h, i => do
    let xs ← query c a h.many i
    follow (ask h) Span.more [Span.nil i] xs
  | r, h, i => query c r h i

def problem (c : Input α) : Problem (@At _ c) where
  endpoint _ s := s.stop.val
  expand k := expand c k.term k.form k.pos
  finiteKeys := finite_sites c
  finiteStops := ⟨c.steps.positions, fun _ s => s.stop.property⟩

end ViveProofs.Grammar.Chart
