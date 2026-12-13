-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordVector.Edit.Slots
import Vive.Core.Reference.Library.WordVector.Edit.Storage

/-! Check the exact slot effects of exchanges, swaps and consumption
    of the last word. A swapped last slot carries the requested word. -/
namespace Vive.Core.Reference.Library.WordVector

namespace Edit
open Adapter

variable {s : Bool} {q : Operation} {f : Frame}

def consume (f : Frame) (i j : Nat) := (f.set! i (.object .updated)).set! j (reg .old)

private theorem first (x : Input q s) (h : f.number? i = some (.ref .first)) :
    readArg ((env x).slots f) i = .ok x.val.a := (env x).arg h
private theorem second (x : Input q s) (h : f.number? i = some (.ref .second)) :
    readArg ((env x).slots f) i = .ok x.val.b := (env x).arg h
private theorem original (x : Input q s) (h : f.object? i = some .original) :
    liveAt ((env x).slots f) i = .ok x.val.vec.owner := (env x).held h
private theorem held (x : Input q s) (h : f.object? i = some .original) :
    Buffer.Holds ((env x).slots f) i x.val.vec := .inl (original x h)

private theorem decided {p : Prop} [Decidable p] (h : decide p = s) : p ↔ s = true := by rw [←h]; simp
private theorem negated {p : Prop} [Decidable p] (h : decide (¬p) = s) : p ↔ s = false := by rw [←h]; simp

private theorem pop (x : Input .pop s) (src : f.object? i = some .original) :
    runOp policy ((env x).slots f) m (.take i j) =
      .ok ⟨s,(env x).slots (if s then consume f i j else f),m⟩ := by
  have h : decide (x.val.vec.len ≠ 0) = s := x.property
  have eq : x.val.vec.len = 0 ↔ s = false := negated h
  rw [Buffer.take (held x src)]
  simp only [eq]
  cases s <;> simp only [Bool.false_eq_true,Bool.true_eq_false,↓reduceIte,consume,Env.put] <;> rfl

private theorem replace (x : Input .replace s) (src : f.object? i = some .original)
    (idx : f.number? arg = some (.ref .first)) (word_ : f[j]? = some (reg .second)) :
    runOp policy ((env x).slots f) m (.exchange i arg j) =
      .ok ⟨s,(env x).slots (if s then consume f i j else f),m⟩ := by
  have e : decide (x.val.a.toNat < x.val.vec.len) = s := x.property
  have live : liveAt ((env x).slots f) j = .ok (.word x.val.b) := (env x).live word_ rfl
  rw [Buffer.exchange (original x src) (first x idx) live]
  simp only [decided e]
  cases s <;> simp only [Bool.false_eq_true,↓reduceIte,consume,Env.put] <;> rfl

private theorem swap (x : Input .swap s) (src : f.object? i = some .original)
    (a : f.number? left = some (.ref .first)) (b : f.number? right = some (.ref .second)) :
    runOp policy ((env x).slots f) m (.swap i left right) =
      .ok ⟨s,(env x).slots (if s then f.set! i (.object .updated) else f),m⟩ := by
  have e : decide (x.val.a.toNat < x.val.vec.len ∧ x.val.b.toNat < x.val.vec.len) = s := x.property
  rw [Buffer.swap_op (held x src) (first x a) (second x b)]
  simp only [decided e]
  cases s <;> simp only [Bool.false_eq_true,↓reduceIte,Env.put] <;> rfl

private theorem swapLast (x : Input .swapRemove true) (src : f.object? i = some .original)
    (a : f.number? left = some (.ref .first)) (b : f.number? right = some (.ref .last)) :
    runOp policy ((env x).slots f) m (.swap i left right) =
      .ok ⟨true,(env x).slots (f.set! i (.object .swapped)),m⟩ := by
  have valid : x.val.a.toNat < x.val.vec.len := of_decide_eq_true x.property
  have lt := Buffer.last_lt (show x.val.vec.len ≠ 0 by omega)
  have last : readArg ((env x).slots f) right = .ok x.val.vec.last.toUInt64 := (env x).arg b
  rw [Buffer.swap_op (held x src) (first x a) last,UInt64.toNat_ofNat_of_lt' (Nat.lt_trans lt x.val.valid.length),
    if_pos ⟨valid,lt⟩,Env.put]
  rfl

private theorem takeLast (x : Input .swapRemove true) (src : f.object? i = some .swapped) :
    runOp policy ((env x).slots f) m (.take i j) = .ok ⟨true,(env x).slots (consume f i j),m⟩ := by
  have valid : x.val.a.toNat < x.val.vec.len := of_decide_eq_true x.property
  have live : Buffer.Holds ((env x).slots f) i (swapped x.val) := .inl ((env x).held src)
  have ne : (swapped x.val).len ≠ 0 := by simp only [swapped,Buffer.swap_len]; omega
  rw [Buffer.take live,if_neg ne,swapped,Buffer.back_of_swap valid,consume,Env.put,Env.put]
  rfl

def primitive (q : Operation) (s : Bool) (op : Op) (f : Frame) (m : Nat) :
    Option (Adapter.Effect (env (q := q) (s := s)) op f m) :=
  match q,s,op with
  | .release,_,.drop i =>
    if h : f.object? i = some .original ∧ m = 0 then
      some ⟨true,f.set! i .vacant,1,fun x => by
        obtain ⟨src,rfl⟩ := h
        dsimp only; rw [Buffer.drop_op (original x src),Env.put]; rfl⟩ else none
  | .pop,ok,.take i j =>
    if h : f.object? i = some .original then
      some ⟨ok,if ok then consume f i j else f,m,fun x => pop x h⟩ else none
  | .replace,ok,.exchange i a j =>
    if h : f.object? i = some .original ∧ f.number? a = some (.ref .first) ∧ f[j]? = some (reg .second) then
      some ⟨ok,if ok then consume f i j else f,m,fun x => replace x h.1 h.2.1 h.2.2⟩ else none
  | .swap,ok,.swap i a b =>
    if h : f.object? i = some .original ∧ f.number? a = some (.ref .first) ∧ f.number? b = some (.ref .second) then
      some ⟨ok,if ok then f.set! i (.object .updated) else f,m,fun x => swap x h.1 h.2.1 h.2.2⟩ else none
  | .swapRemove,_,.len dst src =>
    if h : f.object? src = some .original then
      some ⟨true,f.set! dst (reg .len),m,fun x => by
        dsimp only; rw [(held x h).len_op,Env.put]; rfl⟩ else none
  | .swapRemove,true,.swap i a b =>
    if h : f.object? i = some .original ∧ f.number? a = some (.ref .first) ∧ f.number? b = some (.ref .last) then
      some ⟨true,f.set! i (.object .swapped),m,fun x => swapLast x h.1 h.2.1 h.2.2⟩ else none
  | .swapRemove,true,.take i j =>
    if h : f.object? i = some .swapped then
      some ⟨true,consume f i j,m,fun x => takeLast x h⟩ else none
  | _,_,_ => none

end Edit

end Vive.Core.Reference.Library.WordVector
