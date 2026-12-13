-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Reserve.Reallocate.Slots

/-! The reallocator grows before moving either run. Every selected
    move has an occupied source and sufficient vacant destination
    slots, even when the source and destination overlap. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Reserve
open Adapter

namespace Reallocate

variable {f : Frame} {first stop dest : Arg}
private theorem address (x : Ready α s) (a : f.number? i = some (.ref k)) :
    Image.Address ((env x).slots f) i (values x.val k) :=
  Image.Address.ofWord ((env x).arg a) (fits x.val k)
private theorem held (x : Ready α s) (a : f.object? i = some .extended) :
    Image.Holds ((env x).slots f) i (x.val.ring.enlarged x.val.width) := .inl ((env x).held a)

private theorem grow (x : Ready α s) (h : f.object? i = some .incoming) (arg : f.number? a = some (.ref .newCap)) :
    runOp x.val.r.policy ((env x).slots f) x.val.r.mem (.reserve i a) =
      .ok ⟨s.ok,(env x).slots (if s.ok then f.set! i (.object .extended) else f),x.val.outcome.mem⟩ := by
  have p : liveAt ((env x).slots f) i = .ok x.val.ring.image.storage := (env x).held h
  have n : Image.Address ((env x).slots f) a x.val.width := address x arg
  have grant : (x.val.ring.image.allocated x.val.r.policy x.val.r.mem x.val.width).1 = s.ok := x.ok
  rw [Image.grow p n x.val.valid.more]; dsimp only; rw [grant]
  cases s.ok <;> simp only [Bool.false_eq_true,↓reduceIte,Env.put] <;> rfl

private theorem lower (x : Ready α s) (h : s.mode.run = .low) (src : f.object? i = some .extended)
    (a : f.number? first = some (.lit 0)) (n : f.number? stop = some (.ref .low)) (b : f.number? dest = some (.ref .cap)) :
    runOp policy ((env x).slots f) m (.smoveWithin i first stop dest) =
      .ok ⟨true,(env x).slots (f.set! i (.object .low)),m⟩ := by
  have room := low (x.way.trans h)
  have movable := x.val.valid.low_move room
  have src_ : Image.Address ((env x).slots f) first 0 := ⟨0,(env x).arg a,rfl⟩
  have end_ : Image.Address ((env x).slots f) stop (0+x.val.ring.low) := by rw [Nat.zero_add]; exact address x n
  rw [(held x src).transfer src_ (address x b) end_ movable,Env.put]; rfl

private theorem higher (x : Ready α s) (h : s.mode.run = .high) (src : f.object? i = some .extended)
    (a : f.number? first = some (.ref .head)) (n : f.number? stop = some (.ref .cap)) (b : f.number? dest = some (.ref .dst)) :
    runOp policy ((env x).slots f) m (.smoveWithin i first stop dest) =
      .ok ⟨true,(env x).slots (f.set! i (.object .high)),m⟩ := by
  have wrap := high (x.way.trans h)
  have movable := x.val.valid.high_move wrap
  have end_ : Image.Address ((env x).slots f) stop (x.val.ring.head+x.val.ring.high) := by
    rw [x.val.r.valid.head_high]; exact address x n
  rw [(held x src).transfer (address x a) (address x b) end_ movable,Env.put]; rfl

def primitive (s : Case) (op : Op) (f : Frame) (m : Nat) : Option (Adapter.Effect (env (α:=α) (s:=s)) op f m) :=
  match op,m with
  | .reserve i a,0 =>
    if h : f.object? i = some .incoming ∧ f.number? a = some (.ref .newCap) then
      some ⟨s.ok,if s.ok then f.set! i (.object .extended) else f,1,fun x => grow x h.1 h.2⟩ else none
  | .slen j i,m =>
    if h : f.object? i = some .extended then
      some ⟨true,f.set! j (reg .len),m,fun x => by dsimp only; rw [(held x h).length,Env.put]; rfl⟩ else none
  | .smoveWithin i a n b,m =>
    if h : f.object? i = some .extended then
      if g : s.mode.run = .low ∧ f.number? a = some (.lit 0) ∧ f.number? n = some (.ref .low) ∧ f.number? b = some (.ref .cap) then
        some ⟨true,f.set! i (.object .low),m,fun x => lower x g.1 h g.2.1 g.2.2.1 g.2.2.2⟩
      else if g : s.mode.run = .high ∧ f.number? a = some (.ref .head) ∧ f.number? n = some (.ref .cap) ∧ f.number? b = some (.ref .dst) then
        some ⟨true,f.set! i (.object .high),m,fun x => higher x g.1 h g.2.1 g.2.2.1 g.2.2.2⟩ else none
    else none
  | _,_ => none

end Reallocate

end Reserve

end Vive.Core.Reference.Library.WordDeque
