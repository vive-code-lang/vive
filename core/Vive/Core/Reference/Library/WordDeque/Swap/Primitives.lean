-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Swap.Slots
import Vive.Core.Reference.Library.WordDeque.Metrics

/-! At each primitive, the positions are obtained from the logical
    indices. The temporary gap permits moving the second word,
    including the coincident-endpoint case of swap-removal. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Swap
open Adapter

variable {q : Operation} {s : Tags} {f : Frame}

def metrics : Image.Metrics (values (α:=α) (q:=q) (t:=s)) .raw α :=
  ⟨fun x => x.val.deq.image,.ref .len,.ref .cap,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

private theorem firstBound (x : Input α q s) (ok : q.eligible x.val) : bucket x.val < x.val.deq.cap :=
  x.val.valid.position (Operation.indices ok).1
private theorem secondBound (x : Input α q s) (ok : q.eligible x.val) : q.endpoint x.val < x.val.deq.cap :=
  x.val.valid.position (Operation.indices ok).2

private theorem firstAddr (x : Input α q s) (ok : q.eligible x.val) (arg : f.number? a = some (.ref .left)) :
    Image.Address ((env x).slots f) a (bucket x.val) :=
  ⟨_,(env x).arg arg,x.val.valid.physical_word (Operation.indices ok).1⟩
private theorem secondAddr (x : Input α q s) (ok : q.eligible x.val) (arg : f.number? a = some (.ref (endpoint q))) :
    Image.Address ((env x).slots f) a (q.endpoint x.val) := by
  have val : readArg ((env x).slots f) a = .ok ((env x).scalar (endpoint q)) := (env x).arg arg
  rw [right x] at val
  exact ⟨_,val,x.val.valid.physical_word (Operation.indices ok).2⟩

private theorem original (x : Input α q s) (held : Image.located f i .raw) :
    Image.Holds ((env x).slots f) i x.val.deq.image := metrics.holds x held

private theorem has (x : Input α q s) (ok : q.eligible x.val) (held : Image.located f i .raw)
    (arg : f.number? a = some (.ref (endpoint q))) :
    runOp policy ((env x).slots f) m (.shas i a) = .ok ⟨true,(env x).slots f,m⟩ := by
  rw [(original x held).has (secondAddr x ok arg) (secondBound x ok),Operation.endpoint,x.val.valid.live (Operation.other ok)]
  rfl

private def taken (α : Type) [Resident α] (f : Frame) (i j) := (f.set! i (obj .taken)).set! j (item α)
private theorem take (x : Input α q s) (ok : q.eligible x.val) (held : Image.located f i .raw)
    (arg : f.number? a = some (.ref .left)) :
    runOp policy ((env x).slots f) m (.stake i a j) = .ok ⟨true,(env x).slots (taken α f i j),m⟩ := by
  rw [(original x held).take (firstAddr x ok arg) (firstBound x ok) (x.val.valid.live ok.1),taken,Env.put,Env.put,rendered]; rfl

private theorem move (x : Input α q s) (ok : q.eligible x.val) (held : f.object? i = some (.atom .taken))
    (src : f.number? a = some (.ref (endpoint q))) (dst : f.number? b = some (.ref .left)) :
    runOp policy ((env x).slots f) m (.smove i a i b) =
      .ok ⟨!s.same,(env x).slots (if s.same then f else f.set! i (obj .gap)),m⟩ := by
  have slot : Image.Holds ((env x).slots f) i (cut x.val) := .inl ((env x).held held)
  have x₁ := firstAddr x ok dst
  have x₂ := secondAddr x ok src
  obtain ⟨a₁,a₂⟩ := Operation.indices ok
  have other := Operation.other ok
  have v := x.val.valid
  have cell := v.taken (s := x.val.deq.image) a₁ a₂
  change (cut x.val).cell (q.endpoint x.val) = _ at cell
  rw [v.live other] at cell
  by_cases eq : first x.val = q.second x.val
  · have same : s.same = true := x.same.symm.trans (decide_eq_true eq)
    rw [if_pos eq] at cell
    rw [slot.move_empty x₂ x₁ (secondBound x ok) cell,same]; rfl
  · have same : s.same = false := x.same.symm.trans (decide_eq_false eq)
    rw [if_neg eq] at cell
    have empty : (cut x.val).cell (bucket x.val) = none := by simp [cut,Image.take]
    have moved : ((cut x.val).move (q.endpoint x.val) (bucket x.val)).storage = (q.gap x.val).storage := v.gap ok.1 other eq
    rw [slot.move x₂ x₁ (secondBound x ok) (firstBound x ok) cell empty,moved,same]
    simp only [Bool.false_eq_true,↓reduceIte,Env.put]; rfl

private def placed (f : Frame) (i j) := (f.set! j .vacant).set! i (obj .full)
private theorem put (x : Input α q s) (ok : q.eligible x.val) (held : f.object? i = some (.atom .gap))
    (pos : f.number? a = some (.ref (endpoint q))) (cell : f[j]? = some (item α)) :
    runOp policy ((env x).slots f) m (.sput i a j) = .ok ⟨true,(env x).slots (placed f i j),m⟩ := by
  have slot : Image.Holds ((env x).slots f) i (q.gap x.val) := .inl ((env x).held held)
  have empty : (q.gap x.val).cell (q.endpoint x.val) = none := by simp [Operation.gap,Operation.endpoint,Ring.gap,Image.take]
  have key : liveAt ((env x).slots f) j = .ok (Resident.value (selected x.val)) := (env x).live cell (rendered x)
  have saved : ((q.gap x.val).put (q.endpoint x.val) (selected x.val)).storage = (q.exchanged x.val).image.storage :=
    x.val.valid.filled ok.1 (Operation.other ok)
  rw [slot.put (secondAddr x ok pos) (secondBound x ok) empty key,saved,placed,Env.put,Env.put]; rfl

def primitive (q : Operation) (s : Tags) (op : Op) (f : Frame) (m : Nat) :
    Option (Adapter.Effect (env (α:=α) (q:=q) (t:=s)) op f m) := do
  if ok : s.ok q then
    match op with
    | .shas i a =>
      if h : Image.located f i .raw ∧ f.number? a = some (.ref (endpoint q)) then
        return ⟨true,f,m,fun x => has x (x.eligible.mpr ok) h.1 h.2⟩
      none
    | .stake i a j =>
      if h : Image.located f i .raw ∧ f.number? a = some (.ref .left) then
        return ⟨true,taken α f i j,m,fun x => take x (x.eligible.mpr ok) h.1 h.2⟩
      none
    | .smove i a j b =>
      if h : i = j ∧ f.object? i = some (.atom .taken) ∧ f.number? a = some (.ref (endpoint q)) ∧
          f.number? b = some (.ref .left) then
        return ⟨!s.same,if s.same then f else f.set! i (obj .gap),m,fun x => by
          obtain ⟨rfl,held,src,dst⟩ := h; exact move x (x.eligible.mpr ok) held src dst⟩
      none
    | .sput i a j =>
      if h : f.object? i = some (.atom .gap) ∧ f.number? a = some (.ref (endpoint q)) ∧ f[j]? = some (item α) then
        return ⟨true,placed f i j,m,fun x => put x (x.eligible.mpr ok) h.1 h.2.1 h.2.2⟩
      none
    | _ => none
  else none

end Swap

end Vive.Core.Reference.Library.WordDeque
