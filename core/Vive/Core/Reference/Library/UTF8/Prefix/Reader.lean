-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF8.Prefix.Slots

/-! Read the full packet or the selected suffix path. Every
    load, including those overwritten by wider loads, must fit. -/
namespace Vive.Core.Reference.Library.UTF8.Prefix
open Adapter

private structure Access (w : Widths) (l : ByteLayout) (n : Number Term) where
  name : Mark
  read : ∀ x : Input w, let pos := ((env x).number n).toNat
    pos+l.bytes ≤ (cur x).r.len ∧ field (cur x).r pos l = fields (cur x) name

private def access? (w : Widths) (l : ByteLayout) : (n : Number Term) → Option (Access w l n)
  | .lit i =>
    if h : i.toNat+l.bytes ≤ size w then
      some ⟨.part i.toNat l,fun x => by
        have facts := bounds x
        exact ⟨by change i.toNat+l.bytes ≤ (cur x).r.len; omega,rfl⟩⟩
    else none
  | .ref (.var .pos) =>
    if h : l=.u64be ∧ count w=8 then
      some ⟨.direct,fun x => by
        have facts := bounds x
        have balance := (cur x).completes
        have eq : ((env x).number (.ref (.var .pos))).toNat = (cur x).i :=
          UInt64.toNat_ofNat_of_lt' (cur x).pos_fit
        dsimp only; rw [eq,h.1]; exact ⟨by change (cur x).i+8 ≤ _; omega,rfl⟩⟩
    else none
  | .ref (.bin .sub (.var .len) (.lit k)) =>
    if h : l=.u64be ∧ k=8 ∧ size w=8 then
      some ⟨.tail,fun x => by
        have facts := bounds x
        have len : (cur x).r.len.toUInt64.toNat = (cur x).r.len := UInt64.toNat_ofNat_of_lt' (cur x).r.sized
        have eq : ((env x).number (.ref (.bin .sub (.var .len) (.lit k)))).toNat = (cur x).r.len-8 := by
          change ((cur x).r.len.toUInt64-k).toNat = _
          rw [h.2.1,UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [len]; change 8 ≤ _; omega)),len]
          rfl
        dsimp only; rw [eq,h.1]; exact ⟨by change (cur x).r.len-8+8 ≤ _; omega,rfl⟩⟩
    else none
  | _ => none

private def primitive (w : Widths) (op : Op) (f : Frame) (m : Nat) : Option (Adapter.Effect (env (w:=w)) op f m) :=
  match op with
  | .len dst i =>
    if h : f.object? i = some () then
      some ⟨true,f.set! dst (key (bounded (size w) .len)),m,fun x => by
        have live : liveAt ((env x).slots f) i = .ok (.byteView (cur x).r.view) := (env x).held h
        simp only [runOp,readLength,live,Env.put,bind,Except.bind,pure,Except.pure,key,Env.value,sized]⟩
    else none
  | .byteLoad dst i a l => do
    if h : f.object? i=some () then
      let ⟨n,found⟩ ← (f.number? a).attach
      let path ← access? w l n
      return ⟨true,f.set! dst (key (.var path.name)),m,fun x => by
        have live : liveAt ((env x).slots f) i = .ok (.byteView (cur x).r.view) := (env x).held h
        have arg : readArg ((env x).slots f) a = .ok ((env x).number n) := (env x).arg found
        have room := Nat.not_lt.mpr (path.read x).1
        have got := (path.read x).2
        change (cur x).r.view.wordAt ((env x).memory m) ((env x).number n).toNat l = _ at got
        simp only [runOp,readByteView,live,arg,bind,Except.bind,pure,Except.pure,if_neg room,Env.put,got]
        rfl⟩
    none
  | _ => none

private theorem wide (h : n<2^64) :
    IR.Cmp.le.eval 8 n.toUInt64 = decide (min n 8=8) := by
  apply Bool.eq_iff_iff.mpr
  simp only [IR.Cmp.eval,decide_eq_true_eq,UInt64.le_iff_toNat_le,UInt64.toNat_ofNat_of_lt' h]
  change 8≤n ↔ _; omega

private def paths (p : Checked) : Cases spec Widths Term Unit p where
  all := (List.finRange 8).flatMap fun i => (List.finRange 8).map (i,·)
  covers := by
    have all : ∀ i : Fin 8, i ∈ List.finRange 8 := by decide +kernel
    intro ⟨i,j⟩; simp [all]
  classify := classify
  world _ := env
  pattern := pattern
  meaning := meaning
  reader w := {
    primitive := primitive w
    calculate := Formula.calculate values
    compare := fun op a b => match op,a,b with
      | .le,.lit k,.ref (.var .room) => if h : k=8 then
        some ⟨decide (count w=8),fun x => by subst k; rw [(bounds x).2]; exact wide (cur x).room_fit⟩ else none
      | .le,.lit k,.ref (.var .len) => if h : k=8 then
        some ⟨decide (size w=8),fun x => by subst k; rw [(bounds x).1]; exact wide (cur x).r.sized⟩ else none
      | _,_,_ => none }

abbrev Worker (p : Checked) (proc : CheckedProc) := Implementation spec p proc
def raw? (p : Checked) (proc : CheckedProc) : Option (Worker p proc) := (paths p).certify? proc

end Vive.Core.Reference.Library.UTF8.Prefix
