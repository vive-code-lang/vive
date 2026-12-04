-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Managed.Symbolic.Slots

namespace Vive.Core.Native.ObjectC.Managed.Symbolic
open Reference
open C.Objects.Managed.Symbolic (Env Above)

private def elements : Value → Option (List Value)
  | .record xs | .reference (.record xs) => some xs
  | .buffer _ xs | .reference (.buffer _ xs) => some xs.toList
  | _ => none

private theorem borrow_cell (h : liveAt s src = .ok obj) (arg : readArg s a = .ok n) (data : elements obj = some vs) :
    runOp policy s m (.borrowCell dst src a) =
      match vs[n.toNat]? with
      | none => .ok ⟨false,s,m⟩
      | some v => .ok ⟨true,s.set! dst (some (.reference v)),m⟩ := by
  unfold elements at data
  split at data <;> try contradiction
  all_goals cases data
  all_goals simp only [runOp,h,arg,bind,Except.bind,pure,Except.pure,Array.getElem?_toList]
  all_goals split <;> split <;> simp_all

private abbrev Item (k : Nat) (vs : List Value) (n : Number) :=
  {item : Option Value // ∀ e,Above k e → vs[(num e n).toNat]? = item}

private def item (k : Nat) (vs : List Value) : (n : Number) → Option (Item k vs n)
  | .lit i => some ⟨vs[i.toNat]?,fun _ _ => rfl⟩
  | .ref i => if outside : vs.length ≤ k then
      some ⟨none,fun _ h => List.getElem?_eq_none (Nat.le_trans outside (h i))⟩
    else none

private def borrow (cut : Nat) (cfg : RunPolicy) (s : Template) (m : Memory) (dst src : Nat) (arg : Arg) :
    Option (Effect cut cfg s m (.borrowCell dst src arg)) := do
  let ⟨obj,h⟩ ← live s src
  let ⟨arg_,r⟩ ← number s arg
  match data : elements obj with
  | none => none
  | some vs =>
    let ⟨v,read⟩ ← item cut vs arg_
    match v with
    | none => return ⟨false,s,m,fun e hi => by rw [borrow_cell (h e) (r e) data,read e hi]⟩
    | some x => return ⟨true,write s dst (.reference x),m,fun e hi => by rw [borrow_cell (h e) (r e) data,read e hi,written]⟩

private def exchange (cut : Nat) (cfg : RunPolicy) (s : Template) (m : Memory) (src : Nat) (arg : Arg) (dst : Nat) :
    Option (Effect cut cfg s m (.exchange src arg dst)) := do
  let ⟨.record vs,h⟩ ← live s src | none
  let ⟨a,r⟩ ← number s arg
  match a with
  | .ref i =>
    if out : vs.length ≤ cut then
      return ⟨false,s,m,fun e hi => by
        have miss : vs[(num e (.ref i)).toNat]? = none := List.getElem?_eq_none (Nat.le_trans out (hi i))
        simp only [runOp,h e,r e,miss,bind,Except.bind]; rfl⟩
    none
  | .lit n =>
    match read : vs[n.toNat]? with
    | none => return ⟨false,s,m,fun e _ => by
        have key : readArg (slots e s) arg = .ok n := r e
        simp only [runOp,h e,key,read,bind,Except.bind]; rfl⟩
    | some v =>
      let ⟨new_,g⟩ ← live s dst
      return ⟨true,write (write s src (.record (vs.set n.toNat new_))) dst v,m,fun e _ => by
        have key : readArg (slots e s) arg = .ok n := r e
        simp only [runOp,h e,key,g e,read,written,bind,Except.bind]; rfl⟩

def items? (cut : Nat) (cfg : RunPolicy) (s : Template) (m : Memory) : (op : Op) → Option (Effect cut cfg s m op)
  | .exchange src arg dst => exchange cut cfg s m src arg dst
  | .borrowCell dst src arg => borrow cut cfg s m dst src arg
  | _ => none

end Vive.Core.Native.ObjectC.Managed.Symbolic
