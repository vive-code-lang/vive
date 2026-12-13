-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF8.ASCII.Model

/-! Replay a fixed-width call to the OR worker. Each update
    combines the next little-endian word with the previous fold. -/
namespace Vive.Core.Reference.Library.UTF8.ASCII.Fold
open Adapter

structure Input (k : Nat) where
  r : Request
  pos : Nat
  fits : pos+8*k≤r.len

def view (x : Input k) : ByteView := {x.r.view with start := x.r.view.start+x.pos,length := 8*k}
def spec (x : Input k) : Call :=
  let v := Bytes.view (view x)
  ⟨#[v,none],x.r.mem,x.r.policy,0,true,#[v,word (fold x.r x.pos k)],x.r.mem⟩

inductive Mark where | element (at_ : Nat) | total (words : Nat)
  deriving DecidableEq
abbrev Frame := Template Mark Unit
def total (k : Nat) : Number Mark := if k=0 then .lit 0 else .ref (.total k)
def env (x : Input k) : Env Mark Unit where
  scalar
    | .element i => wordAt x.r (x.pos+8*i)
    | .total i => fold x.r x.pos i
  object _ := .byteView (view x)
  memory _ := x.r.mem
  policy := x.r.policy

private theorem accumulated (x : Input k) (i : Nat) : (env x).number (total i) = fold x.r x.pos i := by
  unfold total; split
  · subst i; rfl
  · rfl

private theorem loaded (x : Input k) (i : Nat) :
    (view x).wordAt x.r.mem i .u64le = wordAt x.r (x.pos+i) := by
  simp only [view,wordAt,ByteView.wordAt,Nat.add_assoc]

private def primitive (k : Nat) (op : Op) (f : Frame) (m : Nat) : Option (Adapter.Effect (env (k:=k)) op f m) :=
  match op with
  | .len dst src =>
    if h : f.object? src=some () then
      some ⟨true,f.set! dst (.word (.lit (8*k).toUInt64)),m,fun x => by
        have live : liveAt ((env x).slots f) src = .ok (.byteView (view x)) := (env x).held h
        simp only [runOp,readLength,live,bind,Except.bind,pure,Except.pure,Env.put]; rfl⟩
    else none
  | .divmod q r a b =>
    if h : f.number? a=some (.lit (8*k).toUInt64) ∧ f.number? b=some (.lit 8) then
      let n := (8*k).toUInt64
      some ⟨true,(f.set! q (.word (.lit (n/8)))).set! r (.word (.lit (n%8))),m,fun x => by
        have a_ : readArg ((env x).slots f) a = .ok n := (env x).arg h.1
        have b_ : readArg ((env x).slots f) b = .ok 8 := (env x).arg h.2
        simp only [runOp,a_,b_,bind,Except.bind,pure,Except.pure,Env.put]; rfl⟩
    else none
  | .byteLoad dst src offset .u64le =>
    match a : f.number? offset with
    | some (.lit n) =>
      if h : f.object? src=some () ∧ n.toNat%8=0 ∧ n.toNat+8≤8*k then
        some ⟨true,f.set! dst (.word (.ref (.element (n.toNat/8)))),m,fun x => by
          have live : liveAt ((env x).slots f) src = .ok (.byteView (view x)) := (env x).held h.1
          have arg : readArg ((env x).slots f) offset = .ok n := (env x).arg a
          have fits : ¬n.toNat+ByteLayout.u64le.bytes > (view x).length := Nat.not_lt.mpr h.2.2
          have got : (view x).wordAt ((env x).memory m) n.toNat .u64le = wordAt x.r (x.pos+8*(n.toNat/8)) := by
            rw [show 8*(n.toNat/8)=n.toNat by omega]; exact loaded x n.toNat
          simp only [runOp,readByteView,live,arg,bind,Except.bind,pure,Except.pure,if_neg fits,Env.put,got]
          rfl⟩
      else none
    | _ => none
  | _ => none

private def pattern (k : Nat) : Pattern Mark Unit :=
  ⟨#[.object (),.vacant],true,#[.object (),.word (total k)],0⟩

private def paths (p : Checked) (k : Nat) : Family (spec (k:=k)) Unit Mark Unit p where
  all := [()]
  covers := by simp
  input _ := Input k
  request _ := id
  complete x := ⟨(),x,rfl⟩
  world _ := env
  pattern _ := pattern k
  meaning _ x := by
    simp only [pattern,Pattern.eval,Env.slots,List.map_toArray,List.map_cons,List.map_nil,Env.value,accumulated]
    rfl
  reader _ := {
    trips := k
    primitive := primitive k
    calculate := fun op a b => match op,b with
      | .bor,.ref (.element j) => if h : a=total j then
        some ⟨total (j+1),fun x => by rw [h,accumulated,accumulated]; rfl⟩ else none
      | _,_ => none }

abbrev Worker (k : Nat) (p : Checked) (q : CheckedProc) := Implementation (spec (k:=k)) p q
def raw? (k : Nat) (p : Checked) (q : CheckedProc) : Option (Worker k p q) := (paths p k).certify? q

end Vive.Core.Reference.Library.UTF8.ASCII.Fold
