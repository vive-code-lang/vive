-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Bytes.Walk.Numbers

/-! Follow the actual caller into its visitor on precisely the projected
    byte. The adapter binding handles the saved parent on return. -/
namespace Vive.Core.Reference.Library.Bytes.Walk.Symbolic
open Adapter

private theorem held (x : Point s) (view : f[i]? = some (.object .parent)) :
    liveAt ((env x).slots f) i = .ok (.byteView x.req.view) := (env x).live view rfl

private def primitive (s : Option Path) (op : Op) (f : Frame) (m : Nat) :
    Option (Adapter.Effect (readerEnv s) op f m) :=
  match op with
  | .len dst i =>
    if h : f[i]? = some (.object .parent) then
      some ⟨true,f.set! dst (arg .length),m,fun x => by
        have live := held x h
        dsimp only [readerEnv]
        simp only [runOp,readLength,live,Env.put,bind,Except.bind,pure,Except.pure]; rfl⟩
    else none
  | _ => none

private def loanAt (p : Path) (f : Frame) (args : List Nat) (w : CallWindow) :=
  w.stride = 1 ∧ p.lends = true ∧ f[args[w.position]!]? = some (.object .parent) ∧
    f.number? w.start = some (.ref .key) ∧ f.number? w.count = some (.lit 1)

private instance : Decidable (loanAt p f args w) := by unfold loanAt; infer_instance

private theorem project (x : Point (some p)) (h : loanAt p f args w) :
    prepareCall ((env x).slots f) args [w] =
      .ok (some ((env x).slots ((f.gather args).set! w.position (.object .child)),[(w.position,x.req.view)])) := by
  obtain ⟨unit,loan,view,key,one⟩ := h
  have parent : readByteView ((env x).slots f) args[w.position]! = .ok x.req.view := by
    simp only [readByteView,held x view,bind,Except.bind,pure,Except.pure]
  have start : readArg ((env x).slots f) w.start = .ok x.key.toUInt64 := (env x).arg key
  have count : readArg ((env x).slots f) w.count = .ok 1 := (env x).arg one
  rw [prepare_single parent start count,unit,Point.repr x.key_lt,UInt64.toNat_one,ByteView.window_one,
    if_pos (x.inside loan),Env.put,Env.args]
  rfl

private def window (s : Option Path) (f : Frame) (args : List Nat) (ws : List CallWindow) :
    Option (Binding (readerEnv s) f args ws) :=
  match s,ws with
  | some p,[w] =>
    if h : loanAt p f args w then
      some (.single .parent .child (fun x => x.req.view) (fun _ => rfl) (fun x => project x h))
    else none
  | _,_ => none

def reader (g : Checked) (s : Option Path) : Reader (readerEnv s) g where
  compare := compare? s
  calculate := calculate? s
  primitive := primitive s
  worker := worker g s
  window? := window s

end Vive.Core.Reference.Library.Bytes.Walk.Symbolic
