-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.MapInto.Reader

/-! A caller can assign a transferred word to a fresh scalar register.
    Use the generic worker proof, naming just those fields as words. -/
namespace Vive.Core.Reference.Library.MapInto.Forward
open Adapter

inductive Take where | into | drain | key | value deriving DecidableEq
def Take.query : Take → Query
  | .into => .next | .drain => .wrappedNext | .key => .key | .value => .value

structure Request (k v : Bool) where
  cur : Cursor
  key : UInt64
  value : UInt64
  keyWord : k → cur.pair.key=.word key
  valueWord : v → cur.pair.value=.word value

def spec (t : Take) (x : Request k v) := MapInto.spec t.query x.cur
private def live (x : Request k v) := x.cur.hit.isSome
private abbrev Input (k v b : Bool) := Sample (live (k:=k) (v:=v)) b
private inductive Field where | before | after | key | value deriving DecidableEq
private def env (t : Take) (x : Input k v b) : Env Bool Field where
  scalar n := if n then x.val.value else x.val.key
  object
    | .before => if t=.into then x.val.cur.token else x.val.cur.wrapped
    | .after => if t=.into then x.val.cur.after.token else x.val.cur.after.wrapped
    | .key => x.val.cur.pair.key
    | .value => x.val.cur.pair.value
  memory i := if i=0 then x.val.cur.mem else match t with
    | .key => release x.val.cur.pair.value x.val.cur.mem
    | .value => release x.val.cur.pair.key x.val.cur.mem
    | _ => x.val.cur.mem
  policy := x.val.cur.policy
  units := 0

private def key (k : Bool) : Symbol Bool Field := if k then .word (.ref false) else .object .key
private def value (v : Bool) : Symbol Bool Field := if v then .word (.ref true) else .object .value
private def pattern (t : Take) (k v b : Bool) : Pattern Bool Field :=
  let args := if t=.into ∨ t=.drain then #[.object .before,.vacant,.vacant] else #[.object .before,.vacant]
  let dst := match t with
    | .key => #[.object .after,key k]
    | .value => #[.object .after,value v]
    | _ => #[.object .after,key k,value v]
  ⟨args,b,if b then dst else args,if b then 1 else 0⟩

private theorem meaning (t : Take) (x : Input k v b) :
    (pattern t k v b).eval (env t x)=spec t x.val := by
  have h : x.val.cur.hit.isSome=b := x.property
  cases b
  · have miss : x.val.cur.hit=none := by cases e:x.val.cur.hit <;> simp_all
    have stay : x.val.cur.after=x.val.cur := by simp [Cursor.after,miss]
    cases t <;> simp only [spec,Take.query,MapInto.spec,transfer,miss,stay] <;> rfl
  · have hit : x.val.cur.hit=some x.val.cur.pair := by cases e:x.val.cur.hit <;> simp_all [Cursor.pair]
    have a : (env t x).value (key k)=some x.val.cur.pair.key := by
      cases k
      · rfl
      · rw [x.val.keyWord rfl];rfl
    have c : (env t x).value (value v)=some x.val.cur.pair.value := by
      cases v
      · rfl
      · rw [x.val.valueWord rfl];rfl
    cases t <;> simp only [spec,Take.query,MapInto.spec,transfer,hit]
    all_goals dsimp only [Option.map,Option.isSome]
    all_goals simp only [←a,←c];rfl

private def calls [DecidableEq Instr] (t : Take) (k v b : Bool) (p : Checked) :
    Summarize (env (k:=k) (v:=v) (b:=b) t) p := fun q f m => do
  let a := pattern t k v b
  if h : f=a.args ∧ m=0 then
    let c ← MapInto.certify? t.query p q
    return ⟨a.ok,a.out,a.final,c.cost,false,fun x => by
      have ran := c.executes x.val.cur
      change (spec t x.val).runs p q (c.cost.bound (spec t x.val).units) at ran
      rw [←meaning t x] at ran
      rw [h.1,h.2]
      exact ran,by intro z;contradiction⟩
  none

private def paths [DecidableEq Instr] (t : Take) (k v : Bool) (p : Checked) :
    Cases (spec (k:=k) (v:=v) t) Bool Bool Field p :=
  ⟨[false,true],by decide,live,fun _ => env t,pattern t k v,fun _ x => meaning t x,
    fun b => {worker:=calls t k v b p}⟩

def certify? [DecidableEq Instr] (t : Take) (k v : Bool) (p : Checked) (q : CheckedProc) :=
  (paths t k v p).certify? q

end Vive.Core.Reference.Library.MapInto.Forward
