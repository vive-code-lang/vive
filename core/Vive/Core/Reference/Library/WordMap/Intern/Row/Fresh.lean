-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Intern.Row.Read
import Vive.Core.Reference.Library.Adapter.Initializer
import Vive.Core.Reference.Library.Adapter.Restrict

/-! Supply the declared row only when a new ordinal needs an append.
    Reserving and publishing the bucket are separate operations. -/
namespace Vive.Core.Reference.Library.WordMap.Intern.Row.Fresh
open Adapter
variable {K : Type} [KeyForm K] [DecidableEq K] [QueryKey K]

def Bound (v : Initializer.Item) (x : Input K) :=
  x.rows.item=v.value (Initializer.env (x.rows.policy,x.write.allocation.mem))

private def caller [Inhabited α] (args : Array α) := #[args[0]!,args[1]!,args[2]!,args[4]!]

def spec (x : Input K) : Call :=
  { x.spec with
    args:=caller x.args
    out:=caller x.result
    final:= if x.resident.isSome then release (KeyForm.stored x.query) x.rows.mem
      else if x.room.ok then x.write.allocation.mem else x.room.mem }

def pattern (b : Phase) : Pattern Mark Data :=
  let row := Row.pattern b
  {row with args:=caller row.args,out:=caller row.out,final:=if b.hit then 3 else if b.space then 2 else 1}

theorem meaning (y : Run (K:=K) b) : (pattern b).eval (world b y)=spec y.x := by
  let cut (r : Call) := {r with args:=caller r.args,out:=caller r.out,final:=(spec y.x).final}
  have eq := congrArg cut (Row.meaning y)
  change cut _ = spec y.x at eq
  rw [←eq]
  unfold cut pattern spec
  rw [y.hit,y.room]
  cases h : b.hit <;> cases h' : b.space <;> rfl

private def bucket : Data := .tuple [.word (.ref .hash),.atom .query,.word (.ref .count)]

private theorem publish (y : Run (K:=K) b) (take : b.take) (f : Frame)
    (held : f.object? a=some (.atom .reserved)) (index : f.number? arg = some (.ref .dest))
    (item : f.object? i=some bucket) :
    runOp policy ((world b y).slots f) mem (.sput a arg i)=
      .ok ⟨true,(world b y).slots ((f.set! i .vacant).set! a (atom .written)),mem⟩ := by
  let x := y.x.write
  let t := x.next
  let k := x.key
  obtain ⟨absent,ok⟩ := Bool.and_eq_true_iff.mp take
  have miss : x.table.get k = none := by
    have hit := y.hit
    change (x.table.get k).isSome = b.hit at hit
    cases e : x.table.get k
    · rfl
    · simp [e] at hit; simp [hit] at absent
  have ready : x.allocation.ok := (Bool.and_eq_true_iff.mp (show y.x.room.ok && x.allocation.ok from y.ok.trans ok)).2
  have valid : t.Valid := x.prepared.1
  have get : t.get k=none := (x.prepared.2.2 k).trans miss
  have hole : t.at? (t.cursor k)=none := by rw [valid.terminal,get];rfl
  have cells : liveAt ((world b y).slots f) a = .ok (t.storage wordValue) := (world b y).held held
  have pos : readArg ((world b y).slots f) arg = .ok (t.cursor k).toUInt64 := (world b y).arg index
  have value : liveAt ((world b y).slots f) i = .ok (x.item.record x.read) := by
    have keep : x.key=x.query := QueryKey.fresh x.invariant _ miss
    rw [(world b y).held item]
    change Except.ok (Value.record [.word _,KeyForm.stored x.query,_]) =
      .ok (Value.record [.word _,KeyForm.stored x.key,_])
    rw [keep];rfl
  have done_ : x.final .copyOrInsert=x.written := by
    have found : x.found=false := by change (x.table.get k).isSome=false;rw [miss];rfl
    simp [Write.Request.final,Write.Request.writes,ready,found]
  rw [Table.give cells pos (valid.cursor_fit _) (valid.cursor_lt (x.accepts ready).nz _) hole value,Env.put,Env.put]
  have saved : (world b y).value (atom .written)=some (x.written.storage wordValue) := by
    change some ((x.final .copyOrInsert).storage wordValue)=_
    rw [done_]
  rw [saved];rfl

open Machine
variable [Home.Select K] [QueryKey.Reader K] [DecidableEq Instr]

private def core (p : Checked) (b : Phase) : Reader (world (K:=K) b) p :=
  let row := Row.reader p b
  {row with
    worker q f m := reserve? p b q f m <|> row.worker q f m
    primitive op f m := match op with
      | .sput a arg i =>
        if h : b.take ∧ f.object? a=some (.atom .reserved) ∧ f.number? arg=some (.ref .dest) ∧
            f.object? i=some bucket then
          some ⟨true,(f.set! i .vacant).set! a (atom .written),m,
            fun y => publish y h.1 f h.2.1 h.2.2.1 h.2.2.2⟩
        else none
      | op => row.primitive op f m }

private abbrev sample (v : Initializer.Item) (b : Phase) := {y : Run (K:=K) b // Bound v y.x}
private abbrev inputs (v : Initializer.Item) (b : Phase) := fun y : sample (K:=K) v b => world b y.val

private def construct (c : Implementation (Initializer.spec v) p q) :
    Summary (inputs (K:=K) v b) p (entry (inputs v b) q #[.vacant]) 2 :=
  ⟨true,#[atom .item],2,⟨c.cost.bound 0,0⟩,false,fun y => by
    have run := c.executes (y.val.x.rows.policy,y.val.x.write.allocation.mem)
    have value := y.property
    unfold Bound at value
    change Returns _ _ (_+0*_) _ _ _ #[some y.val.x.rows.item] _
    rw [value,Nat.zero_mul,Nat.add_zero]
    exact run,by intro h;contradiction⟩

private def reader (v : Initializer.Item) (p : Checked) (b : Phase) : Reader (inputs (K:=K) v b) p :=
  let base := (core p b).specialize (fun y : sample (K:=K) v b => y.val)
  {base with worker q f m := do
    if h : f=#[.vacant] ∧ m=2 then
      let c ← Initializer.certify? v p q
      return h.1 ▸ h.2 ▸ construct c
    else base.worker q f m}

def paths (v : Initializer.Item) (p : Checked) :
    Family (fun x : Subtype (Bound (K:=K) v) => spec x.val) Phase Mark Data p :=
  let row : Family (spec (K:=K)) Phase Mark Data p :=
    ⟨Phase.all,Phase.covers,Run,fun _ y => y.x,Run.covers,world,pattern,fun _ y => meaning y,core p⟩
  {row.restrict (Bound v) with reader:=reader v p}

end Vive.Core.Reference.Library.WordMap.Intern.Row.Fresh
