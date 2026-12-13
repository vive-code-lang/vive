-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Clear.Heads
import Vive.Core.Reference.Library.Adapter.Cases

/-! Compose the sparse sweep and directory reset through
    the selected worker. An already empty set skips the
    loops and discards any old free-list head. -/
namespace Vive.Core.Reference.Library.WordSet.Clear

open Adapter
open WordDeque (Image)
def classify (x : Request) := decide (x.t.len=0)
abbrev Input := Sample classify
inductive Mark where | top | mask | free | count | cap deriving DecidableEq
inductive Data where | old | next | dir | reset deriving DecidableEq
abbrev Part := Payload Mark Data
abbrev Slot := Symbol Mark Part
abbrev Frame := Structured Mark Data
def num (n : Mark) : Part := .word (.ref n)
def zero : Part := .word (.lit 0)
def atom (d : Data) : Slot := .object (.atom d)
def set (b : Bool) (top free : Part) : Part :=
  .tuple [.atom (if b then .old else .next),.atom (if b then .dir else .reset),num .mask,top,free]
def old := set true (num .top) (num .free)
def cleared b := set b zero zero
def env (b) (x : Input b) : Env Mark Data where
  scalar
    | .top => x.val.t.top.toUInt64 | .mask => mask x.val.t.cap | .free => x.val.t.links vacant
    | .count => x.val.t.len.toUInt64 | .cap => x.val.t.cap.toUInt64
  object
    | .old => x.val.t.row.storage | .next => (Image.empty x.val.t.cap).storage
    | .dir => x.val.t.dir.owner | .reset => (reset x.val.t.dir).owner
  policy := x.val.policy
  memory _ := x.val.mem
  units := x.val.t.cap
abbrev world (b) := World.structured (env b)
theorem value (x : Input b) : (cleared b).value (env b x) = (table x.val.t).owner := by
  cases b
  · rfl
  · obtain ⟨s,d⟩ := skipped x.val.t x.val.valid (of_decide_eq_true x.property)
    change Value.record [x.val.t.row.storage,x.val.t.dir.owner,_,_,_] = _
    rw [s,d]; rfl
private def pat (b : Bool) : Pattern Mark Part := ⟨#[old.symbol],true,#[(cleared b).symbol],0⟩
private theorem meaning (b) (x : Input b) : (pat b).eval (world b x)=spec x.val := by
  rw [spec,←value x]; rfl

private def marked d := #[atom d,(num .mask).symbol]
private def heads (c : Heads.Certificate q) (b) : Summary (world b) p (entry (world b) q (marked .dir)) 0 :=
  ⟨true,marked .reset,0,⟨4,8⟩,false,fun x => by
    have run := c.resets (p:=p) (policy:=x.val.policy) (m:=x.val.mem) x.val.t.dir x.val.valid.fits
    have cost : Heads.cost x.val.t.dir.cap = 4+8*x.val.t.cap := by change 4*dirs x.val.t.cap+4=_; unfold dirs; omega
    rw [cost] at run; exact run,by intro h; contradiction⟩
private def sweep (c : Sparse.Sweep.Certificate q) (b) : Summary (world b) p (entry (world b) q #[atom .old]) 0 :=
  ⟨true,#[atom .next],0,⟨5,7⟩,false,fun x => by
    have h := sweeps (p:=p) (policy:=x.val.policy) (m:=x.val.mem) c x.val.valid
    have le : 7*x.val.table.len+5 ≤ 5+7*x.val.table.cap := by have := x.val.valid.inside; omega
    exact h.extend le,by intro h; contradiction⟩
private def calls [DecidableEq Instr] (p : Checked) (b : Bool) : Summarize (world b) p := fun q f m => do
  if h : f=marked .dir ∧ m=0 then
    let c ← Heads.certify? q
    return h.1 ▸ h.2 ▸ heads c.down b
  if h : f=#[atom .old] ∧ m=0 then
    let c ← Sparse.Sweep.certify? q
    return h.1 ▸ h.2 ▸ sweep c.down b
  none
private def metric (b) : Image.Metrics (env b) .old :=
  ⟨fun x => x.val.t.row,.ref .count,.ref .cap,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
private theorem test (x : Input b) : IR.Cmp.eq.eval x.val.t.len.toUInt64 0 = b := by
  have fit : x.val.t.len<2^64 := Nat.lt_of_le_of_lt x.val.valid.inside (cap_fit x.val.valid.fits)
  have h : IR.Cmp.eq.eval x.val.t.len.toUInt64 0 = classify x.val := by
    apply Bool.eq_iff_iff.mpr
    simp only [IR.Cmp.eval,beq_iff_eq,←UInt64.toNat_inj,UInt64.toNat_ofNat_of_lt' fit,UInt64.toNat_zero,classify,decide_eq_true_eq]
  exact h.trans x.property
def paths [DecidableEq Instr] (p : Checked) : Cases spec Bool Mark Part p where
  all := [true,false]
  covers := by decide
  world := world
  classify := classify
  pattern := pat
  meaning := meaning
  reader b := {
    worker := calls p b
    primitive op f m := (metric b).effect? op f m <|> structured? (env b) op f m
    compare op a v := match op,a,v with
      | .eq,.ref .count,.lit n => if h : n=0 then some ⟨b,fun x => by subst n; exact test x⟩ else none
      | _,_,_ => none }

def certify? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Implementation spec p q) :=
  (paths p).certify? q

/-- Observe the same count test through a shared receiver. -/
def isEmpty (x : Request) : Call :=
  let set := some (Value.reference x.t.owner)
  ⟨#[set,none],x.mem,x.policy,x.t.cap,true,#[set,word (if classify x then 1 else 0)],x.mem⟩

private def observation (b : Bool) : Pattern Mark Part :=
  let set := (Payload.ref old).symbol
  ⟨#[set,.vacant],true,#[set,.word (.lit (if b then 1 else 0))],0⟩

def isEmpty? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Implementation isEmpty p q) :=
  Cases.certify? (spec := isEmpty) {paths p with
    pattern := observation
    meaning := fun b x => by
      have h : classify x.val = b := x.property
      rw [isEmpty,h]; rfl} q

end Vive.Core.Reference.Library.WordSet.Clear
