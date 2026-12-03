-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Init.Model
import Vive.Core.Reference.Library.WordMap.Buckets
import Vive.Core.Reference.Library.Adapter.Structure
import Vive.Core.Reference.Library.Adapter.Partition

/-! Check initialization through the selected capacity worker, allocation,
    record construction and public Result injection. The scalar reservation
    remains present on every exit. -/
namespace Vive.Core.Reference.Library.WordMap

namespace Init
open Adapter

def args (r : Request) := #[word r.reserve,none]
def packed : Option Table → Value
  | none => .record [.word 1,.word 0]
  | some t => .record [.word 0,t.owner]
def output (r : Request) := #[word r.reserve,some (packed r.result)]

def signature (proc : CheckedProc) :=
  match proc.decl.args.map (fun s => (s.ty,s.live)) with
  | [(.word,true),(.named _ [],false)] => true
  | _ => false

structure Certificate (p : Checked) (proc : CheckedProc) where
  signature : signature proc
  steps : Nat
  constructs : ∀ r : Request,
    Returns p r.policy steps (Machine.frame proc (args r)) r.memory true (output r) r.final

private inductive Mark where
  | need | width | mask
  deriving DecidableEq

private abbrev Frame := Structured Mark Unit
private abbrev Sample (s : Status) := {r : Request // r.status = s}
private def values (d : Sample s) : Env Mark Unit where
  scalar
    | .need => d.val.reserve
    | .width => d.val.width.toUInt64
    | .mask => mask d.val.width
  object _ := (Table.blank d.val.width).storage
  policy := d.val.policy
  memory i := if i = 0 then d.val.memory else d.val.allocation.2

private abbrev env (d : Sample s) := (values d).structured
private def bucketArgs : Frame := #[.word (.lit 0),.word (.ref .need)]
private def bucketOut : Frame := #[.word (.ref .width),.word (.ref .need)]

private def summary (w : Buckets.Certificate p proc) : Summary (env (s := s)) p (entry env proc bucketArgs) m :=
  ⟨s != .exhausted,bucketOut,m,⟨Buckets.cost,0⟩,false,fun x => by
    have run := w.selects (n := 0) (policy := x.val.policy) (m := (env x).memory m) (.inl rfl) x.val.reserve.toNat_lt
    change Returns _ _ _ _ _ x.val.choice.isSome (Buckets.args x.val.width x.val.reserve.toNat) _ at run
    rw [Request.picked,x.property] at run
    simp only [Buckets.args,show x.val.reserve.toNat.toUInt64 = x.val.reserve by simp] at run
    exact run,by intro h; contradiction⟩

private def worker? [DecidableEq Instr] (p : Checked) (s : Status) : Summarize (env (s := s)) p :=
  fun proc input _ => do
    if h : input = bucketArgs then return h ▸ summary (← Buckets.certify? p proc)
    none

private def owner : Payload Mark Unit := .tuple [.atom (),.word (.ref .mask)]

private theorem supply (x : Sample s) (picked : s ≠ .exhausted) :
    Reference.request (env x).policy ((env x).memory 0) x.val.width = (s == .made,(env x).memory 1) := by
  change x.val.allocation = (s == .made,x.val.allocation.2)
  have h := x.val.grant (show x.val.status ≠ .exhausted by rw [x.property]; exact picked)
  rw [x.property] at h
  exact Prod.ext h rfl

private theorem allocate {f : Frame} (x : Sample s) (picked : s ≠ .exhausted)
    (h : f.number? a = some (.ref .width)) :
    runOp (env x).policy ((env x).slots f) ((env x).memory 0) (.sinit dst a) =
      .ok ⟨s == .made,(env x).slots (if s == .made then f.set! dst (.object (.atom ())) else f),(env x).memory 1⟩ := by
  have size : readArg ((env x).slots f) a = .ok x.val.width.toUInt64 := (env x).arg h
  have store : (env x).value (.object (.atom ())) = some (.indexed 0 (Array.replicate x.val.width none)) := by
    change some (Table.blank x.val.width).storage = _
    rw [Table.blank_storage]
  simp only [runOp,size,UInt64.toNat_ofNat_of_lt' x.val.width_layout.fits,supply x picked,bind,Except.bind]
  cases s == .made <;> simp only [Bool.false_eq_true,Bool.not_true,Bool.not_false,↓reduceIte,Env.put,store,pure,Except.pure]

private def reader [DecidableEq Instr] (p : Checked) (s : Status) : Reader (env (s := s)) p where
  worker := worker? p s
  calculate op a b := match op,a,b with
    | .sub,.ref .width,.lit v => if h : v = 1 then some ⟨.ref .mask,fun _ => by subst v; rfl⟩ else none
    | _,_,_ => none
  primitive op f m := match op with
    | .sinit dst a =>
      if h : f.number? a = some (.ref .width) ∧ m = 0 ∧ s ≠ .exhausted then
        let out := if s == .made then f.set! dst (.object (.atom ())) else f
        some ⟨s == .made,out,1,fun x => by rw [h.2.1]; exact allocate x h.2.2 h.1⟩
      else none
    | raw => structured? values raw f m

private def begin_ : Frame := #[.word (.ref .need),.vacant]
private def out (s : Status) : Frame :=
  let result := if s = .made then Payload.tuple [.word (.lit 0),owner]
    else Payload.tuple [.word (.lit 1),.word (.lit 0)]
  #[.word (.ref .need),result.symbol]

private theorem out_val (x : Sample s) : (env x).slots (out s) = output x.val := by
  unfold out output Request.result
  rw [x.property]
  by_cases made : s = .made
  · simp only [made,↓reduceIte,packed,Table.owner,Table.blank_width]; rfl
  · simp only [made,↓reduceIte]; rfl

private def final (s : Status) := if s = .exhausted then 0 else 1

private theorem mem_val (x : Sample s) : (env x).memory (final s) = x.val.final := by
  rw [Request.final,Request.picked,x.property]
  cases s <;> rfl

private def Correct (p : Checked) (proc : CheckedProc) (s : Status) (_ fuel : Nat) :=
  ∀ r : Request, r.status = s → Returns p r.policy fuel (Machine.frame proc (args r)) r.memory true (output r) r.final

private def validate [DecidableEq Instr] (p : Checked) (proc : CheckedProc) (s : Status) :
    Option (Plan (Correct p proc s)) := do
  let cert ← (reader p s).check proc begin_ (out s) true (final := final s)
  return ⟨⟨cert.cost.fixed,0⟩,fun n _ le r h => by
    let x : Sample s := ⟨r,h⟩
    simp only [Cost.bound,Nat.zero_mul,Nat.add_zero] at le
    have run := (cert.executes x).extend le
    rw [out_val,mem_val] at run
    exact run⟩

def certify? [DecidableEq Instr] (p : Checked) (proc : CheckedProc) : Option (Certificate p proc) := do
  if h : signature proc then
    let plan ← Plan.partition Status.all Status.covers (validate p proc)
    return ⟨h,plan.cost.fixed,fun r => plan.proves 0 _ (Nat.le_refl _) r.status r rfl⟩
  none

end Init

end Vive.Core.Reference.Library.WordMap
