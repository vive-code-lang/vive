-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Init.Model
import Vive.Core.Reference.Library.WordMap.Buckets
import Vive.Core.Reference.Library.Adapter.Structure
import Vive.Core.Reference.Library.Adapter.Layout

/-! Initialization consumes a vacant result slot and retains the reserve
    on both exits. Only a grant installs the owner. -/
namespace Vive.Core.Reference.Library.WordMap

namespace Init
open Adapter

def spec (r : Request) : Call :=
  ⟨#[none,word r.reserve],r.memory,r.policy,0,r.status == .made,
    #[r.result.map (·.owner),word r.reserve],r.final⟩

/-- A constructor that returns its owner puts the reserve first. -/
def returned : Adapter.Layout :=
  ⟨[.input 1,.vacant],.original,[.output 1,.output 0],[.output 1,.vacant]⟩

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

private def outcome (s : Status) : Pattern Mark (Payload Mark Unit) :=
  ⟨#[.vacant,.word (.ref .need)],s == .made,
    #[if s = .made then owner.symbol else .vacant,.word (.ref .need)],if s = .exhausted then 0 else 1⟩

def paths [DecidableEq Instr] (p : Checked) : Cases spec Status Mark (Payload Mark Unit) p where
  all := Status.all
  covers := Status.covers
  classify := Request.status
  world _ := env
  pattern := outcome
  meaning s x := by
    unfold spec Request.result Request.final
    rw [Request.picked,x.property]
    cases s <;>simp only [↓reduceIte,Option.map,Table.owner,Table.blank_width] <;>rfl
  reader := reader p

end Init

end Vive.Core.Reference.Library.WordMap
