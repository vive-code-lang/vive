-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF8.ASCII.Scheme
import Vive.Core.Reference.WindowCall

/-! Match the actual scalar, word and fitted group calls.
    Every nested OR worker is checked against its own exact
    window. The original byte descriptor returns to the caller. -/
namespace Vive.Core.Reference.Library.UTF8.ASCII
open Adapter

private theorem input (x : Input k) (f : Frame) (h : f.object? src = some .data) :
    readByteView ((env k x).slots f) src = .ok x.val.r.view := by
  have live : liveAt ((env k x).slots f) src = .ok (.byteView x.val.r.view) := (env k x).held h
  rw [readByteView,live]; rfl

private abbrev permitted (k : Phase) (b : Bool) :=
  (k.stage=.probe ∧ b=false ∧ (first64,true) ∈ k.route.val.tests) ∨
  (k.stage=.tail ∧ (b=true ∨ (front,true) ∈ k.route.val.tests))

private theorem readable (x : Input k) (h : permitted k b) : 8≤x.val.r.len ∧ x.val.offset b+8≤x.val.r.len := by
  have ready := x.val.fits
  rcases h with ⟨stage,rfl,yes⟩ | ⟨stage,last⟩
  · have lt := (ahead x.val).mp (test x yes)
    simp only [stage,Stage.fits] at ready
    change 8≤x.val.r.len ∧ x.val.i+8≤x.val.r.len
    omega
  · simp only [stage,Stage.fits] at ready
    cases b
    · have lt := (front_ x.val ready).mp (test x (last.resolve_left (by decide)))
      change 8≤x.val.r.len ∧ x.val.i+8≤x.val.r.len
      omega
    · change 8≤x.val.r.len ∧ x.val.r.len-8+8≤x.val.r.len
      omega

private def primitive (k : Phase) (op : Op) (f : Frame) (m : Nat) : Option (Adapter.Effect (env k) op f m) :=
  match op with
  | .len dst src =>
    if h : f.object? src=some .data then
      some ⟨true,f.set! dst (key len),m,fun x => by
        have live : liveAt ((env k x).slots f) src = .ok (.byteView x.val.r.view) := (env k x).held h
        simp only [runOp,readLength,live,Env.put,bind,Except.bind,pure,Except.pure]; rfl⟩
    else none
  | .byteLoad dst src a .u8 =>
    if h : f.object? src=some .data ∧ f.number? a=some pos.asNumber ∧ (active,true)∈k.route.val.tests then
      some ⟨true,f.set! dst (key (.var .byte)),m,fun x => by
        have arg : readArg ((env k x).slots f) a = .ok x.val.i.toUInt64 := (env k x).arg h.2.1
        have lt := (active_ x.val).mp (test x h.2.2)
        dsimp only
        rw [Bytes.load x.val.r.sized lt (input x f h.1) arg,Env.put]; rfl⟩
    else none
  | .byteLoad dst src a .u64le =>
    let b := f.number? a != some pos.asNumber
    if h : f.object? src=some .data ∧ f.number? a=some (offset b).asNumber ∧ permitted k b then
      some ⟨true,f.set! dst (key (.var (.probe b))),m,fun x => by
        have arg := (env k x).arg h.2.1
        rw [numeric] at arg
        obtain ⟨wide,enough⟩ := readable x h.2.2
        have fits_ : ¬x.val.offset b+ByteLayout.u64le.bytes>x.val.r.view.length := Nat.not_lt.mpr enough
        simp only [runOp,input x f h.1,arg,bind,Except.bind,address x.val wide,if_neg fits_,Env.put]; rfl⟩
    else none
  | other => Formula.primitive (fun x : Input k => values k.stage x.val) other f m

private def loanAt (k : Phase) (f : Frame) (args : List Nat) (w : CallWindow) :=
  w.stride = 1 ∧ (room k.stage,true) ∈ k.route.val.tests ∧ f.object? args[w.position]! = some .data ∧
    f.number? w.start = some pos.asNumber ∧ f.number? w.count = some (groupSize k.stage).asNumber

private instance {args : List Nat} : Decidable (loanAt k f args w) := by unfold loanAt; infer_instance

private theorem project {args : List Nat} (x : Input k) (h : loanAt k f args w) :
    prepareCall ((env k x).slots f) args [w] =
      .ok (some ((env k x).slots ((f.gather args).set! w.position (.object .group)),[(w.position,x.val.r.view)])) := by
  obtain ⟨stride,ok,src,at_,n⟩ := h
  have enough := (fits x.val).mp (test x ok)
  have start := (env k x).arg at_
  have count := (env k x).arg n
  rw [numeric] at start count
  have nonzero : (8*k.stage.words==0)=false := by cases k.stage <;> decide
  rw [prepare_single (input x f src) start count,cursor,groupBytes,ByteView.window,if_neg (Nat.not_lt.mpr enough),
    nonzero,stride,Nat.mul_one,Env.put,Env.args]
  rfl

private def window (k : Phase) (f : Frame) (args : List Nat) (ws : List CallWindow) :
    Option (Binding (env k) f args ws) :=
  match ws with
  | [w] => if h : loanAt k f args w then
      some (.single .data .group (fun x => x.val.r.view) (fun _ => rfl) (fun x => project x h))
    else none
  | _ => none

private def callIn : Frame := #[.object .group,.vacant]
private def callOut : Frame := #[.object .group,key (.var .block)]
private def summarize (k : Phase) (c : Fold.Worker k.stage.words p q) (h : (room k.stage,true) ∈ k.route.val.tests) :
    Summary (env k) p (entry (env k) q callIn) 0 :=
  ⟨true,callOut,0,⟨c.cost.fixed,0⟩,false,fun x =>
    c.executes ⟨x.val.r,x.val.i,(fits x.val).mp (test x h)⟩,by intro n; contradiction⟩

private def reader (p : Checked) (k : Phase) : Reader (env k) p :=
  {Formula.reader p (values k.stage) (tree k.stage) k.route with
    primitive := primitive k
    window? := window k
    worker := fun q f m => do
      if h : f=callIn ∧ m=0 ∧ (room k.stage,true) ∈ k.route.val.tests then
        let c ← Fold.raw? k.stage.words p q
        return h.1 ▸ h.2.1 ▸ summarize k c h.2.2
      none}

private def checker (p : Checked) : Flow.Flexible scheme p := ⟨phases,covers,reader p,sound⟩
abbrev Worker (p : Checked) (q : CheckedProc) := Implementation spec p q
private def price (rate : Nat) : Cost := ⟨rate*5,rate⟩
private theorem run (c : Flow.Proof scheme.invariant p q) (vac : VacantLocals q 24) (x : Request) :
    (spec x).runs p q ((price c.rate).bound x.len) := by
  have h := c.runs (entered x)
  have n : c.rate*scheme.invariant.potential (entered x) = (price c.rate).bound x.len := by
    change c.rate*(x.len+5) = c.rate*5+c.rate*x.len
    rw [Nat.mul_add,Nat.add_comm]
  unfold Flow.Invariant.run at h
  rw [n] at h
  unfold Call.runs; rw [Machine.frame,entry_vacant_locals vac]; exact h

def raw? (p : Checked) (q : CheckedProc) : Option (Worker p q) := do
  if v : VacantLocals q 24 then
    let c ← (checker p).certify? q
    return ⟨price c.rate,run c v⟩
  none
end Vive.Core.Reference.Library.UTF8.ASCII
