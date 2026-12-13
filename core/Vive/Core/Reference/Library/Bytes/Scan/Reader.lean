-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Bytes.Scan.Scheme
import Vive.Core.Reference.Library.UTF8.ASCII.Fold
import Vive.Core.Reference.WindowCall

/-! Check scalar and whole-word reads against the live prefix.
    Larger groups compare two loans or fold the high bits of one. -/
namespace Vive.Core.Reference.Library.Bytes.Scan
open Adapter Order
variable {s : Mode}

private theorem source {k : Phase s} (x : Input k) (f : Frame) (h : f.object? src = some (.data b)) :
    readByteView ((env k x).slots f) src = .ok (s.source x.val.r b) := by
  have live : liveAt ((env k x).slots f) src = .ok (.byteView (s.source x.val.r b)) := (env k x).held h
  rw [readByteView,live]; rfl

private def initial : (s : Mode) → Stage s | .ascii => .probe | .common => .start
private def guard_ : Mode → Test × Bool | .ascii => (first64,true) | .common => (short,false)
private def index (k : Phase s) (last : Bool) : Term :=
  if s=.common ∧ k.stage=initial s then 0 else offset last
private abbrev permitted (k : Phase s) (b : Bool) :=
  (k.stage=initial s ∧ b=false ∧ guard_ s ∈ k.route.val.tests) ∨
  (k.stage=.tail ∧ (b=true ∨ (front,true) ∈ k.route.val.tests))

private theorem readable {k : Phase s} (x : Input k) (h : permitted k b) :
    (val x.val (index k b)).toNat=x.val.offset b ∧ x.val.offset b+8≤s.length x.val.r := by
  have ready := x.val.fits
  rcases h with ⟨stage,rfl,ok⟩ | ⟨stage,last⟩
  · cases s
    · have lt := (ahead x.val).mp (test x ok)
      simp only [stage,initial,Stage.fits] at ready
      rw [index,if_neg (by simp)]
      exact ⟨cursor x.val,by change x.val.i+8≤_; omega⟩
    · have wide := mt (small x.val).mpr (Bool.eq_false_iff.mp (test x ok))
      simp only [stage,initial,Stage.fits] at ready
      rw [index,if_pos ⟨rfl,stage⟩]
      change 0=x.val.i ∧ x.val.i+8≤_; omega
  · simp only [stage,Stage.fits] at ready
    rw [index,if_neg (by rw [stage]; cases s <;> simp [initial])]
    refine ⟨address x.val ready,?_⟩
    cases b
    · have lt := (front_ x.val ready).mp (test x (last.resolve_left (by decide)))
      change x.val.i+8≤_; omega
    · change s.length x.val.r-8+8≤_; omega

private def primitive (k : Phase s) (op : Op) (f : Frame) (m : Nat) : Option (Adapter.Effect (env k) op f m) :=
  match op with
  | .len dst src => match h : f.object? src with
    | some (.data b) =>
      let length := if s=.ascii then len else .var (.length b)
      some ⟨true,f.set! dst (key length),m,fun x => by
        have live : liveAt ((env k x).slots f) src = .ok (.byteView (s.source x.val.r b)) := (env k x).held h
        simp only [runOp,readLength,live,Env.put,bind,Except.bind,pure,Except.pure]
        cases s <;> rfl⟩
    | _ => none
  | .byteLoad dst src a .u8 => match from_ : f.object? src with
    | some (.data b) =>
      if h : f.number? a=some pos.asNumber ∧ (active,true) ∈ k.route.val.tests then
        some ⟨true,f.set! dst (key (.var (.byte b))),m,fun x => by
          have got : readArg ((env k x).slots f) a = .ok x.val.i.toUInt64 := (env k x).arg h.1
          have lt := Nat.lt_of_lt_of_le ((active_ x.val).mp (test x h.2)) (s.covers x.val.r b)
          dsimp only; rw [Bytes.load (s.width x.val.r b) lt (source x f from_) got,Env.put]; rfl⟩
      else none
    | _ => none
  | .byteLoad dst src a .u64le => match from_ : f.object? src with
    | some (.data b) =>
      let last := f.number? a != some (index k false).asNumber
      if h : f.number? a=some (index k last).asNumber ∧ permitted k last then
        some ⟨true,f.set! dst (key (.var (.probe b last))),m,fun x => by
          have got := (env k x).arg h.1
          rw [numeric] at got
          obtain ⟨at_,enough⟩ := readable x h.2
          have fit : ¬x.val.offset last+ByteLayout.u64le.bytes>(s.source x.val.r b).length :=
            Nat.not_lt.mpr (Nat.le_trans enough (s.covers x.val.r b))
          simp only [runOp,source x f from_,got,bind,Except.bind,at_,if_neg fit,Env.put]; rfl⟩
      else none
    | _ => none
  | other => Formula.primitive (fun x : Input k => values k.stage x.val) other f m

private def paired (k : Phase .common) (op : Op) (f : Frame) (m : Nat) : Option (Adapter.Effect (env k) op f m) :=
  match op with
  | .openWindow ⟨dst,src,at_,n,none⟩ => match from_ : f.object? src with
    | some (.data b) =>
      if h : f.number? at_=some pos.asNumber ∧ f.number? n=some (size k.stage).asNumber ∧
          (room k.stage,true) ∈ k.route.val.tests then
        some ⟨true,f.set! dst (.object (.group b)),m,fun x => by
          have start := (env k x).arg h.1
          have count := (env k x).arg h.2.1
          rw [numeric] at start count
          have enough := Nat.le_trans ((fits x.val).mp (test x h.2.2)) (Mode.common.covers x.val.r b)
          have nz : (k.stage.size==0)=false := by cases k.stage <;> decide
          simp only [runOp,readWindowStart,source x f from_,count,start,bind,Except.bind,pure,Except.pure,
            Option.bind,cursor,size_,ByteView.window,if_neg (Nat.not_lt.mpr enough),nz,Nat.mul_one,Env.put]; rfl⟩
      else none
    | _ => none
  | .equalViews dst a b =>
    if h : f.object? a=some (.group false) ∧ f.object? b=some (.group true) then
      some ⟨true,f.set! dst (key (.var .block)),m,fun x => by
        let pair := PrefixLength.group x.val.r.p x.val.i k.stage.size
        have left : liveAt ((env k x).slots f) a = .ok (.byteView pair.left) := (env k x).held h.1
        have right : readByteView ((env k x).slots f) b = .ok pair.right := by
          simp only [readByteView,Env.held _ h.2,bind,Except.bind]; rfl
        have got : equalViewValues ((env k x).slots f) ((env k x).memory m) a b = .ok (Guard.same pair) :=
          Guard.result pair left right
        simp only [runOp,got,Env.put,bind,Except.bind,pure,Except.pure]; rfl⟩
    else none
  | .endLoans loans => some ⟨true,f.clear loans,m,fun x => by simp only [runOp,Env.clear,pure,Except.pure]; rfl⟩
  | other => primitive k other f m

private def loanAt (k : Phase .ascii) (f : Frame) (args : List Nat) (w : CallWindow) :=
  w.stride = 1 ∧ (room k.stage,true) ∈ k.route.val.tests ∧ f.object? args[w.position]! = some (.data false) ∧
    f.number? w.start = some pos.asNumber ∧ f.number? w.count = some (size k.stage).asNumber

private instance {k : Phase .ascii} {args : List Nat} : Decidable (loanAt k f args w) := by unfold loanAt; infer_instance

private theorem project {k : Phase .ascii} {args : List Nat} (x : Input k) (h : loanAt k f args w) :
    prepareCall ((env k x).slots f) args [w] =
      .ok (some ((env k x).slots ((f.gather args).set! w.position (.object (.group false))),[(w.position,x.val.r.view)])) := by
  obtain ⟨stride,ok,src,at_,n⟩ := h
  have enough : x.val.i+k.stage.size ≤ (Mode.ascii.source x.val.r false).length := (fits x.val).mp (test x ok)
  have start := (env k x).arg at_
  have count := (env k x).arg n
  rw [numeric] at start count
  have nonzero : (k.stage.size==0)=false := by cases k.stage <;> decide
  rw [prepare_single (source x f src) start count,cursor,size_,ByteView.window,if_neg (Nat.not_lt.mpr enough),
    nonzero,stride,Nat.mul_one,Env.put,Env.args]
  rfl

private def window (k : Phase .ascii) (f : Frame) (args : List Nat) (ws : List CallWindow) :
    Option (Binding (env k) f args ws) :=
  match ws with
  | [w] => if h : loanAt k f args w then
      some (.single (.data false) (.group false) (fun x => x.val.r.view) (fun _ => rfl) (fun x => project x h))
    else none
  | _ => none

private def callIn : Frame := #[.object (.group false),.vacant]
private def callOut : Frame := #[.object (.group false),key (.var .block)]
private def summarize (k : Phase .ascii) (c : UTF8.ASCII.Fold.Worker k.stage.words p q) (h : (room k.stage,true) ∈ k.route.val.tests) :
    Summary (env k) p (entry (env k) q callIn) 0 :=
  ⟨true,callOut,0,⟨c.cost.fixed,0⟩,false,fun x =>
    c.executes ⟨x.val.r,x.val.i,(fits x.val).mp (test x h)⟩,by intro n; contradiction⟩

private def ascii (p : Checked) (k : Phase .ascii) : Reader (env k) p :=
  {Formula.reader p (values k.stage) (tree k.stage) k.route with
    primitive := primitive k
    window? := window k
    worker := fun q f m => do
      if h : f=callIn ∧ m=0 ∧ (room k.stage,true) ∈ k.route.val.tests then
        let c ← UTF8.ASCII.Fold.raw? k.stage.words p q
        return h.1 ▸ h.2.1 ▸ summarize k c h.2.2
      none}

private def reader (p : Checked) : (s : Mode) → (k : Phase s) → Reader (env k) p
  | .ascii,k => ascii p k
  | .common,k => {Formula.reader p (values k.stage) (tree k.stage) k.route with primitive := paired k}

private def checker (s : Mode) (p : Checked) : Flow.Flexible (scheme s) p := ⟨phases s,covers,reader p s,sound s⟩
private def price (rate : Nat) : Cost := ⟨rate*5,rate⟩
private theorem run (c : Flow.Proof (scheme s).invariant p q) (vac : VacantLocals q 24) (x : s.Request) :
    (spec s x).runs p q ((price c.rate).bound (s.length x)) := by
  have h := c.runs (entered s x)
  have n : c.rate*(scheme s).invariant.potential (entered s x) = (price c.rate).bound (s.length x) := by
    change c.rate*(s.length x+5) = c.rate*5+c.rate*(s.length x)
    rw [Nat.mul_add,Nat.add_comm]
  unfold Flow.Invariant.run at h
  rw [n] at h
  unfold Call.runs; rw [Machine.frame,entry_vacant_locals vac]; cases s <;> exact h

def raw? (s : Mode) (p : Checked) (q : CheckedProc) : Option (Implementation (spec s) p q) := do
  if v : VacantLocals q 24 then
    let c ← (checker s p).certify? q
    return ⟨price c.rate,run c v⟩
  none
end Vive.Core.Reference.Library.Bytes.Scan
