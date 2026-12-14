-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Compaction.Finish
import Vive.Core.Reference.Library.Collection.Dense.Edit.Preflight
import Vive.Core.Reference.Library.Collection.Dense.Edit.Reply
import Vive.Core.Reference.Library.Collection.Dense.Preflight

/-! Removing an arbitrary resident opens one hole. The same finish
    operation shifts the suffix into it for a raw or tagged caller. -/
namespace Vive.Core.Reference.Library.Collection.Dense.Edit
open Adapter Dense.Preflight

def Request.chosen (r : Request) := if h : r.i < r.n then r.items[r.i] else .word 0
def Request.survivors (r : Request) := (r.front ++ r.tail).toArray
def Request.cursor (r : Request) : Core.Compaction Value := ⟨r.front.toArray,1,r.tail⟩

structure Pick (w : Bool) extends Request where
  scalar : w → ∃ n, toRequest.chosen = .word n

def selected (x : Pick w) := x.toRequest.remove true
def extracted (form : ReplyKind) (x : Pick form.scalar) : Call :=
  let r := x.toRequest
  let items := if r.i < r.n then r.survivors else r.items
  ⟨replyArgs form.boxed #[r.owner r.items,word r.first] none,r.mem,r.policy,r.tail.length,true,
    reply form.boxed #[r.owner items,word r.first] (decide (r.i < r.n)) r.chosen,r.mem⟩

private inductive Mark where | index | length | item deriving DecidableEq
private inductive Role where | src | opened | skipped | closed | item deriving DecidableEq
private abbrev Item := Payload Mark Role
private abbrev Layout := Structured Mark Role
private def picked (w : Bool) : Item := if w then .word (.ref .item) else .atom .item
private def result (w : Bool) := (picked w).symbol
private def values (r : Request) : Env Mark Role where
  scalar | .index => r.first | .length => r.n.toUInt64
         | .item => match r.chosen with | .word x => x | _ => 0
  object
    | .src => .buffer r.cap r.items
    | .opened => .compact r.cap (Core.Compaction.startAt r.items r.i)
    | .skipped => .compact r.cap r.cursor
    | .closed => .buffer r.cap r.survivors
    | .item => r.chosen
  policy := r.policy
  memory _ := r.mem
  units := r.tail.length

private def order (x : Pick w) := position x.toRequest.i x.toRequest.n
private abbrev Input (w) := Sample (order (w:=w))
private def world (x : Input w b) := (values x.val.toRequest).structured
private theorem validIndex (r : Pick w) : order r = .lt ↔ r.toRequest.i < r.toRequest.n := earlier
private theorem inside (x : Input w .lt) : x.val.toRequest.i < x.val.toRequest.n := (validIndex x.val).mp x.property
private theorem value (x : Pick w) : (values x.toRequest).structured.value (result w) = some x.toRequest.chosen := by
  cases w
  · rfl
  · obtain ⟨n,h⟩ := x.scalar rfl
    simp only [values,result,picked,h];rfl

private def args : Layout := #[.object (.atom .src),.word (.ref .index),.vacant]
private def pattern (w : Bool) (o : Ordering) : Pattern Mark Item :=
  let ok := o == .lt
  ⟨args,ok,if ok then #[.object (.atom .closed),.word (.ref .index),result w] else args,0⟩
private theorem meaning (x : Pick w) : (pattern w (order x)).eval (values x.toRequest).structured = selected x := by
  by_cases hit : x.toRequest.i < x.toRequest.n
  · simp only [pattern,(validIndex x).mpr hit,beq_self_eq_true,↓reduceIte,selected,Request.remove,dif_pos hit,decide_eq_true hit]
    have got := value x
    unfold Request.chosen at got
    rw [dif_pos hit] at got
    change (⟨_,_,_,_,_,#[_,_,(values x.toRequest).structured.value (result w)],_⟩ : Call) = _
    rw [got];rfl
  · have bad : (order x == .lt) = false := by simp [mt (validIndex x).mp hit]
    simp only [pattern,bad,Bool.false_eq_true,↓reduceIte,selected,Request.remove,dif_neg hit,decide_eq_false hit]
    rfl

private def before : Layout := #[.object (.atom .skipped),.vacant]
private def after : Layout := #[.vacant,.object (.atom .closed)]

private def finish (g : Compaction.Finish.Certificate q) :
    Summary (world (w:=w) (b:=b)) p (entry world q before) 0 :=
  ⟨true,after,0,⟨4,2⟩,false,fun x => by
    let r := x.val.toRequest
    have size : r.cursor.pending.size = r.tail.length := by simp [Request.cursor]
    have kept : r.cursor.finish = r.survivors := by
      simp [Request.cursor,Core.Compaction.finish,Core.Compaction.contents,Request.survivors]
    have fits : Core.Compaction.Finish.cost r.cursor ≤ 4+2*r.tail.length := by
      unfold Core.Compaction.Finish.cost;rw [size];split <;> omega
    have run := g.exact (p:=p) (policy:=r.policy) (cap:=r.cap) (m:=r.mem) r.cursor (4+2*r.tail.length)
    rw [if_pos fits,kept] at run
    exact ⟨_,run,rfl⟩,by intro z;contradiction⟩

private theorem begin_ (x : Input w .lt) (f : Layout) (src : f.object? i = some (.atom .src))
    (index : f.number? a = some (.ref .index)) :
    let e := world x
    runOp policy (e.slots f) m (.compactOpen j i a) =
      .ok ⟨true,e.slots ((f.set! i .vacant).set! j (.object (.atom .opened))),m⟩ := by
  let r := x.val.toRequest
  have owner : liveAt ((world x).slots f) i = .ok (.buffer r.cap r.items) := (world x).held src
  have at_ : readArg ((world x).slots f) a = .ok r.first := (world x).arg index
  have safe : ¬r.first.toNat > r.items.size := Nat.not_lt_of_ge (Nat.le_of_lt (inside x))
  dsimp only
  rw [Env.put,Env.put]
  simp only [runOp,readBuffer,owner,at_,safe,bind,Except.bind,pure,Except.pure,↓reduceIte]
  rfl

private theorem take (x : Input w .lt) (f : Layout) (src : f.object? i = some (.atom .opened)) :
    let e := world x
    runOp policy (e.slots f) m (.compactNext i j) =
      .ok ⟨true,e.slots ((f.set! i (.object (.atom .skipped))).set! j (result w)),m⟩ := by
  let r := x.val.toRequest
  have hit : r.i < r.n := inside x
  let c := Core.Compaction.startAt r.items r.i
  have owner : liveAt ((world x).slots f) i = .ok (.compact r.cap c) := (world x).held src
  have next : c.next = some (r.items[r.i],r.cursor) := by
    have offset : r.front.length = r.i := by simp [Request.front,Nat.min_eq_left (Nat.le_of_lt hit)]
    simpa only [offset,Request.cursor] using Core.Compaction.startAt_next_split r.items r.front r.tail r.items[r.i] (r.split hit)
  have item : (world x).value (result w) = some r.items[r.i] := by
    change (values x.val.toRequest).structured.value (result w) = _
    rw [value,Request.chosen,dif_pos hit]
  dsimp only
  rw [Env.put,Env.put,item]
  simp only [runOp,readCompact,owner,bind,Except.bind,pure,Except.pure,next]
  rfl

private def reader [DecidableEq Instr] (w : Bool) (p : Checked) (b : Ordering) :
    Adapter.Reader (world (w:=w) (b:=b)) p where
  worker q f m := do
    if h : f=before ∧ m=0 then
      let g ← Compaction.Finish.certify? q
      return h.1 ▸ h.2 ▸ finish g.down
    none
  primitive op f m := match b,op with
    | .lt,.compactOpen j i a =>
      if h : f.object? i = some (.atom .src) ∧ f.number? a = some (.ref .index) then
        some ⟨true,(f.set! i .vacant).set! j (.object (.atom .opened)),m,fun x => begin_ x f h.1 h.2⟩ else none
    | .lt,.compactNext i j =>
      if h : f.object? i = some (.atom .opened) then
        some ⟨true,(f.set! i (.object (.atom .skipped))).set! j (result w),m,fun x => take x f h⟩ else none
    | pos,op => structured? (fun x : Input w pos => values x.val.toRequest) op f m

private def paths [DecidableEq Instr] (w : Bool) (p : Checked) :
    Cases (selected (w:=w)) Ordering Mark Item p where
  all := [.lt,.eq,.gt]
  covers := by intro b;cases b <;> decide
  classify := order
  world _ := world
  pattern := pattern w
  meaning _ x := by rcases x with ⟨r,rfl⟩;exact meaning r
  reader b := observe (reader w p b) (.atom .src) (.ref .index) .length b
    (fun x => ⟨x.val.cap,x.val.items,rfl,rfl⟩)
    (by
      intro x
      change position x.val.toRequest.i x.val.toRequest.n.toUInt64.toNat = _
      rw [UInt64.toNat_ofNat_of_lt' x.val.toRequest.fits]
      exact x.property)

private def tagged (form : ReplyKind) (b : Ordering) : Pattern Mark Item :=
  let ok := b == .lt
  let fields owner := #[.object (.atom owner),.word (.ref .index)]
  ⟨replyArgs form.boxed (fields .src) .vacant,true,
    response form.boxed (fields (if ok then .closed else .src)) ok (picked form.scalar),0⟩

def extracted? [DecidableEq Instr] (form : ReplyKind) (p : Checked) (q : CheckedProc) :
    Option (Implementation (extracted form) p q) :=
  let out : Cases (extracted form) Ordering Mark Item p := {paths form.scalar p with
    pattern := tagged form
    meaning b x := by
      rcases x with ⟨x,rfl⟩
      change (tagged form (order x)).eval (values x.toRequest).structured = extracted form x
      have item : (picked form.scalar).value (values x.toRequest) = x.toRequest.chosen := by
        have got := value x
        rw [result,Payload.render] at got
        exact Option.some.inj got
      have status : (order x == .lt) = decide (x.toRequest.i < x.toRequest.n) := by
        apply Bool.eq_iff_iff.mpr;simp [validIndex]
      simp only [tagged,Pattern.eval,extracted,argsEval,replyEval,item,status]
      by_cases hit : x.toRequest.i < x.toRequest.n <;> simp only [hit,decide_true,decide_false,Bool.false_eq_true,↓reduceIte] <;> rfl }
  out.certify? q

def remove? [DecidableEq Instr] (p : Checked) (q : CheckedProc) :
    Option (Implementation (fun r : Request => r.remove true) p q) := do
  let d ← (paths false p).certify? q
  return ⟨d.cost,fun r => d.executes ⟨r,by intro z;contradiction⟩⟩

end Vive.Core.Reference.Library.Collection.Dense.Edit
