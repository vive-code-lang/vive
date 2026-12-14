-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordVector.Edit.Slots

/-! A swap followed by a take returns the former indexed resident. -/
namespace Vive.Core.Reference.Library.WordVector.Edit
open Adapter Collection.Dense.Edit
variable {q : Operation} {k : ReplyKind} {s : Bool} {f : Frame}

private theorem buffer (x : Input q k s) (h : f.object? i = some (.atom .original)) :
    readBuffer ((env x).slots f) i = .ok (x.val.cap,x.val.items) := by
  rw [readBuffer,(env x).held h];rfl

private def consume (k : ReplyKind) (f : Frame) (i j : Nat) := (f.set! i (obj .updated)).set! j (picked k).symbol
private theorem consumed (x : Input q k s) :
    (env x).slots (consume k f i j) =
      (((env x).slots f).set! i (x.val.toRequest.owner (q.update x.val.toRequest))).set! j
        (some (q.observed x.val.toRequest)) := by
  simp only [consume,Env.put,env,Payload.render,observed];rfl

private theorem pop (x : Input .pop k s) (src : f.object? i = some (.atom .original)) :
    runOp policy ((env x).slots f) m (.take i j) =
      .ok ⟨s,(env x).slots (if s then consume k f i j else f),m⟩ := by
  have ok : decide (x.val.items.size ≠ 0) = s := x.property
  rw [runOp,buffer x src]
  cases got : x.val.items.back? with
  | none =>
    have e := Array.size_eq_zero_iff.mpr (Array.back?_eq_none_iff.mp got)
    simp only [← ok,e,got,bind,Except.bind,pure,Except.pure];rfl
  | some v =>
    have e : x.val.items.size ≠ 0 := by
      intro z
      rw [Array.size_eq_zero_iff.mp z] at got;contradiction
    simp only [← ok,decide_eq_true e,↓reduceIte,consumed,Operation.observed,got,bind,Except.bind,pure,Except.pure]
    rfl

private theorem replace (x : Input .replace k s) (src : f.object? i = some (.atom .original))
    (idx : f.number? arg = some (.ref .first)) (word_ : f[j]? = some (reg .second)) :
    runOp policy ((env x).slots f) m (.exchange i arg j) =
      .ok ⟨s,(env x).slots (if s then consume k f i j else f),m⟩ := by
  have live : liveAt ((env x).slots f) i = .ok (.buffer x.val.cap x.val.items) := (env x).held src
  have pos : readArg ((env x).slots f) arg = .ok x.val.first := (env x).arg idx
  have item : liveAt ((env x).slots f) j = .ok (.word x.val.second) := (env x).live word_ rfl
  have test : decide (x.val.first.toNat < x.val.items.size) = s := x.property
  by_cases ok : x.val.first.toNat < x.val.items.size <;>
    simp only [runOp,live,buffer x src,pos,item,bind,Except.bind,pure,Except.pure] <;>
    simp [←test,ok,IndexedBuffer.exchange,consumed,Operation.observed,Operation.update,Request.owner]
  simp [Array.setIfInBounds,ok]

private theorem swap (x : Input .swap k s) (src : f.object? i = some (.atom .original))
    (left : f.number? a = some (.ref .first)) (right : f.number? d = some (.ref .second)) :
    runOp policy ((env x).slots f) m (.swap i a d) =
      .ok ⟨s,(env x).slots (if s then f.set! i (obj .updated) else f),m⟩ := by
  have first : readArg ((env x).slots f) a = .ok x.val.first := (env x).arg left
  have second : readArg ((env x).slots f) d = .ok x.val.second := (env x).arg right
  have test : decide (x.val.first.toNat < x.val.items.size ∧ x.val.second.toNat < x.val.items.size) = s := x.property
  have upd : (env x).value (obj .updated) = x.val.toRequest.owner (Operation.swap.update x.val.toRequest) := rfl
  by_cases l : x.val.first.toNat < x.val.items.size <;> by_cases r : x.val.second.toNat < x.val.items.size <;>
    simp only [runOp,buffer x src,first,second,bind,Except.bind,pure,Except.pure,←test,l,r,
      true_and,false_and,decide_true,decide_false,↓reduceIte,Bool.false_eq_true,Env.put,upd] <;>
    simp [IndexedBuffer.swap,l,r,Operation.update,Request.owner]

private theorem swapLast (x : Input .swapRemove k true) (src : f.object? i = some (.atom .original))
    (left : f.number? a = some (.ref .first)) (right : f.number? d = some (.ref .last)) :
    runOp policy ((env x).slots f) m (.swap i a d) =
      .ok ⟨true,(env x).slots (f.set! i (obj .swapped)),m⟩ := by
  have valid : x.val.first.toNat < x.val.items.size := of_decide_eq_true x.property
  have last := x.val.toRequest.lastInside valid
  have first : readArg ((env x).slots f) a = .ok x.val.first := (env x).arg left
  have second : readArg ((env x).slots f) d = .ok x.val.toRequest.last.toUInt64 := (env x).arg right
  have upd : (env x).value (obj .swapped) = x.val.toRequest.owner (Operation.swapped x.val.toRequest) := rfl
  simp only [runOp,buffer x src,first,second,bind,Except.bind,pure,Except.pure,Env.put,upd,
    UInt64.toNat_ofNat_of_lt' (Nat.lt_trans last x.val.toRequest.fits)]
  simp [valid,last,IndexedBuffer.swap,Operation.swapped,Request.moved,Request.owner]

private theorem takeLast (x : Input .swapRemove k true) (src : f.object? i = some (.atom .swapped)) :
    runOp policy ((env x).slots f) m (.take i j) = .ok ⟨true,(env x).slots (consume k f i j),m⟩ := by
  have valid : x.val.first.toNat < x.val.items.size := of_decide_eq_true x.property
  have arr : readBuffer ((env x).slots f) i = .ok (x.val.cap,Operation.swapped x.val.toRequest) := by
    rw [readBuffer,(env x).held src];rfl
  simp only [runOp,arr,bind,Except.bind,pure,Except.pure,consumed]
  simp [Operation.observed,Operation.update,Operation.swapped,
    valid,Request.back,Request.owner]

def primitive (q : Operation) (form : ReplyKind) (s : Bool) (op : Op) (f : Frame) (m : Nat) :
    Option (Adapter.Effect (env (q:=q) (k:=form) (s:=s)) op f m) :=
  match q,s,op with
  | .release,_,.drop i =>
    if h : f.object? i = some (.atom .original) ∧ m = 0 then
      some ⟨true,f.set! i .vacant,1,fun x => by
        obtain ⟨src,rfl⟩ := h
        dsimp only; rw [runOp,(env x).held src,Env.put]; rfl⟩ else none
  | .pop,ok,.take i j =>
    if h : f.object? i = some (.atom .original) then
      some ⟨ok,if ok then consume form f i j else f,m,fun x => pop x h⟩ else none
  | .replace,ok,.exchange i a j =>
    if h : f.object? i = some (.atom .original) ∧ f.number? a = some (.ref .first) ∧ f[j]? = some (reg .second) then
      some ⟨ok,if ok then consume form f i j else f,m,fun x => replace x h.1 h.2.1 h.2.2⟩ else none
  | .swap,ok,.swap i a b =>
    if h : f.object? i = some (.atom .original) ∧ f.number? a = some (.ref .first) ∧ f.number? b = some (.ref .second) then
      some ⟨ok,if ok then f.set! i (obj .updated) else f,m,fun x => swap x h.1 h.2.1 h.2.2⟩ else none
  | .swapRemove,true,.swap i a b =>
    if h : f.object? i = some (.atom .original) ∧ f.number? a = some (.ref .first) ∧ f.number? b = some (.ref .last) then
      some ⟨true,f.set! i (obj .swapped),m,fun x => swapLast x h.1 h.2.1 h.2.2⟩ else none
  | .swapRemove,true,.take i j =>
    if h : f.object? i = some (.atom .swapped) then
      some ⟨true,consume form f i j,m,fun x => takeLast x h⟩ else none
  | q,ok,op => structured? (fun x : Input q form ok => values q x.val.toRequest) op f m

end Vive.Core.Reference.Library.WordVector.Edit
