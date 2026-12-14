-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Dense.Insert.Room
import Vive.Core.Reference.Library.Adapter.Tagged
import Vive.Core.Reference.Library.Adapter.Structure
import Vive.Core.Reference.Library.Collection.Dense.Preflight
import Vive.Core.Reference.Library.Collection.Delegate

/-! Offer one item at a boundary or at the end. The status API
    consumes it on success. A caller may retain a copy or return
    the rejected item in the failure arm of a sum. -/
namespace Vive.Core.Reference.Library.Collection.Dense.Insert
open Adapter Preflight

structure Offer (words : Bool) extends Request where
  scalar : words → ∃ n, item = .word n

def offer (grow indexed : Bool) := if grow then ordinary indexed else spec indexed
private def offered (g i : Bool) (x : Offer w) := offer g i x.toRequest
def replied (g indexed transfer : Bool) (x : Offer w) : Call :=
  let d := offer g indexed x.toRequest
  let slot := if indexed then 2 else 1
  if transfer then
    let reply := if d.ok then [Value.word 0,.word 0] else [.word 1,x.item]
    {d with args:=d.args.push none,ok:=true,out:=(d.out.set! slot none).push (some (.record reply))}
  else Call.tagged {d with out:=d.out.set! slot (some x.item)}

private inductive Mark where | index | length | capacity | item deriving DecidableEq
private inductive Role where | src | item | reserved | filled deriving DecidableEq
private abbrev Cell := Payload Mark Role
private abbrev Symbols := Structured Mark Role
private def itemValue (w : Bool) : Cell := if w then .word (.ref .item) else .atom .item
private def itemSlot (w : Bool) := (itemValue w).symbol
private def fields (indexed : Bool) (dst : Role) (x : Symbol Mark Cell) : Symbols :=
  if indexed then #[.object (.atom dst),.word (.ref .index),x] else #[.object (.atom dst),x]
private def inserted (b : Bool) (r : Request) :=
  insertAt r.items (if b then r.index.toNat else r.items.size) r.item

private def atoms (g indexed : Bool) (r : Request) : Env Mark Role where
  scalar
    | .index => r.index
    | .length => r.items.size.toUInt64
    | .capacity => r.cap.toUInt64
    | .item => match r.item with | .word n => n | _ => 0
  object
    | .src => .buffer r.cap r.items
    | .item => r.item
    | .reserved => .buffer (room r).cap r.items
    | .filled => .buffer (if g then (room r).cap else r.cap) (inserted indexed r)
  policy := r.policy
  memory i := if i=0 then r.mem else (room r).mem
  units := (offer g indexed r).units

private abbrev values (g i : Bool) (r : Request) := (atoms g i r).structured
private def label (g : Bool) (r : Offer w) := Label.mk (position r.index.toNat r.items.size)
  (if g then (room r.toRequest).ok else decide (r.items.size < r.cap))
private abbrev Input (g w) := Sample (label (w:=w) g)
private def env (g i : Bool) (x : Input g w b) := values g i x.val.toRequest
private def outside (indexed : Bool) (b : Label) := indexed && b.order==.gt
private def pattern (g w indexed : Bool) (b : Label) : Pattern Mark Cell :=
  let args := fields indexed .src (itemSlot w)
  if outside indexed b then ⟨args,false,args,0⟩
  else ⟨args,b.ok,if b.ok then fields indexed .filled .vacant else args,if g then 1 else 0⟩

private theorem payload (x : Offer w) : (itemValue w).value (atoms g i x.toRequest) = x.item := by
  cases w
  · rfl
  · obtain ⟨n,h⟩ := x.scalar rfl
    simp only [itemValue,atoms,Payload.value,Env.number,h];rfl

private theorem seed (x : Offer w) : (values g i x.toRequest).value (itemSlot w) = some x.item := by
  simp only [values,itemSlot,Payload.render,payload]

private theorem ownedArgs (x : Offer w) (v : Role) (h : (values g i x.toRequest).object (.atom v) = .buffer cap xs) :
    (values g i x.toRequest).slots (fields i v (itemSlot w)) = slots cap xs (if i then some x.index else none) x.item := by
  cases i
  · change #[some ((values g false x.toRequest).object (.atom v)),(values g false x.toRequest).value (itemSlot w)] = _
    rw [h,seed]; rfl
  · change #[some ((values g true x.toRequest).object (.atom v)),word x.index,(values g true x.toRequest).value (itemSlot w)] = _
    rw [h,seed]; rfl

private theorem meaning (g i : Bool) (x : Offer w) :
    (pattern g w i (label g x)).eval (values g i x.toRequest) = offer g i x.toRequest := by
  have cost : (values g i x.toRequest).units = (offer g i x.toRequest).units := rfl
  have args := ownedArgs (g:=g) (i:=i) x .src rfl
  have bad : outside i (label g x) = decide (¬ (if i then x.index.toNat else x.items.size) ≤ x.items.size) := by
    cases i <;> apply Bool.eq_iff_iff.mpr <;> simp [outside,label,beq_iff_eq,past]
  cases g
  · by_cases fit : (if i then x.index.toNat else x.items.size) ≤ x.items.size <;>
      by_cases spare : x.items.size < x.cap <;>
      simp only [pattern,bad,fit,spare,not_true_eq_false,not_false_eq_true,decide_true,decide_false,
        true_and,false_and,Bool.false_eq_true,↓reduceIte,cost,offer,spec,Pattern.eval,args]
    all_goals try simp only [label,spare,decide_true,decide_false,Bool.false_eq_true,↓reduceIte,args]
    all_goals cases i <;> rfl
  · by_cases fit : (if i then x.index.toNat else x.items.size) ≤ x.items.size
    · simp only [pattern,bad,fit,not_true_eq_false,decide_false,Bool.false_eq_true,↓reduceIte,cost,offer,ordinary,Pattern.eval,args]
      by_cases ok : (room x.toRequest).ok
      · simp only [label,ok,↓reduceIte]; cases i <;> rfl
      · simp only [label,ok,Bool.false_eq_true,↓reduceIte,args];rfl
    · simp only [pattern,bad,fit,not_false_eq_true,decide_true,Bool.false_eq_true,↓reduceIte,cost,offer,ordinary,Pattern.eval,args]
      rfl

private theorem granted (x : Input true w b) : (room x.val.toRequest).ok = b.ok := congrArg Label.ok x.property
private theorem inside (x : Input true w b) (fit : b.order ≠ .gt) : x.val.index.toNat ≤ x.val.items.size :=
  Nat.le_of_not_gt (fun h => fit ((congrArg Label.order x.property).symm.trans (past.mpr h)))

private def need (v : Role) : Symbols := #[.object (.atom v)]
private def allocate (g : RoomWorker p q) :
    Summary (env (w:=w) (b:=b) true i) p (entry (env true i) q (need .src)) 0 :=
  ⟨b.ok,need (if b.ok then .reserved else .src),1,⟨11,0⟩,false,fun x => by
    let r := x.val.toRequest
    have run := g.executes r
    change Returns _ _ (11+0*_) _ _ _ _ _
    rw [Nat.zero_mul,Nat.add_zero,←granted x]
    by_cases yes : (room x.val.toRequest).ok
    · rw [if_pos yes]
      exact run
    · rw [if_neg yes]
      rw [refusal r yes] at run
      exact run,by intro z;contradiction⟩

private def place (g : Certificate q) (fit : b.order ≠ .gt) (yes : b.ok) :
    Summary (env (w:=w) (b:=b) true true) p (entry (env true true) q (fields true .reserved (itemSlot w))) 1 :=
  ⟨true,fields true .filled .vacant,1,⟨8,4⟩,false,fun x => by
    let r := x.val.toRequest
    have ok : (room r).ok := (granted x).trans yes
    obtain ⟨space,bound⟩ := sufficient r ok
    have idx : r.index.toNat ≤ r.items.size := inside x fit
    let req := {r with cap:=(room r).cap,mem:=(room r).mem,fit:=bound,valid:=Nat.le_of_lt space}
    have run := g.executes (p:=p) req
    simp only [spec,req,↓reduceIte,idx,space,and_self,Call.runs] at run
    change Returns _ _ (8+4*(ordinary true r).units)
      (Machine.frame q ((values true true r).slots (fields true .reserved (itemSlot w)))) _ _ _ _
    have args := ownedArgs (g:=true) (i:=true) x.val .reserved rfl
    rw [args]
    have cost : (ordinary true r).units = r.items.size-r.index.toNat := by simp only [ordinary,idx,ok,↓reduceIte]
    rw [cost]
    exact run,by intro z;contradiction⟩

private theorem put (x : Input true w b) (yes : b.ok) (f : Symbols)
    (src : f.object? i = some (.atom .reserved)) (arg : f[j]? = some (itemSlot w)) :
    let e := env true false x
    runOp pol (e.slots f) m (.put i j) = .ok ⟨true,e.slots ((f.set! j .vacant).set! i (.object (.atom .filled))),m⟩ := by
  let r := x.val.toRequest
  have room_ := (sufficient r ((granted x).trans yes)).1
  have root : liveAt ((env true false x).slots f) i = .ok (.buffer (room r).cap r.items) := (env true false x).held src
  have item : liveAt ((env true false x).slots f) j = .ok r.item := (env true false x).live arg (seed (g:=true) (i:=false) x.val)
  dsimp only
  rw [put_at root item,if_pos room_,Env.put,Env.put,←last r.items r.item]
  rfl

private def worker [DecidableEq Instr] (w i : Bool) (p : Checked) (b : Label) :
    Summarize (env (w:=w) (b:=b) true i) p := fun q f m => do
  if h : f=need .src ∧ m=0 then
    let g ← RoomWorker.read? p q
    return h.1 ▸ h.2 ▸ allocate g
  if h : f=fields true .reserved (itemSlot w) ∧ m=1 ∧ i=true ∧ b.order≠.gt ∧ b.ok then
    let g ← Insert.read? q
    return (by
      obtain ⟨rfl,rfl,rfl,fit,yes⟩ := h
      exact place (w:=w) g.down fit yes)
  none

private def growingReader [DecidableEq Instr] (w i : Bool) (p : Checked) (b : Label) :
    Adapter.Reader (env (w:=w) (b:=b) true i) p where
  worker := worker w i p b
  primitive op f m := match op with
    | .put dst j =>
      if h : i=false ∧ b.ok ∧ f.object? dst=some (.atom .reserved) ∧ f[j]?=some (itemSlot w) then
        some ⟨true,(f.set! j .vacant).set! dst (.object (.atom .filled)),m,fun x => by
          obtain ⟨rfl,ok,src,arg⟩ := h; exact put x ok f src arg⟩
      else none
    | op => structured? (fun x : Input true w b => atoms true i x.val.toRequest) op f m

private def spareCalls [DecidableEq Instr] (w i : Bool) (p : Checked) (b : Label) :
    Adapter.Reader (env (w:=w) (b:=b) false i) p where
  worker := Delegate.service 0 (pattern false w i b) (fun x => x.val.toRequest)
    (fun _ => Nat.le_refl _) (by
      rintro ⟨x,rfl⟩
      exact (meaning false i x).symm) (reserved? i p)
  primitive op f m := match op with
    | .capacity d src =>
      if h : f.object? src = some (.atom .src) then
        some ⟨true,f.set! d (.word (.ref .capacity)),m,fun x => by
          dsimp only
          rw [runOp,Env.put,readBuffer,(env false i x).held h]
          rfl⟩ else none
    | op => structured? (fun x : Input false w b => atoms false i x.val.toRequest) op f m

private def reservedReader [DecidableEq Instr] (w i : Bool) (p : Checked) (b : Label) :
    Adapter.Reader (env (w:=w) (b:=b) false i) p :=
  observe (spareCalls w i p b) (.atom .src) (.ref .capacity) .length (if b.ok then .gt else .eq)
    (fun x => ⟨x.val.cap,x.val.items,rfl,rfl⟩) (by
      intro x
      change position x.val.cap.toUInt64.toNat x.val.items.size.toUInt64.toNat = _
      rw [UInt64.toNat_ofNat_of_lt' x.val.fit,UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt x.val.valid x.val.fit)]
      have ok : decide (x.val.items.size < x.val.cap) = b.ok := congrArg Label.ok x.property
      have valid := x.val.valid
      rw [←ok]
      split
      · exact past.mpr (of_decide_eq_true (by assumption))
      · apply same.mpr
        simp only [decide_eq_true_eq] at *
        omega)

private def selectReader [DecidableEq Instr] (g w i : Bool) (p : Checked) (b : Label) :
    Adapter.Reader (env (w:=w) (b:=b) g i) p :=
  match g with | true => growingReader w i p b | false => reservedReader w i p b

private def paths [DecidableEq Instr] (g w i : Bool) (p : Checked) :
    Cases (offered (w:=w) g i) Label Mark Cell p where
  all := all
  covers := covers
  classify := label g
  world _ := env g i
  pattern := pattern g w i
  meaning b x := by rcases x with ⟨r,rfl⟩;exact meaning g i r
  reader b := observe (selectReader g w i p b) (.atom .src) (.ref .index) .length b.order
    (fun x => ⟨x.val.cap,x.val.items,rfl,rfl⟩)
    (by
      intro x
      change position x.val.index.toNat x.val.items.size.toUInt64.toNat = _
      rw [UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt x.val.valid x.val.fit)]
      exact congrArg Label.order x.property)

private def reply (g w i transfer : Bool) (b : Label) : Pattern Mark Cell :=
  let t := pattern g w i b
  let slot := if i then 2 else 1
  if transfer then
    let zero := Payload.word (.lit 0)
    let item := if t.ok then [zero,zero] else [.word (.lit 1),itemValue w]
    {t with args:=t.args.push .vacant,ok:=true,out:=(t.out.set! slot .vacant).push (.object (.tuple item))}
  else ({t with out:=t.out.set! slot (itemSlot w)} : Pattern Mark Cell).tagged

def tagged? [DecidableEq Instr] (g w i transfer : Bool) (p : Checked) (q : CheckedProc) :
    Option (Implementation (replied (w:=w) g i transfer) p q) :=
  let out : Cases (replied (w:=w) g i transfer) Label Mark Cell p := {paths g w i p with
    pattern := reply g w i transfer
    meaning b x := by
      rcases x with ⟨r,rfl⟩
      change (reply g w i transfer (label g r)).eval (values g i r.toRequest) = replied g i transfer r
      cases transfer
      · simp only [reply,replied,Bool.false_eq_true,↓reduceIte,Pattern.taggedEval,←meaning g i r]
        simp only [Pattern.eval,Env.put,seed]
      · let e := values g i r.toRequest
        have push (f : Symbols) slot : e.slots (f.push slot) = (e.slots f).push (e.value slot) :=
          Array.map_push
        dsimp only [e] at push
        simp only [reply,replied,↓reduceIte,←meaning g i r,Pattern.eval,push,Env.put]
        cases (pattern g w i (label g r)).ok <;> simp only [↓reduceIte,Bool.false_eq_true]
        · rw [←payload (g:=g) (i:=i) r];rfl
        · rfl }
  out.certify? q

def offer? [DecidableEq Instr] (grow indexed : Bool) (p : Checked) (q : CheckedProc) :
    Option (Implementation (offer grow indexed) p q) := do
  let d ← (paths grow false indexed p).certify? q
  return ⟨d.cost,fun r => d.executes ⟨r,by intro z;contradiction⟩⟩

end Vive.Core.Reference.Library.Collection.Dense.Insert
