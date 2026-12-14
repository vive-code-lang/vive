-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Dense.Insert.Room
import Vive.Core.Reference.Library.Adapter.Tagged
import Vive.Core.Reference.Library.Collection.Dense.Preflight

/-! Offer one item at a boundary or at the end. The status API
    consumes it on success. A tagged caller copies a word instead. -/
namespace Vive.Core.Reference.Library.Collection.Dense.Insert
open Adapter Preflight

structure Offer (copy : Bool) extends Request where
  scalar : copy → ∃ n, item = .word n

def offered (indexed : Bool) (x : Offer w) := ordinary indexed x.toRequest
def replied (indexed : Bool) (x : Offer true) : Call :=
  let d := offered indexed x
  Call.tagged {d with out:=d.out.set! (if indexed then 2 else 1) (some x.item)}

private inductive Mark where | index | length | item deriving DecidableEq
private inductive Role where | src | item | reserved | filled deriving DecidableEq
private abbrev Symbols := Template Mark Role
private def itemSlot (w : Bool) : Symbol Mark Role := if w then .word (.ref .item) else .object .item
private def fields (indexed : Bool) (dst : Role) (x : Symbol Mark Role) : Symbols :=
  if indexed then #[.object dst,.word (.ref .index),x] else #[.object dst,x]
private def inserted (b : Bool) (r : Request) :=
  insertAt r.items (if b then r.index.toNat else r.items.size) r.item

private def values (indexed : Bool) (r : Request) : Env Mark Role where
  scalar
    | .index => r.index
    | .length => r.items.size.toUInt64
    | .item => match r.item with | .word n => n | _ => 0
  object
    | .src => .buffer r.cap r.items
    | .item => r.item
    | .reserved => .buffer (room r).cap r.items
    | .filled => .buffer (room r).cap (inserted indexed r)
  policy := r.policy
  memory i := if i=0 then r.mem else (room r).mem
  units := (ordinary indexed r).units

private def label (r : Offer w) := Label.mk (position r.index.toNat r.items.size) (room r.toRequest).ok
private abbrev Input (w) := Sample (label (w:=w))
private def env (i : Bool) (x : Input w b) := values i x.val.toRequest
private def outside (indexed : Bool) (b : Label) := indexed && b.order==.gt
private def pattern (w indexed : Bool) (b : Label) : Pattern Mark Role :=
  let args := fields indexed .src (itemSlot w)
  if outside indexed b then ⟨args,false,args,0⟩
  else ⟨args,b.ok,if b.ok then fields indexed .filled .vacant else args,1⟩

private theorem seed (x : Offer w) : (values i x.toRequest).value (itemSlot w) = some x.item := by
  cases w
  · rfl
  · obtain ⟨n,h⟩ := x.scalar rfl
    simp only [itemSlot,values,h];rfl

private theorem ownedArgs (x : Offer w) (v : Role) (h : (values i x.toRequest).object v = .buffer cap xs) :
    (values i x.toRequest).slots (fields i v (itemSlot w)) = slots cap xs (if i then some x.index else none) x.item := by
  cases i
  · change #[some ((values false x.toRequest).object v),(values false x.toRequest).value (itemSlot w)] = _
    rw [h,seed]; rfl
  · change #[some ((values true x.toRequest).object v),word x.index,(values true x.toRequest).value (itemSlot w)] = _
    rw [h,seed]; rfl

private theorem meaning (i : Bool) (x : Offer w) :
    (pattern w i (label x)).eval (values i x.toRequest) = offered i x := by
  have cost : (values i x.toRequest).units = (ordinary i x.toRequest).units := rfl
  have args := ownedArgs (i:=i) x .src rfl
  have bad : outside i (label x) = decide (¬ (if i then x.index.toNat else x.items.size) ≤ x.items.size) := by
    cases i <;> apply Bool.eq_iff_iff.mpr <;> simp [outside,label,beq_iff_eq,past]
  by_cases fit : (if i then x.index.toNat else x.items.size) ≤ x.items.size
  · simp only [pattern,bad,fit,not_true_eq_false,decide_false,Bool.false_eq_true,↓reduceIte,offered,cost,ordinary,Pattern.eval,args]
    by_cases ok : (room x.toRequest).ok
    · simp only [label,ok,↓reduceIte]; cases i <;> rfl
    · simp only [label,ok,Bool.false_eq_true,↓reduceIte,args];rfl
  · simp only [pattern,bad,fit,not_false_eq_true,decide_true,Bool.false_eq_true,↓reduceIte,offered,cost,ordinary,Pattern.eval,args]
    rfl

private theorem granted (x : Input w b) : (room x.val.toRequest).ok = b.ok := congrArg Label.ok x.property
private theorem inside (x : Input w b) (fit : b.order ≠ .gt) : x.val.index.toNat ≤ x.val.items.size :=
  Nat.le_of_not_gt (fun h => fit ((congrArg Label.order x.property).symm.trans (past.mpr h)))

private def need (v : Role) : Symbols := #[.object v]
private def allocate (g : RoomWorker p q) :
    Summary (env (w:=w) (b:=b) i) p (entry (env i) q (need .src)) 0 :=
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
    Summary (env (w:=w) (b:=b) true) p (entry (env true) q (fields true .reserved (itemSlot w))) 1 :=
  ⟨true,fields true .filled .vacant,1,⟨8,4⟩,false,fun x => by
    let r := x.val.toRequest
    have ok : (room r).ok := (granted x).trans yes
    obtain ⟨space,bound⟩ := sufficient r ok
    have idx : r.index.toNat ≤ r.items.size := inside x fit
    let req := {r with cap:=(room r).cap,mem:=(room r).mem,fit:=bound,valid:=Nat.le_of_lt space}
    have run := g.executes (p:=p) req
    simp only [spec,req,↓reduceIte,idx,space,and_self,Call.runs] at run
    change Returns _ _ (8+4*(ordinary true r).units)
      (Machine.frame q ((values true r).slots (fields true .reserved (itemSlot w)))) _ _ _ _
    have args := ownedArgs (i:=true) x.val .reserved rfl
    rw [args]
    have cost : (ordinary true r).units = r.items.size-r.index.toNat := by simp only [ordinary,idx,ok,↓reduceIte]
    rw [cost]
    exact run,by intro z;contradiction⟩

private theorem put (x : Input w b) (yes : b.ok) (f : Symbols)
    (src : f.object? i = some .reserved) (arg : f[j]? = some (itemSlot w)) :
    let e := env false x
    runOp pol (e.slots f) m (.put i j) = .ok ⟨true,e.slots ((f.set! j .vacant).set! i (.object .filled)),m⟩ := by
  let r := x.val.toRequest
  have room_ := (sufficient r ((granted x).trans yes)).1
  have root : liveAt ((env false x).slots f) i = .ok (.buffer (room r).cap r.items) := (env false x).held src
  have item : liveAt ((env false x).slots f) j = .ok r.item := (env false x).live arg (seed (i:=false) x.val)
  dsimp only
  rw [put_at root item,if_pos room_,Env.put,Env.put,←last r.items r.item]
  rfl

private def worker [DecidableEq Instr] (w i : Bool) (p : Checked) (b : Label) :
    Summarize (env (w:=w) (b:=b) i) p := fun q f m => do
  if h : f=need .src ∧ m=0 then
    let g ← RoomWorker.read? p q
    return h.1 ▸ h.2 ▸ allocate g
  if h : f=fields true .reserved (itemSlot w) ∧ m=1 ∧ i=true ∧ b.order≠.gt ∧ b.ok then
    let g ← Insert.read? q
    return (by
      obtain ⟨rfl,rfl,rfl,fit,yes⟩ := h
      exact place (w:=w) g.down fit yes)
  none

private def compose [DecidableEq Instr] (w i : Bool) (p : Checked) (b : Label) :
    Adapter.Reader (env (w:=w) (b:=b) i) p where
  worker := worker w i p b
  primitive op f m := match op with
    | .put dst j =>
      if h : i=false ∧ b.ok ∧ f.object? dst=some .reserved ∧ f[j]?=some (itemSlot w) then
        some ⟨true,(f.set! j .vacant).set! dst (.object .filled),m,fun x => by
          obtain ⟨rfl,ok,src,arg⟩ := h; exact put x ok f src arg⟩
      else none
    | _ => none

private def paths [DecidableEq Instr] (w i : Bool) (p : Checked) :
    Cases (offered (w:=w) i) Label Mark Role p where
  all := all
  covers := covers
  classify := label
  world _ := env i
  pattern := pattern w i
  meaning b x := by rcases x with ⟨r,rfl⟩;exact meaning i r
  reader b := observe (compose w i p b) .src (.ref .index) .length b.order
    (fun x => ⟨x.val.cap,x.val.items,rfl,rfl⟩)
    (by
      intro x
      change position x.val.index.toNat x.val.items.size.toUInt64.toNat = _
      rw [UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt x.val.valid x.val.fit)]
      exact congrArg Label.order x.property)

private def reply (i : Bool) (b : Label) :=
  let t := pattern true i b
  ({t with out:=t.out.set! (if i then 2 else 1) (itemSlot true)} : Pattern Mark Role).tagged

def tagged? [DecidableEq Instr] (i : Bool) (p : Checked) (q : CheckedProc) : Option (Implementation (replied i) p q) :=
  let out : Cases (replied i) Label Mark Role p := {paths true i p with
    pattern := reply i
    meaning b x := by
      rcases x with ⟨r,rfl⟩
      change (reply i (label r)).eval (values i r.toRequest) = replied i r
      simp only [reply,Pattern.taggedEval,replied,←meaning i r]
      simp only [Pattern.eval,Env.put,seed] }
  out.certify? q

def ordinary? [DecidableEq Instr] (i : Bool) (p : Checked) (q : CheckedProc) :
    Option (Implementation (ordinary i) p q) := do
  let d ← (paths false i p).certify? q
  return ⟨d.cost,fun r => d.executes ⟨r,by intro z;contradiction⟩⟩

end Vive.Core.Reference.Library.Collection.Dense.Insert
