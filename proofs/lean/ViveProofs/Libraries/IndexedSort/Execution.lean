-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.SlotTransfer
import ViveProofs.Libraries.IndexedSort.Target

namespace ViveProofs.Libraries.IndexedSort

open Vive.Core Reference Library

abbrev Bank := Nat → Option Value

def Bank.set (s : Bank) (i : Nat) (val : Option Value) : Bank := fun j => if i = j then val else s j

abbrev Bank.put (s : Bank) (i : Nat) (val : UInt64) := s.set i (word val)

abbrev reg (i : Nat) := word i.toUInt64

def packed (n : Nat) (s : Bank) := ((List.range n).map s).toArray

def At (p : Checked) (pol : RunPolicy) (q : CheckedProc) (n pc : Nat) (m : Memory) (s : Bank) (P : Post) :=
  Produces p pol ⟨q,pc,packed n s⟩ m P

variable {s : Bank} {P Q : Post}

theorem At.advance (site : q.code[pc]? = some (.step op yes no))
    (effect : runOp pol (packed n s) m op = .ok ⟨ok,packed n t,after⟩)
    (next : At p pol q n (if ok then yes else no) after t P) : At p pol q n pc m s P := by
  obtain ⟨fuel,b,fields,final_,run_,post⟩ := next
  exact ⟨fuel+1,b,fields,final_,run_.before (step site effect),post⟩

theorem At.write (site : q.code[pc]? = some (.step op yes no)) (i : Nat) (v : UInt64)
    (effect : runOp pol (packed n s) m op = .ok ⟨true,packed n (s.put i v),m⟩)
    (next : At p pol q n yes m (s.put i v) P) : At p pol q n pc m s P := advance site effect next

theorem At.clear (site : q.code[pc]? = some (.step op yes no)) (i : Nat)
    (effect : runOp pol (packed n s) m op = .ok ⟨true,packed n (s.set i none),m⟩)
    (next : At p pol q n yes m (s.set i none) P) : At p pol q n pc m s P := advance site effect next

theorem At.jump (site : q.code[pc]? = some (.jump dst)) (next : At p pol q n dst m s P) :
    At p pol q n pc m s P := by
  obtain ⟨fuel,b,fields,final_,run_,post⟩ := next
  exact ⟨fuel+1,b,fields,final_,run_.before (Library.jump site),post⟩

theorem At.finish (site : q.code[pc]? = some (.ret ok)) (fields : Slots)
    (out : Prefix fields (packed n s)) (done : P ok fields m) : At p pol q n pc m s P :=
  ⟨1,ok,fields,m,⟨packed n s,ret site,out⟩,done⟩

theorem At.branch (site : q.code[pc]? = some (.step op yes no)) (test : Prop) [Decidable test]
    (effect : runOp pol (packed n s) m op = .ok ⟨decide test,packed n s,m⟩)
    (pass : test → At p pol q n yes m s P) (fail : ¬test → At p pol q n no m s P) : At p pol q n pc m s P := by
  refine advance site effect ?_
  by_cases h : test <;> simp only [h,decide_true,decide_false,Bool.false_eq_true,↓reduceIte]
  · exact pass h
  · exact fail h

theorem At.lt (site : q.code[pc]? = some (.step (.cmp .lt x y) yes no))
    (bound : i < UInt64.size) (lim : j < UInt64.size)
    (left : readArg (packed n s) x = .ok i.toUInt64) (right : readArg (packed n s) y = .ok j.toUInt64)
    (pass : i < j → At p pol q n yes m s P) (fail : ¬i < j → At p pol q n no m s P) :
    At p pol q n pc m s P := by
  apply branch site (i < j) _ pass fail
  simp [runOp,left,right,bind,pure,Except.bind,Except.pure,Library.cmp_lt bound lim]

/-- The returned fields cover every argument and restore the caller's frame. -/
structure Restoration (before : Slots) (args : List Nat) (fields after : Slots) : Prop where
  covered : args.length ≤ fields.size
  resumed : restoreArgs before args fields = after

theorem At.call (target : Target p) (site : q.code[pc]? = some (.step (.call target.name [] args []) yes no))
    (edit : Bank → Bank) (ran : Returns p pol cost (Machine.frame target.proc values) m ok fields after)
    (passed : gatherArgs (packed n s) args = values)
    (reply : Restoration (packed n s) args fields (packed n (edit s)))
    (rest : At p pol q n (if ok then yes else no) after (edit s) P) : At p pol q n pc m s P := by
  obtain ⟨fuel,good,out,final_,next,post⟩ := rest
  exact ⟨_,good,out,final_,target.call site passed ran reply.covered reply.resumed next,post⟩

theorem At.rebase {patch : Bank → Bank} (next : ∀ t, At p pol q n pc m (patch t) P)
    (saved : packed n (patch s) = packed n s) : At p pol q n pc m s P := by
  have h := next s
  unfold At at h
  rw [saved] at h
  exact h

theorem At.weaken (h : At p pol q n pc m s P) (next : ∀ b xs t, P b xs t → Q b xs t) :
    At p pol q n pc m s Q := Produces.weaken h next

theorem shifted {j : Nat} (fit : j < UInt64.size) (k : UInt64) (low : k.toNat < 64) :
    (j.toUInt64 >>> k) = (j / 2^k.toNat).toUInt64 := by
  apply UInt64.toNat_inj.mp
  have bound := Nat.lt_of_le_of_lt (Nat.div_le_self j (2^k.toNat)) fit
  simp [UInt64.toNat_shiftRight,Nat.shiftRight_eq_div_pow,UInt64.toNat_ofNat_of_lt' fit,
    UInt64.toNat_ofNat_of_lt' bound,Nat.mod_eq_of_lt low]

theorem double (j : Nat) : (j.toUInt64 <<< 1) = (2*j).toUInt64 := by
  apply UInt64.toNat_inj.mp
  simp [UInt64.toNat_shiftLeft,Nat.shiftLeft_eq,UInt64.toNat_ofNat',Nat.mul_comm]

theorem add (x y : Nat) : x.toUInt64 + y.toUInt64 = (x+y).toUInt64 := by simp

theorem At.test (site : q.code[pc]? = some (.step op yes no)) (ok : Bool)
    (effect : runOp pol (packed n s) m op = .ok ⟨ok,packed n s,m⟩)
    (next : At p pol q n (if ok then yes else no) m s P) : At p pol q n pc m s P :=
  advance site effect next

theorem At.eq (site : q.code[pc]? = some (.step (.cmp .eq x (.lit k)) yes no)) (r : UInt64)
    (read : readArg (packed n s) x = .ok r)
    (pass : r = k → At p pol q n yes m s P) (fail : r ≠ k → At p pol q n no m s P) :
    At p pol q n pc m s P := by
  apply branch site (r = k) _ pass fail
  simp [runOp,read,bind,pure,Except.bind,Except.pure,IR.Cmp.eval,show readArg (packed n s) (.lit k) = .ok k from rfl]
  exact Bool.eq_iff_iff.mpr (by simp)

theorem At.zero (site : q.code[pc]? = some (.step (.cmp .eq x (.lit 0)) yes no)) (r : UInt64)
    (read : readArg (packed n s) x = .ok r)
    (pass : r = 0 → At p pol q n yes m s P) (fail : r ≠ 0 → At p pol q n no m s P) :
    At p pol q n pc m s P :=
  At.eq site r read pass fail

theorem inc (x : Nat) : x.toUInt64 + 1 = (x+1).toUInt64 := add x 1

def Bank.empty : Bank := fun _ => none

theorem Produces.start (body : Body q code locals) (run_ : At p pol q n 0 m s P)
    (init : args ++ Array.replicate locals none = packed n s) :
    Produces p pol (Machine.frame q args) m P := by
  simp only [Machine.frame,entry_vacant_locals body.vacant,init]
  exact run_

@[simp] theorem packed_get (s : Bank) (h : i < n) : (packed n s)[i]? = some (s i) := by
  simp [packed,List.getElem?_map,h]

@[simp] theorem packed_size (s : Bank) (n : Nat) : (packed n s).size = n := by simp [packed]

@[simp] theorem packed_index (s : Bank) (bound : i < (packed n s).size) : (packed n s)[i] = s i := by
  simp [packed]

theorem packed_at {s : Bank} (room : i < n) : (packed n s)[i]! = s i := by
  simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,room]

theorem packed_set (s : Bank) (i : Nat) (v) : (packed n s).set! i v = packed n (s.set i v) := by
  rw [Array.set!_eq_setIfInBounds]
  apply Array.ext
  · simp
  intro j hi hj
  have room : j < n := by simpa using hj
  suffices eq : ((packed n s).setIfInBounds i v)[j]? = (packed n (s.set i v))[j]? by
    simpa only [getElem?_pos ((packed n s).setIfInBounds i v) j hi,getElem?_pos (packed n (s.set i v)) j hj,
      Option.some.injEq] using eq
  rw [packed_get _ room]
  by_cases same : i = j
  · subst j; simp [Bank.set,room]
  · simp [Bank.set,room,same]

/-- A caller bank after a call is determined by the returned actuals
    and the values at all positions omitted from the argument list. -/
theorem restore_bank {s t : Bank} {args : List Nat}
    (returned : gatherArgs (packed n t) args = fields)
    (other : ∀ i, i ∉ args → s i = t i) :
    Restoration (packed n s) args fields (packed n t) := by
  refine ⟨by simp only [←returned,gatherArgs_size,Nat.le_refl],?_⟩
  rw [←returned]
  apply Range.restore_gathered (by simp)
  intro i inside away
  have bound : i < n := by simpa using inside
  rw [packed_get _ bound,packed_get _ bound,other i away]

theorem restore_keep {args : List Nat} (passed : gatherArgs (packed n s) args = fields) :
    Restoration (packed n s) args fields (packed n s) :=
  restore_bank passed fun _ _ => rfl

theorem Bank.set_away {args : List Nat} (member : i ∈ args) (absent : j ∉ args) :
    s.set i v j = s j :=
  if_neg (fun (same : i = j) => absent (same ▸ member))

theorem restore_set {args : List Nat}
    (received : gatherArgs (packed n (s.set j v)) args = fields)
    (member : j ∈ args := by simp) :
    Restoration (packed n s) args fields (packed n (s.set j v)) :=
  restore_bank received fun i absent => by
    simp only [Bank.set_away member absent]

theorem restore_three {out : Slots} {args : List Nat} {i j k n : Nat} {s : Bank} {a b c : Option Value}
    (received : gatherArgs (packed n (((Bank.set s i a).set j b).set k c)) args = out)
    (fst : i ∈ args := by simp) (snd : j ∈ args := by simp) (thd : k ∈ args := by simp) :
    Restoration (packed n s) args out (packed n (((Bank.set s i a).set j b).set k c)) :=
  restore_bank received fun t absent => by
    simp only [Bank.set_away fst absent,Bank.set_away snd absent,Bank.set_away thd absent]

theorem restore_pair {s : Bank} {args : List Nat}
    (received : gatherArgs (packed n ((s.set i first).set j second)) args = fields)
    (a : i ∈ args := by simp) (b : j ∈ args := by simp) :
    Restoration (packed n s) args fields (packed n ((s.set i first).set j second)) :=
  restore_bank received fun k absent => by
    simp only [Bank.set_away a absent,Bank.set_away b absent]

theorem At.selectEq (site : q.code[pc]? = some (.step (.select .eq dst x (.lit k) a b) next no))
    (r yesValue noValue : UInt64) (read : readArg (packed n s) x = .ok r)
    (takeYes : readArg (packed n s) a = .ok yesValue) (takeNo : readArg (packed n s) b = .ok noValue)
    (pass : r = k → At p pol q n next m (s.put dst yesValue) P)
    (fail : r ≠ k → At p pol q n next m (s.put dst noValue) P) : At p pol q n pc m s P := by
  by_cases h : r = k
  · refine write site dst yesValue ?_ (pass h)
    simp [runOp,IR.Cmp.eval,read,h,takeYes,packed_set,bind,pure,Except.bind,Except.pure,-Array.set!_eq_setIfInBounds,
      show readArg (packed n s) (.lit k) = .ok k from rfl]
  · refine write site dst noValue ?_ (fail h)
    simp [runOp,IR.Cmp.eval,read,h,takeNo,packed_set,bind,pure,Except.bind,Except.pure,-Array.set!_eq_setIfInBounds,
      show readArg (packed n s) (.lit k) = .ok k from rfl]

theorem At.drop (site : q.code[pc]? = some (.step (.drop i) yes no)) (r : UInt64)
    (value : liveAt (packed n s) i = .ok (.word r))
    (next : At p pol q n yes m (s.set i none) P) : At p pol q n pc m s P := by
  apply clear site i _ next
  simp [runOp,value,packed_set,-Array.set!_eq_setIfInBounds,release,bind,Except.bind,pure,Except.pure]

theorem At.set (site : q.code[pc]? = some (.step (.set dst arg) yes no))
    (v : UInt64) (read : readArg (packed n s) arg = .ok v)
    (next : At p pol q n yes m (s.put dst v) P) : At p pol q n pc m s P := by
  refine write site dst v ?_ next
  simp [runOp,read,bind,pure,Except.bind,Except.pure,packed_set,-Array.set!_eq_setIfInBounds]

theorem At.bin (site : q.code[pc]? = some (.step (.bin fn dst a b) yes no)) (result : x = y)
    (read : (do return fn.eval (← readArg (packed n s) a) (← readArg (packed n s) b)) = .ok x)
    (next : At p pol q n yes m (s.put dst y) P) : At p pol q n pc m s P := by
  obtain ⟨_,left,more⟩ := Result.bind_ok read
  obtain ⟨_,right,value⟩ := Result.bind_ok more
  cases value
  refine write site dst y ?_ next
  simp [runOp,left,right,result,bind,pure,Except.bind,Except.pure,packed_set,-Array.set!_eq_setIfInBounds]

theorem At.compute (site : q.code[pc]? = some (.step op yes no)) (i : Nat) (calc_ : x = y)
    (effect : runOp pol (packed n s) m op = .ok ⟨true,packed n (s.put i x),m⟩)
    (next : At p pol q n yes m (s.put i y) P) : At p pol q n pc m s P := by
  subst y
  exact write site i x effect next

theorem half (fit : j < UInt64.size) : j.toUInt64 >>> 1 = (j/2).toUInt64 := shifted fit 1 (by decide)

theorem dec (j : Nat) : (j+1).toUInt64 - 1 = j.toUInt64 := by simp

def ref (x : Value) : Option Value := some (.reference x)

def pair (x y : Value) (r : UInt64) : Slots := #[ref x,ref y,word r]

theorem At.borrow (site : q.code[pc]? = some (.step (.borrow i from_ path) yes no)) (x : Value)
    (op : runOp pol (packed n s) m (.borrow i from_ path) = .ok ⟨true,packed n (s.set i (ref x)),m⟩)
    (next : At p pol q n yes m (s.set i (ref x)) P) : At p pol q n pc m s P := advance site op next

theorem At.endLoans (site : q.code[pc]? = some (.step (.endLoans [i,j]) yes no))
    (op : runOp pol (packed n s) m (.endLoans [i,j]) = .ok ⟨true,packed n ((s.set i none).set j none),m⟩)
    (next : At p pol q n yes m ((s.set i none).set j none) P) : At p pol q n pc m s P := advance site op next

end ViveProofs.Libraries.IndexedSort
