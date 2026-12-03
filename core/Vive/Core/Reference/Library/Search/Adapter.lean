-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Search.Query
import Vive.Core.Reference.Library.Adapter.Reader

/-! Three cases cover the final probe: off the end, a different value,
    or a match. In each case the adapter reader follows the actual
    calls, forwarding the proven kernel result through any wrappers. -/
namespace Vive.Core.Reference.Library.Search
namespace Direct
open Adapter

private inductive Mark where
  | key | cut (side : Side) | candidate
  deriving DecidableEq

private abbrev Frame := Template Mark Unit

private def probe (xs : Words) (key : UInt64) := (xs[lower xs key]?).map (· == key)

private theorem isHit (sorted : Sorted xs) (key : UInt64) :
    (probe xs key == some true) = hit xs key := by
  apply Bool.eq_iff_iff.mpr
  simp [probe,hit,member_iff sorted key]

private structure Sample (status : Option Bool) where
  xs : Words
  key : UInt64
  fit : fits xs
  sorted : Sorted xs
  read : probe xs key = status
  policy : RunPolicy
  memory : Memory

private def env (d : Sample status) : Env Mark Unit where
  scalar
    | .key => d.key
    | .cut side => (side.position d.xs d.key).toUInt64
    | .candidate => d.xs[lower d.xs d.key]!
  object := fun _ => .span d.xs
  policy := d.policy
  memory := fun _ => d.memory

private theorem Sample.found (d : Sample status) :
    (status == some true) = hit d.xs d.key :=
  (congrArg (· == some true) d.read.symm).trans (isHit d.sorted d.key)

private theorem Sample.past (d : Sample none) : d.xs[lower d.xs d.key]? = none := by
  simpa [probe] using d.read

private theorem Sample.inside (d : Sample (some ok)) :
    d.xs[lower d.xs d.key]? = some d.xs[lower d.xs d.key]! ∧ (d.xs[lower d.xs d.key]! == d.key) = ok := by
  have read := d.read
  unfold probe at read
  by_cases bound : lower d.xs d.key < d.xs.size
  · rw [getElem?_pos d.xs _ bound] at read ⊢
    rw [getElem!_pos d.xs _ bound]
    exact ⟨rfl, Option.some.inj read⟩
  · simp [getElem?_neg d.xs (lower d.xs d.key) bound] at read

private abbrev bound (side : Side) : Symbol Mark Unit := .word (.ref (.cut side))
private abbrev key : Symbol Mark Unit := .word (.ref .key)
private abbrev span : Symbol Mark Unit := .object ()

private def kernelArgs (side : Side) : Frame := #[span,key,.word (.lit side.limit),.vacant]
private def kernelOut (side : Side) : Frame := #[span,key,.word (.lit side.limit),bound side]

private def summary (k : Kernel q) (side : Side) :
    Summary (env (status := status)) p (entry env q (kernelArgs side)) m :=
  ⟨true,kernelOut side,m,⟨8*64+9,0⟩,false,
    fun d => k.executes d.xs d.key side d.fit d.sorted (Nat.le_of_lt d.fit),
    by intro h; contradiction⟩

private def worker? [DecidableEq Instr] (status : Option Bool) (p : Checked) :
    Summarize (env (status := status)) p := fun q s _ => do
  let k ← kernel? q
  if lower : s = kernelArgs .lower then return lower ▸ summary k.down .lower
  if upper : s = kernelArgs .upper then return upper ▸ summary k.down .upper
  none

private theorem cuts (d : Sample status) :
    ((lower d.xs d.key).toUInt64 == (upper d.xs d.key).toUInt64) = !(status == some true) := by
  rw [d.found]
  have le := ordered d.sorted d.key
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, ← UInt64.toNat_inj, lower, upper, position_fits d.fit, hit, Bool.not_eq_true',
    decide_eq_false_iff_not]
  unfold lower upper at le
  omega

private def compare? (status : Option Bool) (f : IR.Cmp) (a b : Number Mark) :
    Option (Comparison (env (status := status)) f a b) :=
  match f,a,b with
  | .eq, .ref (.cut .lower), .ref (.cut .upper) => some ⟨!(status == some true), cuts⟩
  | .eq, .ref .candidate, .ref .key =>
    match status with
    | none => none
    | some ok => some ⟨ok,fun d => d.inside.2⟩
  | _,_,_ => none

private def load (status : Option Bool) {s : Frame} (base : s.object? src = some ())
    (idx : s.number? i = some (.ref (.cut .lower))) : Adapter.Effect (env (status := status)) (.load dst src i) s m :=
  match status with
  | none => ⟨false,s,m,fun d => by
      have words : readWords ((env d).slots s) src = .ok d.xs := by
        simp only [readWords,Env.held _ base,bind,Except.bind]; rfl
      have index : readArg ((env d).slots s) i = .ok (lower d.xs d.key).toUInt64 := Env.arg _ idx
      have pos := position_fits d.fit .lower d.key
      change (lower d.xs d.key).toUInt64.toNat = _ at pos
      simp [runOp,words,index,pos,d.past,bind,Except.bind,pure,Except.pure]⟩
  | some _ => ⟨true,s.set! dst (.word (.ref .candidate)),m,fun d => by
      have words : readWords ((env d).slots s) src = .ok d.xs := by
        simp only [readWords,Env.held _ base,bind,Except.bind]; rfl
      have index : readArg ((env d).slots s) i = .ok (lower d.xs d.key).toUInt64 := Env.arg _ idx
      have pos := position_fits d.fit .lower d.key
      change (lower d.xs d.key).toUInt64.toNat = _ at pos
      simp only [runOp,words,index,pos,bind,Except.bind,pure,Except.pure,Env.put,d.inside.1]; rfl⟩

private def reader [DecidableEq Instr] (p : Checked) (status : Option Bool) : Reader (env (status := status)) p where
  worker := worker? status p
  compare := compare? status
  primitive op s _ := match op with
    | .load _ src i =>
      if a : s.object? src = some () ∧ s.number? i = some (.ref (.cut .lower)) then
        some (load status a.1 a.2)
      else none
    | _ => none

private def args (q : Query) : Frame := #[span,key] ++ Array.replicate q.fields .vacant

private def output (q : Query) (found : Bool) : Frame :=
  #[span,key] ++ match q with
    | .bound side => #[bound side]
    | .binary => #[bound .lower]
    | .find => #[.word (.lit (if found then 0 else 1)),bound .lower]
    | .bounds => #[.word (.lit (if found then 1 else 0)),bound .lower,bound .upper]

private theorem concreteArgs (d : Sample status) : (env d).slots (args q) = q.args d.xs d.key := by
  simp [args,Query.args,Env.slots,Env.value,span,key,env,Env.number]

private theorem concreteOut (d : Sample status) :
    (env d).slots (output q (status == some true)) = q.out d.xs d.key := by
  rw [d.found]
  cases q <;> first | rfl | (rename_i side; cases side <;> rfl)

private abbrev Admitted (p : Checked) (proc : CheckedProc) (q : Query) (status : Option Bool) :=
  CheckedReturn (env (status := status)) p proc (args q) (output q (status == some true))
    (q.exit (status == some true)) false 0 0

private def validate [DecidableEq Instr] (p : Checked) (proc : CheckedProc) (q : Query) (status : Option Bool) :
    Option (Admitted p proc q status) :=
  (reader p status).check proc (args q) (output q (status == some true)) (q.exit (status == some true))

private theorem Admitted.result (cert : Admitted p proc q status) (d : Sample status) (enough : cert.cost.fixed ≤ n) :
    Returns p d.policy n (Machine.frame proc (q.args d.xs d.key)) d.memory
      (q.exit (hit d.xs d.key)) (q.out d.xs d.key) d.memory := by
  have h := (cert.executes d).extend enough
  rw [entry,concreteArgs,concreteOut,d.found] at h
  exact h

/-- Prove the full postcondition on every sorted span by checking the
    adapters symbolically in the three exhaustive probe cases. -/
def certify? [DecidableEq Instr] (p : Checked) (proc : CheckedProc) (q : Query) : Option (Direct p proc q) := do
  let signature ← if h : q.signature proc then some (PLift.up h) else none
  let atEnd ← validate p proc q none
  let different ← validate p proc q (some false)
  let matched ← validate p proc q (some true)
  return ⟨signature.down,max atEnd.cost.fixed (max different.cost.fixed matched.cost.fixed), by
    intro xs fit sorted key policy m
    cases h : probe xs key with
    | none => exact atEnd.result ⟨xs,key,fit,sorted,h,policy,m⟩ (by omega)
    | some ok =>
      cases ok with
      | false => exact different.result ⟨xs,key,fit,sorted,h,policy,m⟩ (by omega)
      | true => exact matched.result ⟨xs,key,fit,sorted,h,policy,m⟩ (by omega)⟩

end Direct

/-- Identify a search by its verified effect independently of source or worker names. -/
def direct? [DecidableEq Instr] (p : Checked) (proc : CheckedProc) : Option (Σ q, Direct p proc q) := do
  for q in [Query.bound .lower,.bound .upper,.binary,.find,.bounds] do
    if let some d := Direct.certify? p proc q then return ⟨q,d⟩
  none

end Vive.Core.Reference.Library.Search
