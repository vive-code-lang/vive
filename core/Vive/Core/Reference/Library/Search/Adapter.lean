-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Search.Query
import Vive.Core.Reference.Library.Adapter.Partition
import Vive.Core.Reference.Library.Adapter.Structure

/-! Three cases cover the final probe: off the end, a different value,
    or a match. In each case the adapter reader follows the actual
    calls, forwarding the proven kernel result through any wrappers. -/
namespace Vive.Core.Reference.Library.Search
open Adapter

def Query.symbols (q : Query) (fields : List (Number W)) : Structured W V :=
  if q.packed then #[.object (.tuple (fields.map .word))] else (fields.map .word).toArray

namespace Direct

private inductive Mark where
  | key | cut (side : Side) | candidate
  deriving DecidableEq

private abbrev Frame := Structured Mark Unit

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

private def values (d : Sample status) : Env Mark Unit where
  scalar
    | .key => d.key
    | .cut side => (side.position d.xs d.key).toUInt64
    | .candidate => d.xs[lower d.xs d.key]!
  object := fun _ => .span d.xs
  policy := d.policy
  memory := fun _ => d.memory

private abbrev env (d : Sample status) := (values d).structured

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

private abbrev bound (side : Side) : Symbol Mark (Payload Mark Unit) := .word (.ref (.cut side))
private abbrev key : Symbol Mark (Payload Mark Unit) := .word (.ref .key)
private abbrev span : Symbol Mark (Payload Mark Unit) := .object (.atom ())

private theorem cuts (d : Sample status) :
    ((lower d.xs d.key).toUInt64 == (upper d.xs d.key).toUInt64) = !(status == some true) := by
  rw [d.found]
  have le := ordered d.sorted d.key
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, ← UInt64.toNat_inj, lower, upper, position_fits d.fit, hit, Bool.not_eq_true',
    decide_eq_false_iff_not]
  unfold lower upper at le
  omega

/-- On a miss either cut computes the same insertion position. -/
private def cutSide (found : Bool) (side : Side) := if found then side else .lower

private theorem cut_eq (d : Sample status) (side : Side) :
    ((cutSide (status == some true) side).position d.xs d.key).toUInt64 =
      (side.position d.xs d.key).toUInt64 := by
  unfold cutSide
  split
  · rfl
  · cases side
    · rfl
    · have equal := cuts d
      simp [‹¬ (status == some true)›] at equal
      exact equal

private def kernelArgs (side : Side) : Frame := #[span,key,.word (.lit side.limit),.vacant]
private def kernelOut (found : Bool) (side : Side) : Frame :=
  #[span,key,.word (.lit side.limit),bound (cutSide found side)]

private def summary (k : Kernel q) (side : Side) :
    Summary (env (status := status)) p (entry env q (kernelArgs side)) m :=
  ⟨true,kernelOut (status == some true) side,m,⟨8*64+9,0⟩,false,fun d => by
      have eq : (env d).slots (kernelOut (status == some true) side) = result d.xs d.key side := by
        unfold result; rw [← cut_eq d side]; rfl
      dsimp only
      rw [eq]
      exact k.executes d.xs d.key side d.fit d.sorted (Nat.le_of_lt d.fit),
    by intro h; contradiction⟩

private def worker? [DecidableEq Instr] (status : Option Bool) (p : Checked) :
    Summarize (env (status := status)) p := fun q s _ => do
  let k ← kernel? q
  if lower : s = kernelArgs .lower then return lower ▸ summary k.down .lower
  if upper : s = kernelArgs .upper then return upper ▸ summary k.down .upper
  none

private def compare? (status : Option Bool) (f : IR.Cmp) (a b : Number Mark) :
    Option (Comparison (env (status := status)) f a b) :=
  match f,a,b with
  | .eq, .ref (.cut .lower), .ref (.cut .upper) => some ⟨!(status == some true), cuts⟩
  | .eq, .ref .candidate, .ref .key =>
    match status with
    | none => none
    | some ok => some ⟨ok,fun d => d.inside.2⟩
  | _,_,_ => none

private def load (status : Option Bool) {s : Frame} (base : s.object? src = some (.atom ()))
    (idx : s.number? i = some (.ref (.cut .lower))) : Adapter.Effect (env (status := status)) (.load dst src i) s m :=
  ⟨status.isSome,if status.isSome then s.set! dst (.word (.ref .candidate)) else s,m,fun d => by
    have words : readWords ((env d).slots s) src = .ok d.xs := by
      simp only [readWords,Env.held _ base,bind,Except.bind]; rfl
    have index : readArg ((env d).slots s) i = .ok (lower d.xs d.key).toUInt64 := Env.arg _ idx
    have pos := position_fits d.fit .lower d.key
    change (lower d.xs d.key).toUInt64.toNat = _ at pos
    simp only [runOp,words,index,pos,bind,Except.bind,pure,Except.pure]
    cases status
    · rw [d.past]; rfl
    · simp only [d.inside.1,Option.isSome_some,↓reduceIte,Env.put]; rfl⟩

private def reader [DecidableEq Instr] (p : Checked) (status : Option Bool) : Reader (env (status := status)) p where
  worker := worker? status p
  compare := compare? status
  primitive op s m := match op with
    | .load _ src i =>
      if a : s.object? src = some (.atom ()) ∧ s.number? i = some (.ref (.cut .lower)) then
        some (load status a.1 a.2)
      else none
    | op => structured? values op s m

private def args (q : Query) : Frame := #[span,key] ++ Array.replicate q.fields .vacant

private def output (q : Query) (found : Bool) : Frame :=
  let fields := q.answer Number.lit found (.ref (.cut .lower)) (.ref (.cut (cutSide found .upper)))
  #[span,key] ++ q.symbols fields

private theorem concreteArgs (d : Sample status) : (env d).slots (args q) = q.args d.xs d.key := by
  cases q <;> rfl

private theorem concreteOut (d : Sample status) :
    (env d).slots (output q (status == some true)) = q.out d.xs d.key := by
  unfold Query.out Query.result Query.payload upper
  rw [← cut_eq d .upper,← d.found]
  cases q <;> first | rfl | (rename_i side; cases side <;> rfl)

private def validate [DecidableEq Instr] (p : Checked) (proc : CheckedProc) (q : Query) (status : Option Bool) :
    Option (Plan (fun _ n => ∀ d : Sample status, Returns p d.policy n (Machine.frame proc (q.args d.xs d.key))
      d.memory (q.exit (hit d.xs d.key)) (q.out d.xs d.key) d.memory)) := do
  let found := status == some true
  let cert ← (reader p status).check proc (args q) (output q found) (q.exit found)
  return ⟨cert.cost,fun _ n enough d => by
    have h := (cert.executes d).extend (show cert.cost.fixed ≤ n by unfold Cost.bound at enough; omega)
    unfold found at h
    rw [entry,concreteArgs,concreteOut,d.found] at h
    exact h⟩

def certify? [DecidableEq Instr] (p : Checked) (proc : CheckedProc) (q : Query) : Option (Direct p proc q) := do
  if signature : q.signature proc then
    let plan ← Plan.partition [none,some false,some true] (by rintro (_ | (_ | _)) <;> decide) (validate p proc q)
    return ⟨signature,plan.cost.fixed,fun xs fit sorted key policy m =>
      plan.proves 0 _ (Nat.le_refl _) (probe xs key) ⟨xs,key,fit,sorted,rfl,policy,m⟩⟩
  none

end Direct

/-- Identify a search by its verified effect independently of source or worker names. -/
def direct? [DecidableEq Instr] (p : Checked) (proc : CheckedProc) : Option (Σ q, Direct p proc q) := do
  for q in Query.all do
    if let some d := Direct.certify? p proc q then return ⟨q,d⟩
  none

end Vive.Core.Reference.Library.Search
