-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Bytes.Order.Compare
import Vive.Core.Reference.Library.Adapter.Reader

/-! Check the public wrappers. Unequal lengths, equal-length mismatches
    and equal contents partition all possible inputs. -/
namespace Vive.Core.Reference.Library.Bytes.Order
open Adapter
open PrefixWorker (args outputs)

inductive Query where | equal | compare
  deriving Repr, DecidableEq

def Query.answer (q : Query) (p : Pair) : UInt64 := match q with | .compare => p.order | .equal => p.equal

structure Read (k : Checked) (proc : CheckedProc) (q : Query) where
  signature : proc.decl.args.map (fun s => (s.ty,s.live)) = [(.bytes,true),(.bytes,true),(.word,false)]
  cost : Cost
  runs : ∀ (p : Pair), p.Sized → ∀ policy,
    Returns k policy (cost.bound p.common) (Machine.frame proc (args p)) p.memory true (outputs p (q.answer p)) p.memory

namespace Read
private inductive Status where | lengths | mismatch | equal
  deriving DecidableEq
private inductive Side where | left | right
  deriving DecidableEq
private inductive Mark where | length (side : Side) | relation
  deriving DecidableEq

private def side (p : Pair) : Side → ByteView | .left => p.left | .right => p.right
private abbrev Frame := Template Mark Side
private def inputs : Frame := #[.object .left,.object .right,.vacant]
private def result (v : Number Mark) : Frame := #[.object .left,.object .right,.word v]

private structure Sample (s : Status) where
  pair : Pair
  fits : pair.Sized
  sameSize : (pair.left.length == pair.right.length) = (s != .lengths)
  identical : (pair.order == 1) = (s == .equal)
  policy : RunPolicy

private def env (d : Sample status) : Env Mark Side where
  scalar
    | .length h => (side d.pair h).length.toUInt64
    | .relation => d.pair.order
  object v := .byteView (side d.pair v)
  policy := d.policy
  memory _ := d.pair.memory
  units := d.pair.common

private theorem same (d : Sample status) :
    IR.Cmp.eq.eval d.pair.left.length.toUInt64 d.pair.right.length.toUInt64 = (status != .lengths) := by
  rw [← d.sameSize]
  apply Bool.eq_iff_iff.mpr
  simp [IR.Cmp.eval,← UInt64.toNat_inj,UInt64.toNat_ofNat_of_lt' d.fits.1,UInt64.toNat_ofNat_of_lt' d.fits.2]

private def summary (d : Compare.Certificate k proc) :
    Summary (env (status := status)) k (entry env proc inputs) m :=
  ⟨true,result (.ref .relation),m,⟨16,6⟩,false,fun x => by
    change Returns _ _ (16+6*x.pair.common) _ _ _ _ _
    rw [Nat.add_comm 16]
    exact d.compares x.pair x.fits,by intro h; contradiction⟩

private def worker? [DecidableEq Instr] (status : Status) (p : Checked) :
    Summarize (env (status := status)) p := fun proc s _ => do
  if h : s = inputs then return h ▸ summary (← Compare.certify? p proc)
  none

private def reader [DecidableEq Instr] (status : Status) (k : Checked) : Reader (env (status := status)) k where
  worker := worker? status k
  compare f a b := match f,a,b with
    | .eq,.ref (.length .left),.ref (.length .right) => some ⟨_,same⟩
    | .eq,.ref .relation,.lit v =>
      if h : v = 1 then some ⟨status == .equal,fun d => by subst v; exact d.identical⟩ else none
    | _,_,_ => none
  primitive op s m := match op with
    | .len dst src => do
      let ⟨v,h⟩ ← Reader.object s src
      return ⟨true,s.set! dst (.word (.ref (.length v))),m,fun x => by
        have size : readLength ((env x).slots s) src = .ok (side x.pair v).length := by
          simp only [readLength,Env.held _ h,bind,Except.bind]; rfl
        simp only [runOp,size,Env.put,bind,Except.bind,pure,Except.pure]; rfl⟩
    | _ => none

private def out (q : Query) (status : Status) := result <| match q with
  | .equal => .lit (if status == .equal then 1 else 0)
  | .compare => .ref .relation

private theorem concrete (d : Sample status) :
    (env d).slots (out q status) = outputs d.pair (q.answer d.pair) := by
  cases q with
  | compare => rfl
  | equal =>
    unfold out
    simp only [← d.identical,beq_iff_eq]
    rfl

private abbrev Admitted (k : Checked) (proc : CheckedProc) (q : Query) (status : Status) :=
  CheckedReturn (env (status := status)) k proc inputs (out q status) true false 0 0

private def validate [DecidableEq Instr] (k : Checked) (proc : CheckedProc) (q : Query) (status : Status) :
    Option (Admitted k proc q status) := (reader status k).check proc inputs (out q status) true

private theorem Admitted.ok (a : Admitted k proc q status) (d : Sample status) (bound : a.cost.bound d.pair.common ≤ fuel) :
    Returns k d.policy fuel (Machine.frame proc (args d.pair)) d.pair.memory true (outputs d.pair (q.answer d.pair)) d.pair.memory := by
  have ran := (a.executes d).extend bound
  rw [concrete] at ran
  exact ran

def certify? [DecidableEq Instr] (k : Checked) (proc : CheckedProc) (q : Query) : Option (Read k proc q) := do
  let signature ← if h : proc.decl.args.map (fun s => (s.ty,s.live)) = [(.bytes,true),(.bytes,true),(.word,false)] then
    some (PLift.up h) else none
  let different ← validate k proc q .lengths
  let mismatched ← validate k proc q .mismatch
  let equal ← validate k proc q .equal
  let cost := different.cost.join (mismatched.cost.join equal.cost)
  return ⟨signature.down,cost,by
    intro p sized policy
    by_cases same : p.order = 1
    · have len := (p.equal_iff.mp same).1
      exact equal.ok ⟨p,sized,by simp [len],by simp [same],policy⟩
        (Nat.le_trans (Cost.right ..) (Cost.right ..))
    have unequal : (p.order == 1) = false := Bool.eq_false_iff.mpr (fun h => same (eq_of_beq h))
    by_cases len : p.left.length = p.right.length
    · exact mismatched.ok ⟨p,sized,by simp [len],unequal,policy⟩
        (Nat.le_trans (Cost.left ..) (Cost.right ..))
    · have differentLen : (p.left.length == p.right.length) = false := Bool.eq_false_iff.mpr (fun h => len (eq_of_beq h))
      exact different.ok ⟨p,sized,differentLen,unequal,policy⟩ (Cost.left ..)⟩

end Read
end Vive.Core.Reference.Library.Bytes.Order
