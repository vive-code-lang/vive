-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordVector.Dedup.Compact.Primitives

/-! Link both selected passes and the final cursor settlement, charging
    the input length for the scan and one unit per compacted word. -/
namespace Vive.Core.Reference.Library.WordVector

namespace Dedup
open Adapter

namespace Compact

private def scanArgs : Frame := #[view,.vacant]
private def position (b : Bool) : Frame := #[view,if b then reg .cut else .vacant]
private def ending : Frame := #[obj .sealed,.vacant]
private def finished : Frame := #[.vacant,obj .finished]

private def scan (c : Scan.Certificate p proc) :
    Summary (env (k := .start b)) p (entry env proc scanArgs) m :=
  ⟨b,position b,m,⟨c.proof.rate,c.proof.rate⟩,false,fun x => by
    have run := c.finds x.val.r
    rw [Nat.mul_succ,Nat.add_comm] at run
    have ok : (find x.val.r.vec).isSome = b := x.property.2
    rw [ok] at run
    have out : Scan.output x.val.r.vec (find x.val.r.vec) = (env x).slots (position b) := by
      cases b
      · have no : find x.val.r.vec = none := by cases e : find x.val.r.vec <;> simp_all
        rw [no]; rfl
      · rw [located x.val.r ok]; rfl
    rw [out] at run
    exact run,by intro h; contradiction⟩
private def last (c : Cursor.Finish.Certificate proc) :
    Summary (env (k := .loop f .stop)) p (entry env proc ending) m :=
  ⟨true,finished,m,⟨4,0⟩,false,fun x => by
    have run := c.finish (p := p) (policy := x.val.r.policy) (m := x.val.r.mem) x.val.last x.val.holes []
    rw [Buffer.extend_nil] at run
    exact run,by intro h; contradiction⟩

private def worker [DecidableEq Instr] (p : Checked) (k : Phase) :
    Summarize (env (k := k)) p :=
  match k with
  | .start _ => fun proc slots _ => do
    if h : slots = scanArgs then
      let proof ← Scan.certify? p proc
      return h ▸ scan proof
    none
  | .loop _ .stop => fun proc slots _ => do
    if h : slots = ending then
      let proof ← Cursor.Finish.certify? proc
      return h ▸ last proof.down
    none
  | _ => fun _ _ _ => none

private def compare : (k : Phase) → Option (Comparison (env (k := k)) .eq (.ref .prior) (.ref .candidate))
  | .loop _ .equal => some ⟨true,fun x => by
    change (x.val.prior == x.val.candidate) = true; simp [Point.same x.property]⟩
  | .loop _ .distinct => some ⟨false,fun x => by
    change (x.val.prior == x.val.candidate) = false; simp [Point.diff x.property]⟩
  | _ => none

private def reader [DecidableEq Instr] (p : Checked) (k : Phase) : Reader (env (k := k)) p where
  worker := worker p k
  primitive := primitive k
  compare op a b := match op,a,b with
    | .eq,.ref .prior,.ref .candidate => compare k
    | _,_,_ => none

private def checker [DecidableEq Instr] (p : Checked) : Flow.Check scheme p := ⟨Phase.all,Phase.covers,reader p,sound⟩

structure Certificate (p : Checked) (q : CheckedProc) where
  vacant : VacantLocals q 8
  proof : Flow.Proof scheme.invariant p q
def certify? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Certificate p q) :=
  if h : VacantLocals q 8 then ((checker p).certify? q).map (Certificate.mk h) else none

def Certificate.cost (c : Certificate p q) : Cost := ⟨c.proof.rate*2,c.proof.rate*2⟩
theorem Certificate.compacts (c : Certificate p q) (r : Request) :
    Returns p r.policy (c.cost.bound r.vec.len) (Machine.frame q (args r.vec)) r.mem true
      (args (result r.vec)) r.mem := by
  rw [Machine.frame,entry_vacant_locals c.vacant]
  have bound : c.cost.bound r.vec.len = c.proof.rate*(2*r.vec.len+2) := by
    simp [cost,Cost.bound,Nat.mul_add,Nat.mul_assoc,Nat.add_comm]
  rw [bound]
  exact c.proof.runs ⟨_,begin_ r⟩

end Compact

end Dedup

end Vive.Core.Reference.Library.WordVector
