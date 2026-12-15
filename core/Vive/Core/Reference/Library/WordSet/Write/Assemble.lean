-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Write.Slots
import Vive.Core.Reference.Library.WordSet.Write.Results

/-! Resolve the chosen insertion index, predecessor and next
    link, then reassemble the owner corresponding to the
    abstract insertion or reservation. -/
namespace Vive.Core.Reference.Library.WordSet.Write
variable {K : Type} [Key K] [QueryKey K] [DecidableEq K]

open Adapter
variable {k : Path b}
def link (x : Group K k) := Addr.link (Supply.index (src x))
def addr (x : Group K k) := Supply.address (src x) x.val.key k.issued
def placing (x : Group K k) := Supply.table (src x) x.val.key k.issued
theorem sound (x : Group K k) : (src x).Valid := (base k x.val).1
theorem space (x : Group K k) (y : k.adds) : Ready x.val k := open_ (follows x) y
theorem fresh (x : Group K k) (y : k.adds) (n : k.reuse=false) : (src x).holes=[] := by
  have e := (space x y).holes
  rw [n] at e
  exact Classical.not_not.mp (mt e.mp (by decide))
theorem index_ (x : Group K k) (y : k.adds) : (env K k x).scalar (index k)=(Supply.index (src x)).toUInt64 := by
  unfold index
  split
  · rfl
  · rename_i h; rw [Supply.fresh _ (fresh x y (Bool.eq_false_iff.mpr h))]; rfl
theorem pointer_ (x : Group K k) (y : k.adds) : (env K k x).scalar (pointer k)=((addr x).offset (src x).cap).toUInt64 := by
  unfold pointer
  split
  · rfl
  · rename_i no
    have e := Bool.eq_false_iff.mpr no
    have src_ : src x=x.val.t := (space x y).initial e
    unfold addr; rw [src_,e,Supply.append x.val.t (space x y).miss]; rfl
theorem follow_ (x : Group K k) : (env K k x).number (follow k)=Supply.value (src x) x.val.key k.issued := by
  unfold follow
  split
  · rfl
  · rename_i no
    rw [Bool.eq_false_iff.mpr no,Supply.terminal (sound x)]; rfl
private theorem top (x : Group K k) (y : k.adds) : (env K k x).scalar (length k)=(placing x).top.toUInt64 := by
  rw [placing,Supply.top (sound x)]
  unfold length
  by_cases reuse : k.reuse=true
  · rw [if_pos reuse,if_neg ((space x y).holes.mpr reuse)]; rfl
  · have e := fresh x y (Bool.eq_false_iff.mpr reuse)
    rw [if_neg reuse,if_pos e]
    exact congrArg encode (Supply.fresh _ e)
private theorem free (x : Group K k) (y : k.adds) : (env K k x).scalar (vacancy k)=(placing x).links vacant := by
  rw [placing,Supply.saved]
  unfold vacancy
  split
  · rfl
  · rename_i h; rw [Supply.spare_ _ (fresh x y (Bool.eq_false_iff.mpr h))]; rfl
private theorem packed (x : Group K k) (y : k.adds) : (installed k).value (model (K:=K) k x)=(placing x).owner := by
  let t := src x
  change Value.record [(t.row.put (Supply.index t) x.val.key).storage,(Supply.changed t x.val.key k.issued).owner,
    .word (mask t.cap),.word ((env K k x).scalar (length k)),.word ((env K k x).scalar (vacancy k))]=_
  rw [top x y,free x y,Table.owner,placing,Supply.target (sound x),Supply.cap,Supply.bytes]
theorem newOwner (x : Group K k) : (next k).value (model (K:=K) k x)=(result k x.val).t.owner := by
  unfold next result; dsimp only
  split
  · exact packed x (by assumption)
  · rfl
theorem memory (x : Group K k) : (env K k x).memory (mem k)=(result k x.val).mem := by
  unfold mem result; dsimp only
  split <;> rfl

theorem settled (x : Group K k) (d : Bool) : (env K k x).memory (fee d k)=after d k x.val := by
  unfold fee after
  split
  · rfl
  · exact memory x

theorem meaning (d : Bool) (k : Path b) (x : Group K k) : (pat d k).eval (env K k x)=spec b d x.val := by
  unfold spec;dsimp only
  rw [show updates b x.val=k.adds from (adds (chosen b x.val)).symm.trans (congrArg Path.adds x.property),
      show (outcome b x.val).ok=k.ok from congrArg Path.ok x.property]
  rw [x.property,←newOwner x,←settled x]
  have node : (env K k x).value (next k).symbol=some ((next k).value (model k x)) := Payload.render ..
  simp only [Pattern.eval,pat,←node]
  cases accepts b d k.adds k.ok <;> cases b <;> cases d <;> rfl

end Vive.Core.Reference.Library.WordSet.Write
