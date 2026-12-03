-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Insert.Workers

/-! The stored word occupies the final vacancy. The same write proof
    serves both a direct endpoint push and an indexed insertion. -/
namespace Vive.Core.Reference.Library.WordDeque

namespace Insert
open Adapter

variable {q : Operation} {s : Label}
private def slot : Operation → State | .insert => .shifted | _ => .usable
private def position : Operation → Mark | .insert => .target | .push end_ => firstMark end_
private def word_ : Operation → Mark | .insert => .b | _ => .a

private theorem location (x : Input s) (q : Operation) : (env q x).scalar (position q) = (q.offset x.val).toUInt64 := by
  cases q
  · rename_i side; rw [Operation.push_offset]; cases side <;> rfl
  · rfl
private theorem input (x : Input s) (q : Operation) : (env q x).scalar (word_ q) = q.word x.val := by cases q <;> rfl
private theorem held (x : Input s) (ok : q.accepted x.val) :
    (values q x).object (slot q) = (q.hole x.val).storage := by
  cases q
  · exact (Operation.push_image ok).symm
  · rfl

private def set (f : Frame) (i j) := (f.set! j .vacant).set! i (atom .filled)
private theorem put (x : Input s) (ok : q.accepted x.val) (f : Frame) (src : f.object? i = some (.atom (slot q)))
    (arg : f.number? a = some (.ref (position q))) (item : f[j]? = some (reg (word_ q))) :
    runOp policy ((env q x).slots f) m (.sput i a j) = .ok ⟨true,(env q x).slots (set f i j),m⟩ := by
  let r := x.val
  have store : Image.Holds ((env q x).slots f) i (q.hole r) := by
    left; rw [←held x ok]; exact (env q x).held src
  have scalar : readArg ((env q x).slots f) a = .ok ((env q x).scalar (position q)) := (env q x).arg arg
  rw [location] at scalar
  have live : liveAt ((env q x).slots f) j = .ok (.word (q.word r)) := by
    rw [←input x q]; exact (env q x).live item rfl
  have valid := q.validated r
  have idx := Operation.target ok
  have space := q.room ok
  have range : q.index r < (q.basis r).cap := Nat.lt_of_le_of_lt idx space
  have addr : Image.Address ((env q x).slots f) a (q.offset r) := ⟨_,scalar,valid.physical_word range⟩
  have empty : (q.hole r).cell (q.offset r) = none := valid.vacancy_at range
  have effect : ((q.hole r).put (q.offset r) (q.word r)).storage = (q.output r).image.storage :=
    valid.filling_hole idx space _
  rw [store.put addr (valid.position range) empty live,effect,set,Env.put,Env.put]; rfl

def write (q : Operation) (s : Label) (op : Op) (f : Frame) (m : Nat) : Option (Adapter.Effect (env q (s := s)) op f m) :=
  match op with
  | .sput i a j =>
    if h : s.ok q ∧ f.object? i = some (.atom (slot q)) ∧ f.number? a = some (.ref (position q)) ∧
        f[j]? = some (reg (word_ q)) then
      some ⟨true,set f i j,m,fun x => put x ((x.accept q).mpr h.1) f h.2.1 h.2.2.1 h.2.2.2⟩ else none
  | _ => none

end Insert

end Vive.Core.Reference.Library.WordDeque
