-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Joining.Lookup.Frame
import Vive.Core.Reference.Library.Collection.Joining.Lookup.Step

/-! The lookup skips only exhausted segments. Its exit transfers
    exactly the head of the mathematical residual sequence while
    preserving the rest for a subsequent retry or put. -/
namespace Vive.Core.Reference.Library.Collection

namespace Joining

namespace Lookup
variable {s : Context} {p : Checked} {q : CheckedProc} {m : Bool}
local notation "go" => run p s.policy q s.mem
theorem loop (b : Shape q m) (route : Cursor.Route s.src m c) :
    Returns p s.policy (8+7*c.blocks.length) ⟨q,at_ m c,land s m c⟩ s.mem true (s.result m (c.seek m)) s.mem := by
  induction route with
  | @hit c v n h =>
    obtain ⟨k,small,trip⟩ := hit (s:=s) (p:=p) (n:=4) b (c.onBlock v n) h
    rw [c.hold h]
    have end_ := closed (p:=p) (s:=s) (u:=s.point c) (x:=loan c) b true
    exact (end_.before trip).extend (by omega)
  | @skip c v n h next ih =>
    obtain ⟨k,small,trip⟩ := skip (s:=s) (p:=p) (n:=8+7*(c.further m).blocks.length) b (c.onBlock v n) h
    rw [(c.later n h).1]
    exact (ih.before trip).extend (by
      have len : 0<c.blocks.length := List.length_pos_iff.mpr n
      simp [Cursor.further]; omega)
def context (x : State m) : Context := ⟨x.src,x.src.after m,x.vector,x.n.toUInt64⟩
private theorem args (x : State m) (a b c) : x.args [a,b,c]=(context x).full m a b c := by cases m <;> rfl
private theorem input (x : State m) : x.next.args=(context x).pending m ((context x).point x.cur) := by
  change x.args [_,_,_]=_;rw [args];rfl
private theorem output (x : State m) (h : x.live) : (context x).result m (x.cur.seek m)=x.next.out := by
  let end_ := x.landed h
  have tok : (context x).token m ((context x).point (x.cur.seek m))=end_.token := by
    change (x.cur.seek m).state x.src m x.vector x.n=(x.cur.seek m).state x.src m x.vector end_.n
    rw [show end_.n=x.n from congrArg List.length (x.kept h)]
  have found := x.target h
  have one : end_.cur.head=some (x.loaned h) := by
    have e : x.cur.unread=end_.cur.here[end_.cur.pos]::end_.cur.bump.unread := (x.kept h).symm.trans (end_.cur.split found)
    have head : x.loaned h=end_.cur.here[end_.cur.pos] := by simp [State.loaned,e]
    rw [head]; exact getElem?_pos end_.cur.here end_.cur.pos found
  change (x.cur.seek m).head=_ at one
  simp only [Context.result,Context.taken,tok,one,State.next,dif_pos h,State.call,Option.map,Option.getD,args]
  rfl
def build (b : Shape q m) : Adapter.Implementation (State.next (m:=m)) p q where
  cost := ⟨13,7⟩
  executes x := by
    let s := context x
    let u := s.point x.cur
    change Returns p s.policy (13+7*x.cur.blocks.length) (Machine.frame q x.next.args) s.mem x.next.ok x.next.out s.mem
    rw [input]
    by_cases h : x.live
    · have hn : s.n≠0 := by
        intro e
        have n : x.n=0 := by
          have n := congrArg UInt64.toNat e
          simpa [s,context,UInt64.toNat_ofNat_of_lt' x.fit] using n
        exact h (List.length_eq_zero_iff.mp n)
      have yes : x.next.ok=true := by simp [State.next,dif_pos h,State.call]
      rw [yes,←output x h]
      have done := loop (s:=s) (p:=p) b (x.route h)
      have trip := live (n:=8+7*x.cur.blocks.length) (u:=u) (p:=p) b hn
      exact (done.before trip).extend (by split <;> omega)
    · have e : x.cur.unread=[] := by simpa [State.live] using h
      have zero : s.n=0 := by simp [s,context,State.n,e]
      have out : x.next.out=s.pending m u := by simp only [State.next,dif_neg h,State.call,Option.getD];exact input x
      have no : x.next.ok=false := by simp [State.next,dif_neg h,State.call]
      rw [no,out]
      have done := closed (s:=s) (p:=p) (x:=none) (u:=u) b false
      exact (done.before (empty (n:=4) (u:=u) b zero)).extend (by split <;> omega)
def read? [DecidableEq Instr] (m : Bool) (p : Checked) (q : CheckedProc) :=
  (body? q (code m) (locals m)).map fun s=>build (p:=p) s.down
end Lookup
end Joining

end Vive.Core.Reference.Library.Collection
