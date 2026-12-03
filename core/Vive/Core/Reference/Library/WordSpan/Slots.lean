-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSpan.Cursor

/-! The selected loop state keeps the descriptor, key and original
    length. Each step presents the accumulator and view-relative
    index, allowing unrelated local registers to hold scratch. -/
namespace Vive.Core.Reference.Library.WordSpan

open Adapter
inductive Mark where | key | len | i | next | acc | added | item
  deriving DecidableEq
abbrev Frame := Template Mark Unit
abbrev Slot := Symbol Mark Unit
def lit (n : UInt64) : Slot := .word (.lit n)
def reg (k : Mark) : Slot := .word (.ref k)
def span : Slot := .object ()
def public_ (q : Operation) (u v : Slot) := form q span (reg .key) u v
def input (q : Operation) : Frame := public_ q .vacant .vacant
def mid (acc i : Slot) : Operation → Frame
  | .total => #[span,.vacant,acc,reg .len,.saved 4,i,.saved 6,.saved 7]
  | .count => #[span,reg .key,.vacant,acc,reg .len,.saved 5,i,.saved 7,.saved 8,.saved 9]
  | .find => #[span,reg .key,.vacant,.vacant,reg .len,.saved 5,i,.saved 7,.saved 8]

def inc (x : Cursor q) := if q=.total then x.plus else x.acc+1
def changeKey (q : Operation) (b : Bool) := if b && q != .find then Mark.added else .acc
def values (x : Cursor q) : Env Mark Unit where
  scalar
    | .key => x.r.key | .len => x.r.xs.size.toUInt64 | .i => x.i.toUInt64 | .next => (x.i+1).toUInt64
    | .acc => x.acc.toUInt64 | .added => (inc x).toUInt64 | .item => x.cell
  object _ := .span x.r.xs
  policy := x.r.policy
  memory _ := x.r.mem
  saved := x.saved
abbrev env (q : Operation) (k : Phase) := fun x : Input q k => values (cursor q k x)

def site (q : Operation) : Phase → Flow.Site Frame Nat
  | .start => ⟨0,(input q).enter q.locals,0⟩
  | .loop _ => ⟨q.pc,mid (reg .acc) (reg .i) q,0⟩
def finish (q : Operation) := if q=.find then public_ q (lit 0) (lit 0) else public_ q (reg .acc) .vacant
def target (q : Operation) : Phase → Flow.Target Frame Nat
  | .start => .more ⟨q.pc,mid (lit 0) (lit 0) q,0⟩
  | .loop .done => .done ⟨true,finish q,0⟩
  | .loop (.more b) =>
    if Cursor.continues q b then .more ⟨q.pc,mid (reg (changeKey q b)) (reg .next) q,0⟩
    else if q=.find then .done ⟨true,public_ q (lit 1) (reg .i),0⟩
    else .done ⟨false,input q,0⟩
def scheme (q : Operation) : Flow.Scheme (Input q) Mark Unit where
  world := env q
  site := site q
  target := target q
  result := goal q
  potential := potential q

def view (q : Operation) (r : Request) (a i : UInt64) (s : Slots) : Flow.Site Slots Memory :=
  let v := words r.xs
  let n := word r.xs.size.toUInt64
  let f := match q with
    | .total => #[v,none,word a,n,s[4]!,word i,s[6]!,s[7]!]
    | .count => #[v,word r.key,none,word a,n,s[5]!,word i,s[7]!,s[8]!,s[9]!]
    | .find => #[v,word r.key,none,none,n,s[5]!,word i,s[7]!,s[8]!]
  ⟨q.pc,f,r.mem⟩

theorem render (x : Cursor q) (a j : Mark) (saved) :
    (Flow.Site.mk q.pc (mid (reg a) (reg j) q) 0).eval ((values x).withSaved saved) =
      view q x.r ((values x).scalar a) ((values x).scalar j) saved := by
  cases q <;> simp only [Flow.Site.eval,mid,Env.slots,List.map_toArray,List.map_cons,List.map_nil] <;> rfl

theorem present (x : Cursor q) : (scheme q).invariant.state ⟨_,node x⟩ = view q x.r x.acc.toUInt64 x.i.toUInt64 x.saved :=
  render x .acc .i x.saved

theorem added (x : Cursor q) (p : x.test=b) (h : Cursor.continues q b) :
    (values x).scalar (changeKey q b) = x.added.toUInt64 := by
  cases q
  · have yes : b=true := h
    rw [yes]; rfl
  · have hit : decide x.hit=b := p
    cases b
    · rw [Cursor.added,if_neg (by decide),if_neg (by simp [of_decide_eq_false hit])]; rfl
    · rw [Cursor.added,if_neg (by decide),if_pos ⟨rfl,of_decide_eq_true hit⟩]; rfl
  · cases b <;> simp [changeKey,Cursor.added] <;> rfl

end Vive.Core.Reference.Library.WordSpan
