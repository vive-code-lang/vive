-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSpan.Cursor
import Vive.Core.Reference.Library.Adapter.Structure

/-! The selected loop state keeps the descriptor, key and original
    length. Each step presents the accumulator and view-relative
    index, allowing unrelated local registers to hold scratch. -/
namespace Vive.Core.Reference.Library.WordSpan

open Adapter
inductive Mark where | key | len | i | next | acc | added | item
  deriving DecidableEq
abbrev Object := Payload Mark Unit
abbrev Frame := Structured Mark Unit
abbrev Slot := Symbol Mark Object
def lit (n : UInt64) : Slot := .word (.lit n)
def reg (k : Mark) : Slot := .word (.ref k)
def span : Slot := .object (.atom ())
def foundSlot : Option Mark → Slot
  | none => .object (Payload.tuple [.word (.lit 0)])
  | some k => .object (Payload.tuple [.word (.lit 1),.word (.ref k)])
def public_ (q : Operation) (u : Slot) := form q span (reg .key) u
def input (q : Operation) : Frame := public_ q .vacant

structure Loop where
  pc : Nat
  locals : Nat
  index : Nat
  length : Nat

/-- The loop comparison identifies the index and extent. The accumulator,
    when present, starts the locals. All other scratch slots survive. -/
def layout (l : Loop) (span key vacant acc len i : α) (saved : Nat → α) (q : Operation) :=
  let args := form q span key vacant
  args ++ (Array.range l.locals).map fun j =>
    let n := args.size + j
    if n = l.index then i else if n = l.length then len
    else if j = 0 ∧ q ≠ .find then acc else saved n

def mid (l : Loop) (acc i : Slot) := layout l span (reg .key) .vacant acc (reg .len) i .saved

def inc (x : Cursor q) := if q=.total then x.plus else x.acc+1
def changeKey (q : Operation) (b : Bool) := if b && q != .find then Mark.added else .acc
def scalars (x : Cursor q) : Env Mark Unit where
  scalar
    | .key => x.r.key | .len => x.r.xs.size.toUInt64 | .i => x.i.toUInt64 | .next => (x.i+1).toUInt64
    | .acc => x.acc.toUInt64 | .added => (inc x).toUInt64 | .item => x.cell
  object _ := .span x.r.xs
  policy := x.r.policy
  memory _ := x.r.mem
  saved := x.saved
abbrev values (x : Cursor q) := (scalars x).structured
abbrev env (q : Operation) (k : Phase) := fun x : Input q k => values (cursor q k x)

def site (l : Loop) (q : Operation) : Phase → Flow.Site Frame Nat
  | .start => ⟨0,(input q).enter l.locals,0⟩
  | .loop _ => ⟨l.pc,mid l (reg .acc) (reg .i) q,0⟩
def finish (q : Operation) := public_ q (if q=.find then foundSlot none else reg .acc)
def target (l : Loop) (q : Operation) : Phase → Flow.Target Frame Nat
  | .start => .more ⟨l.pc,mid l (lit 0) (lit 0) q,0⟩
  | .loop .done => .done ⟨true,finish q,0⟩
  | .loop (.more b) =>
    if Cursor.continues q b then .more ⟨l.pc,mid l (reg (changeKey q b)) (reg .next) q,0⟩
    else if q=.find then .done ⟨true,public_ q (foundSlot (some .i)),0⟩
    else .done ⟨false,input q,0⟩
def scheme (l : Loop) (q : Operation) : Flow.Scheme (Input q) Mark Object where
  world := env q
  site := site l q
  target := target l q
  result := goal q
  potential := potential q

def view (l : Loop) (q : Operation) (r : Request) (a i : UInt64) (s : Slots) : Flow.Site Slots Memory :=
  let f := layout l (words r.xs) (word r.key) none (word a) (word r.xs.size.toUInt64) (word i) (fun j => s[j]!) q
  ⟨l.pc,f,r.mem⟩

theorem render (l : Loop) (x : Cursor q) (a j : Number Mark) (saved) :
    (Flow.Site.mk l.pc (mid l (.word a) (.word j) q) 0).eval ((values x).withSaved saved) =
      view l q x.r ((values x).number a) ((values x).number j) saved := by
  cases q <;> simp only [Flow.Site.eval,mid,view,layout,form,Env.slots,Array.map_append,Array.map_map,
    List.map_toArray,List.map_cons,List.map_nil,Function.comp_def,apply_ite ((values x).withSaved saved).value] <;> rfl

theorem present (l : Loop) (x : Cursor q) : (scheme l q).invariant.state ⟨_,node x⟩ = view l q x.r x.acc.toUInt64 x.i.toUInt64 x.saved :=
  render l x (.ref .acc) (.ref .i) x.saved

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
