-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Find.Model

/-! Symbolic call frames for the traversal of a bucket. The
    resident reference is returned only on a matching key. -/
namespace Vive.Core.Reference.Library.WordSet.Find

open Adapter
inductive Phase where | enter | empty | stop | visit (eq : Bool)
  deriving DecidableEq
def phases : List Phase := [.enter,.empty,.stop,.visit true,.visit false]
theorem covers (k : Phase) : k ∈ phases := by cases k <;> simp [phases]
def claim (c : Cursor) : Phase → Prop
  | .enter => c.ptr=c.r.root
  | .empty => c.t.cap=0 ∧ c.xs=[]
  | .stop => c.ptr.backed c.t.cap ∧ c.xs=[]
  | .visit b => c.xs≠[] ∧ (c.item == c.r.key) = b
abbrev Input (k : Phase) := {x : Cursor // claim x k}
def entered (r : Request) : Sigma Input := ⟨.enter,begin_ r,rfl⟩
def node (x : Cursor) : Sigma Input :=
  if h : x.xs=[] then
    if z : x.t.cap=0 then ⟨.empty,x,z,h⟩ else ⟨.stop,x,x.either.resolve_left z,h⟩
  else ⟨.visit (x.item == x.r.key),x,h,rfl⟩
def newSave (x : Cursor) (s : Slots) := {x with saved := s}

inductive Mark where | mask | dirs | hash | key | home | ptr | idx | link | next | item
  deriving DecidableEq
abbrev Part := Payload Mark Bool
abbrev Slot := Symbol Mark Part
abbrev Frame := Structured Mark Bool
def lit (n : UInt64) : Slot := .word (.lit n)
def reg (n : Mark) : Slot := .word (.ref n)
def ref (n : Mark) : Slot := .object (.ref (.word (.ref n)))
def cells : Slot := .object (.ref (.atom false))
def meta : Slot := .object (.ref (.atom true))
def values (x : Cursor) : Env Mark Bool where
  scalar
    | .mask => mask x.t.cap | .dirs => (dirs x.t.cap).toUInt64 | .hash => hash x.r.key
    | .key => x.r.key | .home => (bucket x.t.cap x.r.key).toUInt64 | .ptr => x.at_
    | .idx => x.fst.toUInt64 | .link => encode x.fst | .next => (dirs x.t.cap+x.fst).toUInt64 | .item => x.item
  object storage := if storage then x.t.dir.owner else x.t.row.storage
  memory _ := x.r.mem
  policy := x.r.policy
  saved := x.saved
def env (k : Phase) (x : Input k) := values x.val
abbrev world (k : Phase) := (World.structured (env k))

def frame (p i w : Slot) : Frame := #[cells,meta,reg .mask,ref .key,reg .hash,p,i,w]
def mid (p : Mark) : Flow.Site Frame Nat :=
  ⟨2,#[cells,meta,reg .mask,ref .key,reg .hash,reg p,.vacant,.vacant,.saved 8,reg .dirs],0⟩
def site : Phase → Flow.Site Frame Nat
  | .enter => ⟨0,(frame .vacant .vacant .vacant).enter 2,0⟩
  | _ => mid .ptr
def dst : Phase → Flow.Target Frame Nat
  | .enter => .more (mid .home)
  | .visit true => .done ⟨true,frame (reg .ptr) (reg .idx) (ref .item),0⟩
  | .visit false => .more (mid .next)
  | _ => .done ⟨false,frame (reg .ptr) .vacant .vacant,0⟩
def scheme : Flow.Scheme Input Mark Part where
  world := world
  site := site
  result _ x := answer x.val
  potential k x := x.val.xs.length+(if k=.enter then 2 else 1)
  target := dst

private theorem policy (x : Cursor) : scheme.invariant.policy (node x)=x.r.policy := by
  unfold node; split <;> first | rfl | split <;> rfl
private theorem result (x : Cursor) : scheme.invariant.result (node x)=answer x := by
  unfold node; split <;> first | rfl | split <;> rfl
private theorem cost (x : Cursor) : scheme.invariant.potential (node x)=x.xs.length+1 := by
  unfold node; split <;> first | rfl | split <;> rfl
private theorem state (x : Cursor) : scheme.invariant.state (node x)=(mid .ptr).eval (values x).structured := by
  unfold node; split <;> first | rfl | split <;> rfl
private theorem render (x y : Cursor) (p : Mark) (s) (eq : y.r=x.r) (save : y.saved=s)
    (ptr : y.at_=(values x).scalar p) :
    scheme.invariant.state (node y) = (mid p).eval ((values x).structured.withSaved s) := by
  rw [state]
  simp only [Flow.Site.eval,mid,Env.slots,List.map_toArray,List.map_cons,List.map_nil,Env.value,reg,Env.number,
    values,Env.structured,Env.withSaved,ref,cells,meta,Payload.value,ptr,save,Cursor.t,eq]

theorem sound : scheme.soundFor true := by
  intro k x s
  change scheme.invariant.progress ⟨k,x⟩ 0 ((dst k).destination true (world k x) s)
  have h := x.property
  cases k with
  | enter =>
    let y := newSave x.val s
    have eq : x.val.ptr=x.val.r.root := h
    refine ⟨node y,policy y,result y,render x.val y .home s rfl rfl ?_,?_⟩
    · change (x.val.ptr.offset x.val.t.cap).toUInt64=_; rw [eq]; rfl
    · rw [cost]; change 1+(x.val.xs.length+1) ≤ x.val.xs.length+2; omega
  | empty => exact ⟨done h.2,Nat.le_add_left ..⟩
  | stop => exact ⟨done h.2,Nat.le_add_left ..⟩
  | visit eq =>
    cases eq
    · have ne : x.val.item≠x.val.r.key := by simpa using h.2
      let y := x.val.next h.1 s
      refine ⟨node y,policy y,(result y).trans (next_ h.1 ne s),render x.val y .next s rfl rfl rfl,?_⟩
      rw [cost]; change 1+(x.val.tail.length+1) ≤ x.val.xs.length+1
      have eq := congrArg List.length (Cursor.begins h.1)
      simp only [List.length_cons] at eq; omega
    · exact ⟨found_ h.1 (beq_iff_eq.mp h.2),Nat.le_add_left ..⟩

end Vive.Core.Reference.Library.WordSet.Find
