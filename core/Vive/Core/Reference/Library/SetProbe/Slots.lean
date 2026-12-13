-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.SetProbe.Model

/-! The first step computes the directory head. Each later step
    inspects one link and compares at most one resident. -/
namespace Vive.Core.Reference.Library.SetProbe
open Adapter
open WordSet (mask dirs encode)
variable {K : Keys α}

inductive Phase where | enter | empty | stop | visit (eq : Bool)
  deriving DecidableEq
def phases : List Phase := [.enter,.empty,.stop,.visit true,.visit false]
theorem covers (k : Phase) : k ∈ phases := by cases k <;> simp [phases]
def claim (c : Cursor K) : Phase → Prop
  | .enter => c.ptr=c.r.root
  | .empty => c.r.cap=0 ∧ c.xs=[]
  | .stop => c.ptr.backed c.r.cap ∧ c.xs=[]
  | .visit b => c.xs≠[] ∧ c.r.accept c.fst=b
abbrev Input (K : Keys α) (k : Phase) := {x : Cursor K // claim x k}
def entered (r : Query K) : Sigma (Input K) := ⟨.enter,begin_ r,rfl⟩
def node (x : Cursor K) : Sigma (Input K) :=
  if h : x.xs=[] then
    if z : x.r.cap=0 then ⟨.empty,x,z,h⟩ else ⟨.stop,x,x.either.resolve_left z,h⟩
  else ⟨.visit (x.r.accept x.fst),x,h,rfl⟩
def newSave (x : Cursor K) (s : Slots) := {x with saved := s}

inductive Mark where | mask | dirs | hash | home | ptr | idx | link | next deriving DecidableEq
inductive Obj where | cells | meta | key | item deriving DecidableEq
abbrev Part := Payload Mark Obj
abbrev Slot := Symbol Mark Part
abbrev Frame := Structured Mark Obj
def lit (n : UInt64) : Slot := .word (.lit n)
def reg (n : Mark) : Slot := .word (.ref n)
def ref (o : Obj) : Slot := .object (.ref (.atom o))
def values (x : Cursor K) : Env Mark Obj where
  scalar
    | .mask => mask x.r.cap | .dirs => (dirs x.r.cap).toUInt64 | .hash => K.hash x.r.key
    | .home => (K.home x.r.cap x.r.key).toUInt64 | .ptr => x.at_
    | .idx => x.fst.toUInt64 | .link => encode x.fst | .next => (dirs x.r.cap+x.fst).toUInt64
  object
    | .cells => x.r.row | .meta => x.r.dir.owner
    | .key => K.value x.r.key | .item => K.value x.item
  memory _ := x.r.mem
  policy := x.r.policy
  saved := x.saved
def env (K : Keys α) (k : Phase) (x : Input K k) : Env Mark Obj :=
  {values x.val with units := if k=Phase.enter then 0 else K.work x.val.r.key}
abbrev world (K : Keys α) (k : Phase) := World.structured (env K k)

def frame (p i w : Slot) : Frame := #[ref .cells,ref .meta,reg .mask,ref .key,reg .hash,p,i,w]
def mid (p : Mark) : Flow.Site Frame Nat :=
  ⟨2,#[ref .cells,ref .meta,reg .mask,ref .key,reg .hash,reg p,.vacant,.vacant,.saved 8,reg .dirs],0⟩
def site : Phase → Flow.Site Frame Nat
  | .enter => ⟨0,(frame .vacant .vacant .vacant).enter 2,0⟩
  | _ => mid .ptr
def dst : Phase → Flow.Target Frame Nat
  | .enter => .more (mid .home)
  | .visit true => .done ⟨true,frame (reg .ptr) (reg .idx) (ref .item),0⟩
  | .visit false => .more (mid .next)
  | _ => .done ⟨false,frame (reg .ptr) .vacant .vacant,0⟩
def scheme (K : Keys α) : Flow.Scheme (Input K) Mark Part where
  world := world K
  site := site
  result _ x := answer x.val
  potential k x := if k=Phase.enter then 1+x.val.work else x.val.work
  target := dst

private theorem policy (x : Cursor K) : (scheme K).invariant.policy (node x)=x.r.policy := by
  unfold node; split <;> first | rfl | split <;> rfl
private theorem result (x : Cursor K) : (scheme K).invariant.result (node x)=answer x := by
  unfold node; split <;> first | rfl | split <;> rfl
private theorem cost (x : Cursor K) : (scheme K).invariant.potential (node x)=x.work := by
  unfold node; split <;> first | rfl | split <;> rfl
private theorem state (x : Cursor K) : (scheme K).invariant.state (node x)=(mid .ptr).eval (values x).structured := by
  unfold node; split <;> first | rfl | split <;> rfl
private theorem render (x y : Cursor K) (p : Mark) (s) (eq : y.r=x.r) (save : y.saved=s)
    (ptr : y.at_=(values x).scalar p) :
    (scheme K).invariant.state (node y) = (mid p).eval ((values x).structured.withSaved s) := by
  rw [state]
  simp only [Flow.Site.eval,mid,Env.slots,List.map_toArray,List.map_cons,List.map_nil,Env.value,reg,Env.number,
    values,Env.structured,Env.withSaved,ref,Payload.value,ptr,save,eq]

private theorem enough (x : Cursor K) : K.work x.r.key+1 ≤ x.work := by
  simp only [Cursor.work,Nat.mul_succ];omega

theorem sound : (scheme K).soundFor true := by
  intro k x s
  have h := x.property
  cases k with
  | enter =>
    let y := newSave x.val s
    have eq : x.val.ptr=x.val.r.root := h
    refine ⟨node y,policy y,result y,render x.val y .home s rfl rfl ?_,?_⟩
    · change (x.val.ptr.offset x.val.r.cap).toUInt64=_;rw [eq];rfl
    · rw [cost];exact Nat.le_refl _
  | empty => exact ⟨done h.2,enough x.val⟩
  | stop => exact ⟨done h.2,enough x.val⟩
  | visit eq =>
    cases eq
    · let y := x.val.next h.1 s
      refine ⟨node y,policy y,(result y).trans (next_ h.1 h.2 s),render x.val y .next s rfl rfl rfl,?_⟩
      rw [cost]
      change K.work x.val.r.key+1+y.work ≤ x.val.work
      have less : x.val.target.before.length=y.target.before.length+1 := by rw [Cursor.shift h.1 h.2 s];rfl
      unfold Cursor.work
      simp only [less,show y.r=x.val.r from rfl,Nat.mul_succ]
      omega
    · exact ⟨found_ h.1 h.2,enough x.val⟩

end Vive.Core.Reference.Library.SetProbe
