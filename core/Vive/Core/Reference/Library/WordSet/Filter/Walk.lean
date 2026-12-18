-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Filter.Remaining
import Vive.Core.Reference.Library.WordSet.Filter.Slots
import Vive.Core.Reference.Library.Adapter.Flow.Reader
import Vive.Core.Reference.Library.Adapter.Visit

/-! Each unsuccessful link advances one bucket. Charge only
    directories skipped before the first resident or the end. -/
namespace Vive.Core.Reference.Library.WordSet.Filter.Next
open Adapter
variable {K : Type} [Key K]

def skipped (x : Cursor K) := x.seek.bin-x.bin
def move (x : Cursor K) : Adapter.Visit :=
  let y := x.seek
  let result := if y.rest=[] then (false,y.token) else (true,y.probe)
  ⟨x.token,result.1,result.2,x.mem,x.policy,skipped x⟩
def spec (x : Cursor K) := (move x).call
def answer (x : Cursor K) : Flow.End Slots Memory :=
  ⟨(spec x).ok,(spec x).out,x.mem⟩

inductive Phase where | enter | stop | skip | hit deriving DecidableEq
def phases : List Phase := [.enter,.stop,.skip,.hit]
theorem covers (k : Phase) : k∈phases := by cases k <;> decide
def claim (x : Cursor K) : Phase → Prop
  | .enter => True
  | .stop => x.bin=dirs x.t.cap
  | .skip => x.skip
  | .hit => x.rest≠[]
variable (K) in
abbrev Input (k : Phase) := {x : Cursor K × Slots // claim x.1 k}
def entered (x : Cursor K) : Sigma (Input K) := ⟨.enter,(x,#[]),trivial⟩
def node (x : Cursor K) (s : Slots) : Sigma (Input K) :=
  if h : x.rest=[] then
    if a : x.bin<dirs x.t.cap then ⟨.skip,(x,s),a,h⟩ else ⟨.stop,(x,s),Nat.le_antisymm x.bound (Nat.le_of_not_gt a)⟩
  else ⟨.hit,(x,s),h⟩
variable (K) in
abbrev world (k : Phase) := World.structured context ∘ (Subtype.val : Input K k → _)

def mid (b a : Mark) : Flow.Site Frame Nat :=
  ⟨4,#[.vacant,.vacant,.vacant,.vacant,owner.symbol,reg b,reg a,.saved 7,reg .dirs,reg .mask,
        .object (.ref (.atom .meta))],0⟩
def entry : Frame := #[current.symbol,.vacant]
def site : Phase → Flow.Site Frame Nat
  | .enter => ⟨0,entry.enter 9,0⟩
  | _ => mid .bin .ptr
def dst : Phase → Flow.Target Frame Nat
  | .enter => .more (mid .bin .ptr)
  | .stop => .done ⟨false,entry,0⟩
  | .skip => .more (mid .skip .skip)
  | .hit => .done ⟨true,#[.vacant,probe.symbol],0⟩

variable (K) in
def scheme : Flow.Scheme (Input K) Mark Part where
  world := world K
  site := site
  result _ x := answer x.val.1
  potential k x := (if k=Phase.enter then 2 else 1)+skipped x.val.1
  target := dst

private theorem atNode (x : Cursor K) (s) :
    let inv := (scheme K).invariant
    let y := node x s
    inv.policy y=x.policy ∧ inv.result y=answer x ∧ inv.potential y=1+skipped x ∧
      inv.state y=(mid .bin .ptr).eval (values x s).structured := by
  unfold node;split <;> first | exact ⟨rfl,rfl,rfl,rfl⟩ | split <;> exact ⟨rfl,rfl,rfl,rfl⟩

private theorem moved (x : Cursor K) (h : x.skip) :
    answer (x.advance h.1)=answer x ∧ skipped (x.advance h.1)+1=skipped x := by
  have step : x.seek=(x.advance h.1).seek := by rw [Cursor.seek,dif_pos h]
  constructor
  · simp only [answer,spec,Adapter.Visit.call,move,step];rfl
  · have low := (x.advance h.1).sought.2.1
    have next : (x.advance h.1).bin=x.bin+1 := rfl
    unfold skipped;rw [step];omega

theorem sound : (scheme K).soundFor true := by
  intro k v s
  let x := v.val.1
  have h : claim x k := v.property
  cases k with
  | enter =>
    obtain ⟨p,r,c,f⟩ := atNode x s
    refine ⟨node x s,p,r,f,?_⟩
    rw [c];change 1+(1+skipped x)≤2+skipped x;omega
  | skip =>
    let y := x.advance h.1
    obtain ⟨p,r,c,f⟩ := atNode y s
    refine ⟨node y s,p,r.trans (moved x h).1,f,?_⟩
    rw [c];change 1+(1+skipped y)≤1+skipped x
    have le : skipped y+1=skipped x := (moved x h).2
    omega
  | stop =>
    have end_ : x.bin=dirs x.t.cap := h
    have no : ¬x.skip := fun a => Nat.lt_irrefl _ (end_ ▸ a.1)
    refine ⟨?_,Nat.le_add_right ..⟩
    change answer x=⟨false,#[some x.token,none],x.mem⟩
    have eq : x.seek=x := by rw [Cursor.seek,dif_neg no]
    simp only [answer,spec,move,Adapter.Visit.call,eq,if_pos (Cursor.exhausted end_)];rfl
  | hit =>
    have no : ¬x.skip := fun a => h a.2
    refine ⟨?_,Nat.le_add_right ..⟩
    change answer x=⟨true,#[none,some x.probe],x.mem⟩
    have eq : x.seek=x := by rw [Cursor.seek,dif_neg no]
    simp only [answer,spec,move,Adapter.Visit.call,eq,if_neg h];rfl
end Vive.Core.Reference.Library.WordSet.Filter.Next
