-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Relation.Model
import Vive.Core.Reference.Library.Adapter.Flow.Reader
import Vive.Core.Reference.Library.Adapter.Structure

/-! The invariant tracks a suffix of the sparse row. Its potential
    counts the unvisited slots and bounds one membership search per
    remaining key. A mismatch ends the walk. -/
namespace Vive.Core.Reference.Library.WordSet.Relation.Walk
open Adapter
variable {K : Type} [Key K] [QueryKey K] [DecidableEq K]

inductive Phase where | enter | done | hole | key (pass : Bool)
  deriving DecidableEq
def phases : List Phase := [.enter,.done,.hole,.key true,.key false]
theorem covers (k : Phase) : k∈phases := by cases k <;> simp [phases]
def claim (x : Cursor K) : Phase → Prop
  | .enter => x.at_=0
  | .done => x.remaining=0
  | .hole => x.remaining≠0 ∧ x.head=none
  | .key b => x.remaining≠0 ∧ x.head=some x.item ∧ x.accepts x.item=b
variable (K) in
abbrev Input (k : Phase) := {x : Cursor K // claim x k}
def entered (v : Visit K) : Sigma (Input K) := ⟨.enter,⟨v,0,#[]⟩,rfl⟩
def node (x : Cursor K) : Sigma (Input K) :=
  if h : x.remaining=0 then ⟨.done,x,h⟩ else
  if z : x.head=none then ⟨.hole,x,h,z⟩ else
    ⟨.key (x.accepts x.item),x,h,by cases e:x.head <;> simp_all [Cursor.item],rfl⟩

inductive Mark where | mask | top | free | size | want | remaining | fewer | slot | next | found
  deriving DecidableEq
inductive Data where | row | dir | right | key deriving DecidableEq
abbrev Part := Payload Mark Data
abbrev Slot := Symbol Mark Part
abbrev Frame := Structured Mark Data
def num (m : Mark) : Part := .word (.ref m)
def reg (m : Mark) : Slot := .word (.ref m)
def lit (w : UInt64) : Slot := .word (.lit w)
def view (p : Part) : Slot := .object (.ref p)
def left := view (.tuple [.atom .row,.atom .dir,num .mask,num .top,num .free])
def right := view (.atom .right)
def row := view (.atom .row)
def key := view (.atom .key)
def units : Phase → Cursor K → Nat
  | .key _, x => Request.queryWork x.v.right x.item
  | _, _ => 0
def values (k : Phase) (x : Cursor K) : Env Mark Data where
  scalar
    | .mask => mask x.v.left.cap | .top => x.v.left.top.toUInt64 | .free => x.v.left.links vacant
    | .size => x.v.left.len.toUInt64 | .want => Read.flag x.v.want
    | .remaining => x.remaining.toUInt64 | .fewer => (x.remaining-1).toUInt64
    | .slot => x.at_.toUInt64 | .next => (x.at_+1).toUInt64
    | .found => Read.flag (includes x.v.right x.item)
  object
    | .key => WordDeque.Resident.value x.item
    | .row => x.v.left.row.storage | .dir => x.v.left.dir.owner | .right => x.v.right.owner
  policy := x.v.policy
  memory _ := x.v.mem
  units := units k x
  saved := x.saved
def env (k) (x : Input K k) := values k x.val
variable (K) in
abbrev world (k) := World.structured (env (K:=K) k)
def frame (out : Slot) : Frame := #[left,right,reg .size,reg .want,out]
def mid (n i : Slot) : Flow.Site Frame Nat :=
  ⟨3,#[left,right,reg .size,reg .want,.vacant,row,n,i,.vacant,.saved 9],0⟩
def site : Phase → Flow.Site Frame Nat
  | .enter => ⟨0,(frame .vacant).enter 5,0⟩
  | _ => mid (reg .remaining) (reg .slot)
def dst : Phase → Flow.Target Frame Nat
  | .enter => .more (mid (reg .size) (lit 0))
  | .hole => .more (mid (reg .remaining) (reg .next))
  | .key true => .more (mid (reg .fewer) (reg .next))
  | .key false => .done ⟨true,frame (lit 0),0⟩
  | .done => .done ⟨true,frame (lit 1),0⟩
def answer (x : Cursor K) : Flow.End Slots Memory :=
  ⟨true,x.v.frame (word (Read.flag x.result)),x.v.mem⟩
variable (K) in
def scheme : Flow.Scheme (Input K) Mark Part where
  world := world K
  site := site
  result _ x := answer x.val
  potential k x := x.val.budget+(if k=.enter then 2 else 1)
  target := dst
private theorem policy (x : Cursor K) : (scheme K).invariant.policy (node x)=x.v.policy := by
  unfold node; split <;> first | rfl | split <;> rfl
private theorem result (x : Cursor K) : (scheme K).invariant.result (node x)=answer x := by
  unfold node; split <;> first | rfl | split <;> rfl
private theorem cost (x : Cursor K) : (scheme K).invariant.potential (node x)=x.budget+1 := by
  unfold node; split <;> first | rfl | split <;> rfl
private theorem state (x : Cursor K) :
    (scheme K).invariant.state (node x)=(mid (reg .remaining) (reg .slot)).eval (values .done x).structured := by
  unfold node; split <;> first | rfl | split <;> rfl
private theorem render (x y : Cursor K) (n : Mark) (i : Number Mark) (s) (eq : y.v=x.v) (save : y.saved=s)
    (len : y.remaining.toUInt64=(values k x).scalar n)
    (pos : y.at_.toUInt64=(values k x).number i) :
    (scheme K).invariant.state (node y) = (mid (reg n) (.word i)).eval ((values k x).structured.withSaved s) := by
  rw [state]
  cases i <;> simp only [Flow.Site.eval,mid,Env.slots,List.map_toArray,List.map_cons,List.map_nil,Env.value,reg,Env.number,
    values,Env.structured,Env.withSaved,left,right,row,view,num,Payload.value,eq,save,len,pos] <;> rfl

variable {x : Cursor K}
private theorem budgetHole (h : claim x .hole) (s) : x.budget=(x.next s).budget+1 := by
  unfold Cursor.budget
  rw [Cursor.split h.1 s,Cursor.hole h.1 h.2 s,List.length_cons]
  simp only [Cursor.next]; omega

private theorem budgetKey (h : claim x (.key b)) (s) :
    x.budget=(x.next s).budget+1+Request.queryWork x.v.right x.item := by
  unfold Cursor.budget
  rw [Cursor.split h.1 s,Cursor.found h.1 h.2.1 s,List.length_cons]
  simp only [probes,List.map_cons,List.sum_cons,Cursor.next]; omega

private theorem keyResult (h : claim x (.key b)) (s) :
    x.result=(b && (x.next s).result) := by
  unfold Cursor.result
  rw [Cursor.found h.1 h.2.1 s,List.all_cons,h.2.2]
  rfl

theorem sound : (scheme K).soundFor true := by
  intro k item s
  let x := item.val
  have h : claim x k := item.property
  change (scheme K).invariant.progress ⟨k,item⟩ (units k x) ((dst k).destination true (world K k item) s)
  cases k with
  | enter =>
    let y := {x with saved:=s}
    have start : x.at_=0 := h
    refine ⟨node y,policy y,result y,render x y .size (.lit 0) s rfl rfl ?_ ?_,?_⟩
    · simp only [y,Cursor.remaining,Cursor.keys,Cursor.rest,start,List.drop_zero]; rfl
    · change x.at_.toUInt64 = 0; rw [start]; rfl
    · rw [cost]; change 1+(x.budget+1) ≤ x.budget+2; omega
  | done =>
    have done : x.result=true := by
      have z : x.keys=[] := List.eq_nil_of_length_eq_zero h
      simp [Cursor.result,z]
    refine ⟨?_,Nat.le_add_left ..⟩
    change answer x = _; unfold answer; rw [done]; rfl
  | hole =>
    let y := x.next s
    have stay : x.keys=y.keys := Cursor.hole h.1 h.2 s
    have ans : answer y=answer x := by
      unfold answer Cursor.result; rw [stay]; rfl
    refine ⟨node y,policy y,(result y).trans ans,render x y .remaining (.ref .next) s rfl rfl ?_ rfl,?_⟩
    · change y.keys.length.toUInt64=x.keys.length.toUInt64; rw [stay]
    · rw [cost]; change 1+(y.budget+1) ≤ x.budget+1; rw [budgetHole h s]; dsimp only [y];omega
  | key ok =>
    cases ok
    · refine ⟨?_,?_⟩
      · change answer x = _; unfold answer; rw [keyResult h s];rfl
      · change Request.queryWork x.v.right x.item+1 ≤ x.budget+1; rw [budgetKey h s];omega
    · let y := x.next s
      have ans : answer y=answer x := by unfold answer; rw [keyResult h s];rfl
      refine ⟨node y,policy y,(result y).trans ans,render x y .fewer (.ref .next) s rfl rfl ?_ rfl,?_⟩
      · change y.keys.length.toUInt64=(x.keys.length-1).toUInt64
        rw [Cursor.found h.1 h.2.1 s];rfl
      · rw [cost]; change Request.queryWork x.v.right x.item+1+(y.budget+1) ≤ x.budget+1
        rw [budgetKey h s];dsimp only [y];omega
end Vive.Core.Reference.Library.WordSet.Relation.Walk
