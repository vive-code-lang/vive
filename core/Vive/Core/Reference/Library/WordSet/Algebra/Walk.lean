-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Algebra.Result
import Vive.Core.Reference.Library.Adapter.Flow.Reader

/-! Unpacking preserves the active set, the other set and the operation.
    At each visit, membership in the other set determines the next path. -/
namespace Vive.Core.Reference.Library.WordSet.Algebra.Walk
open Adapter
variable {K : Type} [Key K] [QueryKey K] [DecidableEq K]
inductive Phase where | enter | visit (mode : Mode) (found : Option Bool)
  deriving DecidableEq
def phases := Phase.enter :: [Mode.union,.intersection,.difference,.symmetric,.right].flatMap
  fun m => [Phase.visit m none,.visit m (some true),.visit m (some false)]
theorem covers (k) : k∈phases := by
  cases k with
  | enter => decide
  | visit m b => cases b <;> cases m <;> simp [phases]

def response (x : Cursor K) := if x.live then some (Relation.includes x.right x.item) else none
def claim (x : Cursor K) : Phase → Prop
  | .enter => True
  | .visit m b => x.mode=m ∧ response x=b
variable (K) in
abbrev Input (k : Phase) := {x : Cursor K × Slots // claim x.1 k}
def entered (x : Cursor K) : Sigma (Input K) := ⟨.enter,(x,#[]),trivial⟩
def node (x : Cursor K) (s : Slots) : Sigma (Input K) := ⟨.visit x.mode (response x),(x,s),rfl,rfl⟩
theorem hit {x : Cursor K} (h : response x=some b) : x.live ∧ Relation.includes x.right x.item=b := by
  unfold response at h;split at h <;> simp_all
theorem miss {x : Cursor K} (h : response x=none) : ¬x.live := by simpa [response] using h

inductive Mark where | offset | next | slot | mode deriving DecidableEq
inductive Data where | active | other | hole | key deriving DecidableEq
abbrev Part := Payload Mark Data
abbrev Frame := Structured Mark Data
def owner : Part := .atom .active
def other : Part := .atom .other
def held : Part := .tuple [.atom .hole,.word (.ref .slot),.atom .key]
def cursor (k : Mark) : Part := .tuple [owner,.word (.ref k)]
def fresh : Part := .tuple [other,.word (.lit 0)]
def pack (a : Part) (m : Number Mark) := (Payload.tuple [a,other,.word m]).symbol
def env (k : Phase) (w : Input K k) : Env Mark Data :=
  let x := w.val.1
  {scalar
    | .offset => x.pos.toUInt64 | .next => x.stop.toUInt64 | .slot => (x.stop-1).toUInt64 | .mode => x.mode.code
   object
    | .active => x.source.t.owner | .other => x.right.owner
    | .hole => x.source.t.vacated (x.stop-1) | .key => WordDeque.Resident.value x.item
   policy := x.policy, memory _ := x.mem, saved := w.val.2
   units := match k with | .enter => 0 | .visit .. => x.cost}
variable (K) in
abbrev world (k) := World.structured (env (K:=K) k)

def start : Frame := #[pack (cursor .offset) (.ref .mode),.vacant]
def mid (a b : Part) (m : Number Mark) : Flow.Site Frame Nat :=
  ⟨1,#[.vacant,.vacant,a.symbol,b.symbol,.word m,.vacant,.vacant,.vacant,
        .saved 8,.saved 9,.saved 10,.vacant,.vacant,.vacant],0⟩
def site : Phase → Flow.Site Frame Nat
  | .enter => ⟨0,start.enter 12,0⟩
  | .visit m _ => mid (cursor .offset) other (.lit m.code)
def dst : Phase → Flow.Target Frame Nat
  | .enter => .more (mid (cursor .offset) other (.ref .mode))
  | .visit m (some b) =>
    if m.accept b then .done ⟨true,#[.vacant,pack held (.lit m.code)],0⟩
    else .more (mid (cursor .next) other (.lit m.code))
  | .visit m none =>
    if m.both then .more (mid fresh owner (.lit Mode.right.code))
    else .done ⟨false,#[pack (cursor .next) (.lit m.code),.vacant],0⟩

def spec (x : Cursor K) := x.visit.call
def answer (x : Cursor K) : Flow.End Slots Memory := ⟨(spec x).ok,(spec x).out,x.mem⟩
variable (K) in
def scheme : Flow.Scheme (Input K) Mark Part where
  world := world K
  site := site
  result _ x := answer x.val.1
  potential k x := match k with | .enter => 1+x.val.1.run.2 | .visit .. => x.val.1.run.2
  target := dst

def frame (x : Cursor K) (s : Slots) : Flow.Site Slots Memory :=
  ⟨1,#[none,none,some (x.source.t.cursor x.pos.toUInt64),some x.right.owner,some (.word x.mode.code),
    none,none,none,s[8]!,s[9]!,s[10]!,none,none,none],x.mem⟩
private theorem atNode (x : Cursor K) (s) :
    let inv := (scheme K).invariant
    let y := node x s
    inv.policy y=x.policy ∧ inv.result y=answer x ∧ inv.potential y=x.run.2 ∧ inv.state y=frame x s :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem payload {x : Cursor K} (h : x.live) :
    x.source.visit.output=x.source.t.visit (x.stop-1) (WordDeque.Resident.value x.item) := by
  simp only [SetScan.Request.visit,Cursor.physical,Cursor.present h,Cursor.next];rfl
theorem exhausted {x : Cursor K} (h : ¬x.live) :
    x.source.visit.output=x.source.t.cursor x.stop.toUInt64 := by
  simp only [SetScan.Request.visit,Cursor.physical,Cursor.absent h,Cursor.next];rfl

private theorem step {x y : Cursor K} (h : x.again) (eq : x.move=y) (mem : y.mem=x.mem) :
    answer y=answer x ∧ x.cost+1+y.run.2≤x.run.2 := by
  have r : x.run=(y.run.1,x.cost+1+y.run.2) := by rw [Cursor.repeats h,eq]
  simp only [answer,spec,Adapter.Visit.call,Cursor.visit,r,mem,true_and,Nat.le_refl]

theorem sound : (scheme K).soundFor true := by
  intro k v s
  let x := v.val.1
  have h : claim x k := v.property
  change (scheme K).invariant.progress ⟨k,v⟩ _ ((dst k).destination true (world K k v) s)
  cases k with
  | enter =>
    obtain ⟨p,r,c,f⟩ := atNode x s
    refine ⟨node x s,p,r,f,?_⟩
    rw [c];exact Nat.le_refl _
  | visit m b =>
    obtain ⟨mode,e⟩ := h
    cases b with
    | some b =>
      obtain ⟨live,key⟩ := hit e
      have yes : x.accepts x.item=m.accept b := by rw [Cursor.accepts,mode,key]
      simp only [dst];split
      · rename_i keep
        have last : ¬x.again := by simp [Cursor.again,live,yes,keep]
        refine ⟨?_,?_⟩
        · change answer x=_
          simp only [answer,spec,Adapter.Visit.call,Cursor.visit,Cursor.finishes last,Cursor.output,
            live,if_true,payload live,mode];rfl
        · change x.cost+1≤x.run.2;rw [Cursor.finishes last];exact Nat.le_refl _
      · rename_i skip
        have again : x.again := by simp [Cursor.again,live,yes,skip]
        obtain ⟨ok,le⟩ := step (y:=x.advance) again (if_pos live) rfl
        obtain ⟨p,r,c,f⟩ := atNode x.advance s
        refine ⟨node x.advance s,p,r.trans ok,?_,?_⟩
        · rw [f];unfold frame
          rw [show x.advance.mode=m from mode];rfl
        · rw [c];exact le
    | none =>
      have no := miss e
      simp only [dst];split
      · rename_i switch
        have again : x.again := by simp [Cursor.again,no,mode,switch]
        obtain ⟨ok,le⟩ := step (y:=x.turn) again (if_neg no) rfl
        obtain ⟨p,r,c,f⟩ := atNode x.turn s
        refine ⟨node x.turn s,p,r.trans ok,?_,?_⟩
        · rw [f];unfold frame SetScan.Table.cursor
          rw [show x.turn.source.t.owner=x.right.owner from Table.physical_owner x.dst,
            show x.turn.right.owner=x.source.t.owner from (Table.physical_owner x.src).symm]
          rfl
        · rw [c];exact le
      · rename_i end_
        have last : ¬x.again := by simp [Cursor.again,no,mode,end_]
        refine ⟨?_,?_⟩
        · change answer x=_
          simp only [answer,spec,Adapter.Visit.call,Cursor.visit,Cursor.finishes last,Cursor.output,
            Bool.eq_false_iff.mpr no,exhausted no,mode];rfl
        · change x.cost+1≤x.run.2;rw [Cursor.finishes last];exact Nat.le_refl _
end Vive.Core.Reference.Library.WordSet.Algebra.Walk
