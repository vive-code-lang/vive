-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Init.Model

/-! Verify the Surface initializer through the selected call
    to the capacity planner and the two-request allocator. -/
namespace Vive.Core.Reference.Library.WordSet.Init

open Adapter
inductive Mark where | need | cap | mask deriving DecidableEq
abbrev Status := Bool × Bool
def classify (r : Request) := (r.choice.ok,Alloc.ok r.alloc)
abbrev Group := Sample classify
private theorem plan (x : Group s) : x.val.choice.ok=s.1 := congrArg Prod.fst x.property
private theorem made (x : Group s) : Alloc.ok x.val.alloc=s.2 := congrArg Prod.snd x.property
def values (r : Request) : Env Mark Bool where
  scalar
    | .need => r.need | .cap => r.cap.toUInt64 | .mask => mask r.cap
  object d := if d then r.table.dir.owner else r.table.row.storage
  policy := r.policy
  memory m := if m=0 then r.mem else Alloc.final r.alloc
def env (s : Status) (x : Group s) := values x.val
abbrev world (s) := World.structured (env s)
abbrev Part := Payload Mark Bool
abbrev Slot := Symbol Mark Part
abbrev Frame := Structured Mark Bool
def reg (n : Mark) : Slot := .word (.ref n)
def lit (n : UInt64) : Slot := .word (.lit n)
def atom (b : Bool) : Slot := .object (.atom b)
def owner : Part := .tuple [.atom false,.atom true,.word (.ref .mask),.word (.lit 0),.word (.lit 0)]
def body (yes : Bool) : Part := if yes then .tuple [.word (.lit 0),owner] else .tuple [.word (.lit 1),.word (.lit 0)]
def pat (s : Status) : Pattern Mark Part :=
  ⟨#[reg .need,.vacant],true,#[reg .need,(body (s.1 && s.2)).symbol],if s.1 then 1 else 0⟩
private theorem meaning (s) (x : Group s) : (pat s).eval (world s x)=spec x.val := by
  simp only [spec,Request.output,Request.value,Request.ok,Request.final,plan x,made x]
  obtain ⟨a,b⟩ := s; cases a <;> cases b <;> rfl

private def chooseIn := #[lit 0,reg .need]
private def chooseOut := #[reg .cap,reg .need]
private def choose (c : Growth.Worker p q) (s : Status) : Summary (world s) p (entry (world s) q chooseIn) 0 :=
  ⟨s.1,chooseOut,0,c.cost,false,fun x => by
    have h := c.executes x.val.plan
    have ok : (Growth.spec x.val.plan).ok=s.1 := plan x
    unfold Call.runs at h; rw [ok] at h; exact h,by intro n; contradiction⟩
private def allocIn : Frame := #[.vacant,.vacant,reg .cap,.vacant]
private def allocOut (ok : Bool) := if ok then #[atom false,atom true,reg .cap,reg .mask] else allocIn
private def allocate (c : Alloc.Worker p q) (s : Status) : Summary (world s) p (entry (world s) q allocIn) 0 :=
  ⟨s.2,allocOut s.2,1,c.cost,false,fun x => by
    have h := c.executes x.val.alloc
    unfold Call.runs Alloc.spec Alloc.output at h
    rw [made x] at h
    obtain ⟨a,b⟩ := s; cases b <;> exact h,by intro n; contradiction⟩

private def calls (p : Checked) (s : Status) : Summarize (world s) p := fun q f m => do
  if h : f=chooseIn ∧ m=0 then
    let c ← Growth.raw? p q
    return h.1 ▸ h.2 ▸ choose c s
  if h : f=allocIn ∧ m=0 then
    let c ← Alloc.raw? p q
    return h.1 ▸ h.2 ▸ allocate c s
  none
private def paths (p : Checked) : Cases spec Status Mark Part p where
  all := [(false,false),(false,true),(true,false),(true,true)]
  covers := by rintro ⟨a,b⟩; cases a <;> cases b <;> decide
  classify := classify
  world := world
  pattern := pat
  meaning := meaning
  reader s := {primitive := structured? (env s),worker := calls p s}

def shape (q : CheckedProc) := match q.decl.args.map (fun a => (a.ty,a.live)) with
  | [(.word,true),(.named _ [],false)] => true
  | _ => false
structure Certificate (p : Checked) (q : CheckedProc) where
  shape : shape q
  worker : Implementation spec p q
def certify? (p : Checked) (q : CheckedProc) : Option (Certificate p q) :=
  if h : shape q then ((paths p).certify? q).map (Certificate.mk h) else none

end Vive.Core.Reference.Library.WordSet.Init
