-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.SetInto.Reader
import Vive.Core.Reference.Library.WordSet.Clear.Heads
import Vive.Core.Reference.Library.Sparse.Sweep

/-! An empty drain returns both allocations. If it was opened with
    residents the worker clears all directory heads before reuse.
    A set clear first releases the residents in slot order. -/
namespace Vive.Core.Reference.Library.SetInto
open Adapter
structure Drain where
  r : Request
  d : WordSet.Directory
  limit : d.cap≤WordSet.limit
  capacity : r.past+r.rest.length=d.cap
  meta : r.dir=d.owner
  mask : r.mask=WordSet.mask d.cap
  vacant : r.initial==0 → d.owner=(WordSet.Clear.reset d).owner
def Drain.cleared (x : Drain) := (WordSet.Clear.reset x.d).owner
def Drain.owner (x : Drain) := Value.record
  [Sparse.blank x.d.cap,x.cleared,.word x.r.mask,.word 0,.word 0]
def Drain.args (x : Drain) : Slots := #[some x.r.drain,none]
def Drain.finish (x : Drain) : Call :=
  ⟨x.args,x.r.mem,x.r.policy,x.d.cap,!x.r.live,if x.r.live then x.args else #[none,some x.owner],x.r.mem⟩
theorem Drain.empty (x : Drain) (h : x.r.live=false) : x.r.row=Sparse.blank x.d.cap := by
  unfold Request.row;rw [Sparse.done (x.r.vacant h),x.capacity]

def Drain.clear (x : Drain) : Call :=
  let set := Value.record [x.r.row,x.r.dir,.word x.r.mask,.word x.r.top,.word x.r.free]
  let dir := if x.r.live then x.cleared else x.r.dir
  let clean := Value.record [Sparse.blank x.d.cap,dir,.word x.r.mask,.word 0,.word 0]
  ⟨#[some set],x.r.mem,x.r.policy,x.d.cap,true,#[some clean],if x.r.live then Sparse.dispose x.r.rest x.r.mem else x.r.mem⟩

namespace Finish
private abbrev State := Bool × Bool
private def classify (x : Drain) : State := (x.r.live,x.r.initial==0)
private abbrev Input s := Sample classify s
private def env (s : State) (x : Input s) := {values x.val.r 0 #[] x.val.cleared with units:=x.val.d.cap}
private abbrev world s := World.structured (env s)
private def args := frame (drain current .initial) .vacant
private def output (zero : Bool) : Frame :=
  #[.vacant,.object (.tuple [.atom .row,.atom (if zero then .dir else .reset),num .mask,.word (.lit 0),.word (.lit 0)])]
private def pat (s : State) : Pattern Mark Part := ⟨args,!s.1,if s.1 then args else output s.2,0⟩
private theorem live (x : Input s) : x.val.r.live=s.1 := congrArg Prod.fst x.property
private theorem initial (x : Input s) : (x.val.r.initial==0)=s.2 := congrArg Prod.snd x.property
private theorem meaning (s : State) (x : Input s) : (pat s).eval (world s x)=x.val.finish := by
  obtain ⟨l,z⟩:=s
  have ls : x.val.r.live=l := live x
  have zs : (x.val.r.initial==0)=z := initial x
  cases l
  · have row := x.val.empty ls
    cases z
    · simp only [Drain.finish,ls,Drain.owner,←row];rfl
    · have heads : x.val.r.dir=x.val.cleared := x.val.meta.trans (x.val.vacant zs)
      simp only [Drain.finish,ls,Drain.owner,←row,←heads];rfl
  · simp only [Drain.finish,ls];rfl
private def clearPat (s : State) : Pattern Mark Part :=
  let owner (r heads_ : Data) (top free : Part) : Frame :=
    #[.object (.tuple [.atom r,.atom heads_,num .mask,top,free])]
  let zero : Part := .word (.lit 0)
  ⟨owner .row .dir (num .top) (num .free),true,
   if s.1 then owner .blank .reset zero zero else owner .row .dir zero zero,if s.1 then 4 else 0⟩

private theorem cleared (s : State) (x : Input s) : (clearPat s).eval (world s x)=x.val.clear := by
  obtain ⟨l,z⟩:=s
  have ls : x.val.r.live=l := live x
  cases l
  · simp only [Drain.clear,ls,←x.val.empty ls];rfl
  · have width := congrArg Sparse.blank x.val.capacity
    simp only [Drain.clear,ls,←width];rfl

private def sweep (s : State) (c : Sparse.Sweep.Certificate q) :
    Summary (world s) p (entry (world s) q #[obj .row]) 0 :=
  ⟨true,#[obj .blank],4,⟨5,7⟩,false,fun x => by
    let r := x.val.r
    let xs := Sparse.pad r.past r.rest
    have width : xs.length=r.past+r.rest.length := Sparse.length ..
    have input : Sparse.entry 0 xs=r.row := by
      have size : Sparse.count xs=Sparse.count r.rest := by simp [Sparse.count,xs,Sparse.padded]
      simp only [Request.row,Sparse.entry,size]
      simp [Sparse.cells,xs,Sparse.pad]
    have memory : Sparse.dispose xs r.mem=Sparse.dispose r.rest r.mem := by
      simp [Sparse.dispose,xs,Sparse.padded]
    have small : xs.length<2^64 := width.symm ▸ r.fits
    have run := c.sweeps (p:=p) (policy:=r.policy) (m:=r.mem) small
    rw [width,input,memory] at run
    change Returns _ _ (5+7*x.val.d.cap) _ _ _ _ _
    have count : Sparse.count xs ≤ x.val.d.cap := by rw [←x.val.capacity,←width];exact Sparse.width xs
    exact run.extend (by unfold Sparse.cost;omega),by intro h;contradiction⟩

private def marked (d : Data) : Frame := #[obj d,reg .mask]
private def heads (s : State) (m : Nat) (c : WordSet.Clear.Heads.Certificate q) :
    Summary (world s) p (entry (world s) q (marked .dir)) m :=
  ⟨true,marked .reset,m,⟨4,8⟩,false,fun x => by
    let mem := (world s x).memory m
    have run := c.resets (p:=p) (policy:=x.val.r.policy) (m:=mem) x.val.d x.val.limit
    have cost : WordSet.Clear.Heads.cost x.val.d.cap=4+8*x.val.d.cap := by
      unfold WordSet.Clear.Heads.cost WordSet.dirs;omega
    rw [cost] at run
    change Returns p x.val.r.policy (4+8*x.val.d.cap) (Machine.frame q #[some x.val.r.dir,some (.word x.val.r.mask)])
      mem true #[some x.val.cleared,some (.word x.val.r.mask)] mem
    rw [x.val.meta,x.val.mask];exact run,by intro h;contradiction⟩
private def worker [DecidableEq Instr] (p : Checked) (s : State) : Summarize (world s) p := fun q f m => do
  if h : f=marked .dir then
    return h ▸ heads s m (← WordSet.Clear.Heads.certify? q).down
  if h : f=#[obj .row] ∧ m=0 then
    return h.1 ▸ h.2 ▸ sweep s (← Sparse.Sweep.certify? q).down
  none
private def reader [DecidableEq Instr] (p : Checked) (s : State) : Reader (world s) p where
  worker := worker p s
  primitive op f m := match op with
    | .slen n i =>
      if h : f.object? i=some (.atom .row) then
        some ⟨true,f.set! n (reg .len),m,fun x => by
          have src : liveAt ((world s x).slots f) i=.ok x.val.r.row := (world s x).held h
          simp only [runOp,readIndexed,src,Request.row,Sparse.entry,Env.put,bind,Except.bind,pure,Except.pure];rfl⟩
      else none
    | other => structured? (env s) other f m
  compare op a b := match op,a,b with
    | .eq,.ref .len,.lit n => if h : n=0 then
      some ⟨!s.1,fun x => by subst n;exact x.val.r.exhaustion.trans (congrArg Bool.not (live x))⟩ else none
    | .eq,.ref .initial,.lit n => if h : n=0 then some ⟨s.2,fun x => by subst n;exact initial x⟩ else none
    | _,_,_ => none
private def paths [DecidableEq Instr] (p : Checked) : Cases Drain.finish State Mark Part p :=
  ⟨[(true,true),(true,false),(false,true),(false,false)],by rintro ⟨a,b⟩;cases a <;> cases b <;> decide,classify,world,pat,meaning,reader p⟩
def certify? [DecidableEq Instr] (p : Checked) (q : CheckedProc) := (paths p).certify? q
private def clearPaths [DecidableEq Instr] (p : Checked) : Cases Drain.clear State Mark Part p :=
  {paths p with pattern:=clearPat,meaning:=cleared}
def clear? [DecidableEq Instr] (p : Checked) (q : CheckedProc) := (clearPaths p).certify? q
end Finish
end Vive.Core.Reference.Library.SetInto
