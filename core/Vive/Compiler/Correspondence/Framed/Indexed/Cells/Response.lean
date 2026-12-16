-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Cells.Result
import Vive.Compiler.Correspondence.ProviderEvents
import Vive.Compiler.Correspondence.Framed.Indexed.Run

/-! Execute one lookup to its first refusal or to publication of
    the selected value in the requested slot. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed.Cells
open Core Reference
open Core.Reference.Machine (Span)
open FrameOccupancy
local instance : ByteOrigin.Measure := ByteOrigin.Measure.bytes
variable {g : Checked} {q : CheckedProc} {policy : RunPolicy} {slots : Slots} {m : Memory} {l : Layout} {c : Command}

def Method.count : Method → Nat | .resident _ => 2 | _ => 1

def Command.exit (c : Command) (q : CheckedProc) := match c.method,q.code[(c.method.copySite q c.yes).pc]? with
  | .resident _,some (.step _ y _) => y
  | _,_ => c.yes

def Command.received (c : Command) (l : Layout) (g : Checked) (q : CheckedProc) (policy : RunPolicy)
    (pc : Nat) (slots : Slots) (m : Memory) (item : Reference.Value) :=
  let site := c.method.copySite q c.yes
  let result := published c.method l slots item site.ended
  liveAt result l.dst = .ok item ∧ ∀ ks, Span g policy (site.steps + c.method.count)
    (.next ⟨q,pc,slots⟩ ks m) (.next ⟨q,c.exit q,result⟩ ks m)

def Command.declined (c : Command) (g : Checked) (q : CheckedProc) (policy : RunPolicy)
    (pc : Nat) (slots : Slots) (m : Memory) :=
  ∀ ks, Machine.advance g policy ⟨q,pc,slots⟩ ks m = .ok (.next ⟨q,c.no,slots⟩ ks m)

private theorem set (bound : dst < slots.size) :
    liveAt (slots.set! dst (some item)) dst = .ok item := by
  simp [liveAt,Array.set!_eq_setIfInBounds,bound]

private theorem copied (src : liveAt slots loan = .ok (.reference v)) :
    runOp policy slots m (clone dst loan) = .ok ⟨true,slots.set! dst (some v),m⟩ := by
  simp [clone,runOp,Reference.scalarResult,readPlace,readRoot,src,readFields,bind,Except.bind,pure,Except.pure]

private theorem code_at (known : operation? q i = some op) : ∃ y n, q.code[i]? = some (.step op y n) := by
  unfold operation? at known
  split at known
  · cases known; exact ⟨_,_,by assumption⟩
  · contradiction

private theorem release (loan y : Nat) (slots : Slots) :
    let site := (Method.resident loan).copySite q y
    Span g policy site.steps (.next ⟨q,y,slots⟩ ks m) (.next ⟨q,site.pc,moveArgs slots site.ended⟩ ks m) := by
  unfold Method.copySite
  split
  · rename_i ids next no eq
    exact .next (Frame.Order.proceed (f:=⟨q,y,slots⟩) eq rfl) .nil
  · exact .nil

theorem Code.received (h : Code kind g q l pc c) (width : slots.size = q.decl.slots.length)
    (step : runOp policy slots m (c.op l) = .ok ⟨true,granted c.method l slots v,m⟩) :
    c.received l g q policy pc slots m v := by
  have bound : l.dst < slots.size := width.symm ▸ h.bound
  have got : liveAt (published c.method l slots v (c.method.copySite q c.yes).ended) l.dst = .ok v := by
    cases c.method <;> exact set (by simpa [granted,moveArgs_size] using bound)
  refine ⟨got,?_⟩
  intro ks
  have one := Frame.Order.proceed (p:=g) (ks:=ks) (f:=⟨q,pc,slots⟩) h.step step
  have more := h.copy
  obtain ⟨how,arg,y,n⟩ := c
  cases how with
  | descriptor | view => exact .next one .nil
  | resident loan =>
    obtain ⟨fit,keep,read_⟩ := more
    obtain ⟨dest,_,cp⟩ := code_at read_
    have j : Command.exit ⟨.resident loan,arg,y,n⟩ q = dest := by simp [Command.exit,cp]
    rw [j]
    let site := (Method.resident loan).copySite q y
    let held := granted (.resident loan) l slots v
    have saved : liveAt (moveArgs held site.ended) loan = .ok (.reference v) := by
      have value : liveAt held loan = .ok (.reference v) := set (width.symm ▸ fit)
      simpa [liveAt,moveArgs_slot,site,keep] using value
    have two := Frame.Order.proceed (p:=g) (ks:=ks) (f:=⟨q,site.pc,moveArgs held site.ended⟩) cp
      (copied (policy:=policy) (m:=m) saved)
    exact .next one ((release loan y held).append (.next two .nil))

def Response (c : Command) (l : Layout) (g : Checked) (q : CheckedProc) (policy : RunPolicy)
    (pc : Nat) (slots : Slots) (m : Memory) (parent : Reference.Value) (index : UInt64) :=
  (∃ item, Selects c.method m parent index.toNat item ∧
    runOp policy slots m (c.op l) = .ok ⟨true,granted c.method l slots item,m⟩ ∧ c.received l g q policy pc slots m item) ∨
  (¬Found c.method m parent index.toNat ∧ runOp policy slots m (c.op l) = .ok ⟨false,slots,m⟩ ∧ c.declined g q policy pc slots m)

theorem Response.read (h : Response c l g q policy pc slots m parent i) (select : Selects c.method m parent i.toNat item) :
    c.received l g q policy pc slots m item := by
  rcases h with ⟨_,sel,_,got⟩|⟨missing,_⟩
  · cases sel.unique select; exact got
  · exact (missing ⟨_,select⟩).elim

theorem Response.refusal (h : Response c l g q policy pc slots m parent i) (absent : ¬Found c.method m parent i.toNat) :
    c.declined g q policy pc slots m := by
  rcases h with ⟨_,found,_⟩|⟨_,_,ok⟩
  · exact (absent ⟨_,found⟩).elim
  · exact ok

theorem Code.run (h : Code kind g q l pc c) (seen : Indexed.Views.Seen q policy pc slots)
    (current : ObjectCodec.Current g ⟨q,pc,slots⟩ m)
    (inputs : Composition.Matches g.records args (Composition.factsAt g.records q.decl (states g q) pc) slots) :
    ∃ parent i, liveAt slots l.src = .ok parent ∧ readArg slots l.index.value = .ok i ∧
      Response c l g q policy pc slots m parent i := by
  have width := current.backed.width
  obtain ⟨owner,i,after,val,pos,step,get⟩ := Method.observe (policy:=policy) h.step current inputs (h.ready (inputs.realizes.size_eq.trans width))
  refine ⟨owner,i,val,(seen.same h.input).trans pos,?_⟩
  rcases get with ⟨item,found,rfl⟩|⟨none,rfl⟩
  · exact .inl ⟨item,found,step,h.received width step⟩
  · exact .inr ⟨none,step,fun _ => Frame.Order.proceed (f:=⟨q,pc,slots⟩) h.step step⟩

end Vive.Compiler.Correspondence.Framed.Indexed.Cells
