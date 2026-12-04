-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Consumption
import Vive.Compiler.Correspondence.Lifetimes
import Vive.Core.Reference.OctetLifetime.Issue

/-! A call may use a byte descriptor directly or lend a descriptor
    backed by dense octets. In the latter case recover its actual
    issuance and the value of the written carrier at consumption. -/
namespace Vive.Compiler.Correspondence.Framed.Windows
open Core Reference
open Frame.Order (Event Actual Performs)

structure Carrier where
  owner : Nat
  parent : Nat

namespace Carrier
variable {c : Carrier} {start s : Slots} {q : CheckedProc} {pc : Nat}

abbrev opens (c : Carrier) (width : Nat) (op : Op) :=
  op = .lendOctets c.parent c.owner ∧ c.parent < width ∧ c.owner ≠ c.parent

def stays (c : Carrier) (op : Op) := Frame.Homes.stable op c.owner && Frame.Homes.stable op c.parent

def flow (c : Carrier) (q : CheckedProc) : Consumer Bool :=
  let size := q.decl.slots.length
  ⟨c.parent,false,fun op _ prev => decide (c.opens size op) || (prev && c.stays op),id⟩

def Issued (c : Carrier) (g : Checked) (q : CheckedProc) (policy : RunPolicy) (start s : Slots)
    (log : List Event) (view : ByteView) :=
  ∃ pc prior events y n m effect value data,
    Actual g q policy start pc prior events ∧ q.code[pc]? = some (.step (.lendOctets c.parent c.owner) y n) ∧
      runOp policy prior m (.lendOctets c.parent c.owner) = .ok effect ∧ (events ++ [.primitive m effect]) <+: log ∧
      liveAt prior c.owner = .ok value ∧ liveAt s c.owner = .ok value ∧ OctetLifetime.Contents value data ∧
      view = ⟨m.regions.size,0,data.size⟩ ∧ effect.mem = {m with regions := m.regions.push data} ∧
      liveAt s c.parent = .ok (.byteView view)

private theorem next (ran : Actual g q policy start pc s log) (hit : q.code[pc]? = some (.step op y n))
    (used : Performs g q.decl policy s op e ok t) (size : s.size = q.decl.slots.length)
    (was : prev = true → ∃ view, c.Issued g q policy start s log view)
    (after_ : (c.flow q).tick op ok prev = true) : ∃ view, c.Issued g q policy start t (log ++ [e]) view := by
  rcases Bool.or_eq_true_iff.mp after_ with issue|kept
  · obtain ⟨rfl,valid,diff⟩ := of_decide_eq_true issue
    have stable := Frame.Lifetime.unchanged (key:=.reg c.owner) used (by
      simp [Frame.Lifetime.stable,Frame.Homes.stable,Range.preservesSlot,Range.writtenSlots,diff,Ne.symm diff])
    cases used with
    | primitive raw =>
      obtain ⟨⟨v,m⟩,get,step⟩ := Result.bind_ok raw
      obtain ⟨value,data,origin,bytes,shape,region⟩ := OctetLifetime.lent get
      cases step
      exact ⟨v,pc,s,log,y,n,_,_,value,data,ran,hit,raw,by simp,origin,stable.trans origin,bytes,shape,region,
        liveAt_set_self (by rwa [size]) _⟩
    | scheduled h => cases h
    | denied no => cases no
  · obtain ⟨current,holds⟩ := Bool.and_eq_true_iff.mp kept
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp holds
    obtain ⟨view,pc_,prior,pref,x,z,m,eff,val,data,seen,place,case_,pre,get,owner,contents,range,mem,parent⟩ := was current
    exact ⟨view,pc_,prior,pref,x,z,m,eff,val,data,seen,place,case_,pre.trans (List.prefix_append ..),get,
      (Frame.Lifetime.unchanged (key:=.reg c.owner) used a).trans owner,contents,range,mem,
      (Frame.Lifetime.unchanged (key:=.reg c.parent) used b).trans parent⟩

private theorem follows (size : start.size = q.decl.slots.length) (run : Actual g q policy start pc s log) :
    ∃ on_, (c.flow q).Seen g q pc on_ ∧ (on_ = true → ∃ view, c.Issued g q policy start s log view) := by
  induction run with
  | start => exact ⟨false,Consumer.Seen.initial,by simp⟩
  | jump _ hit ih =>
    obtain ⟨_,path_,seen⟩ := ih
    exact ⟨_,path_.jump hit,seen⟩
  | act prior hit use_ ih =>
    obtain ⟨_,trace,seen⟩ := ih
    exact ⟨_,trace.act hit use_,next prior hit use_ (prior.size.trans size) seen⟩
  | localTransfer _ no => contradiction

def Valid (c : Carrier) (graph : Checked) (q : CheckedProc) :=
  c.owner = c.parent ∨ (c.flow q).Valid graph q

def check (c : Carrier) (graph : Checked) (q : CheckedProc) : Result (PLift (c.Valid graph q)) := do
  if same : c.owner = c.parent then return ⟨.inl same⟩
  let hold ← (c.flow q).check graph q "the window descriptor does not come from its carrier"
  return ⟨.inr hold.down⟩

theorem Valid.origin {parent : ByteView} (h : c.Valid g q) (size : start.size = q.decl.slots.length)
    (run : Actual g q policy start pc s log) (call : q.code[pc]? = some (.step (.call name ts args ws) y n))
    (takes : c.parent ∈ args) (view : readByteView s c.parent = .ok parent) :
    readByteView s c.owner = .ok parent ∨ c.Issued g q policy start s log parent := by
  rcases h with direct|bound
  · rw [direct]; exact .inl view
  · obtain ⟨mode,seen,get⟩ := follows (c:=c) size run
    obtain ⟨v,issued⟩ := get (bound.accepts seen call takes)
    have eq : readByteView s c.parent = .ok v := by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,stored⟩ := issued
      rw [readByteView,stored]; rfl
    cases Except.ok.inj (view.symm.trans eq)
    exact .inr issued

end Carrier
end Vive.Compiler.Correspondence.Framed.Windows
