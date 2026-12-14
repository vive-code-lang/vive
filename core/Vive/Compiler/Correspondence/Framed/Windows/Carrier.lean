-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Grants.Image

/-! A call may use a byte descriptor directly or lend a descriptor
    backed by an octet sequence. In the latter case recover its actual
    issuance and the value of the written carrier at consumption. -/
namespace Vive.Compiler.Correspondence.Framed.Windows
open Core Reference
open Frame.Order (Event Actual Performs)

structure Carrier where
  owner : Nat
  parent : Nat

namespace Carrier
variable {c : Carrier} {start s : Slots} {q : CheckedProc} {pc : Nat}

def route (c : Carrier) (q : CheckedProc) : Grants.Route :=
  let ty := (Check.slotAt q.decl c.owner).ty
  let target := (Check.slotAt q.decl c.parent).ty
  let grant := if ty.sharesOctets target then none else ty.elementLoan? target []
  ⟨⟨c.owner,{},c.owner⟩,c.parent,grant.elim .shared (fun (n,t) => .elements n t)⟩

def Issued (c : Carrier) (g : Checked) (q : CheckedProc) (policy : RunPolicy) (start s : Slots)
    (log : List Event) (view : ByteView) :=
  ∃ pc prior events y n m effect value,
    Actual g q policy start pc prior events ∧ q.code[pc]? = some (.step (c.route q).op y n) ∧
      runOp policy prior m (c.route q).op = .ok effect ∧ (events ++ [.primitive m effect]) <+: log ∧
      liveAt prior c.owner = .ok value ∧ liveAt s c.owner = .ok value ∧
      Grants.Image prior value m (c.route q).method (.byteView view) effect.mem ∧
      liveAt s c.parent = .ok (.byteView view)

def Valid (c : Carrier) (graph : Checked) (q : CheckedProc) :=
  c.owner = c.parent ∨ (c.route q).Valid graph q

def check (c : Carrier) (graph : Checked) (q : CheckedProc) : Result (PLift (c.Valid graph q)) := do
  if same : c.owner = c.parent then return ⟨.inl same⟩
  let some hold := (c.route q).check graph q | throw "the window descriptor does not come from its carrier"
  return ⟨.inr hold.down⟩

theorem Valid.origin {parent : ByteView} (h : c.Valid g q) (size : start.size = q.decl.slots.length)
    (run : Actual g q policy start pc s log) (call : q.code[pc]? = some (.step (.call name ts args ws) y n))
    (takes : c.parent ∈ args) (view : readByteView s c.parent = .ok parent) :
    readByteView s c.owner = .ok parent ∨ c.Issued g q policy start s log parent := by
  rcases h with direct|bound
  · rw [direct]; exact .inl view
  · obtain ⟨at_,prior,events,yes,no,m,e,past,site,ran,ok,prefix_,_,same,desc⟩ :=
      bound.issued size run call takes
    obtain ⟨raw,item,src,image,slot⟩ := (c.route q).method.image ran ok
    have holder : liveAt s c.owner = liveAt prior c.owner := same (.reg _) (.head _)
    have stored : liveAt s c.parent = .ok item := by
      change liveAt s (c.route q).target = _
      rw [desc,slot]
      exact liveAt_set_self (by rw [past.size,size]; exact bound.1) _
    rw [readByteView,stored] at view
    cases item <;> try contradiction
    cases view
    exact .inr ⟨at_,prior,events,yes,no,m,e,raw,past,site,ran,prefix_,src,holder.trans src,image,stored⟩

end Carrier
end Vive.Compiler.Correspondence.Framed.Windows
