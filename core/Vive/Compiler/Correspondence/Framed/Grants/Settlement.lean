-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Grants.Entry

/-! At a returning call site identify one grant from the authored
    receiver, its earlier issuance, the prepared frame position,
    and its later restoration before the enclosing return. -/
namespace Vive.Compiler.Correspondence.Framed.Grants
open Core Reference
open Frame.Order (Actual Event Performs Continuation)
variable {inv : Invocation} {p : Frame.Order.Program} {q : CheckedProc} {pc : Nat}
  {x : Bound plan inv p q e input} {args : List Nat} {slots initial : Slots}

theorem Bound.field (x : Bound plan inv p q e input) (written : lexicalPath? p plan.arguments.scope e = some (base,keys)) :
    ∃ owner, Capture.operand p.script base = .ok (.reg owner) ∧ FieldLoan.locate p owner keys (parentAccess e) = .ok (x.slot,x.path) ∧
      ∀ s v, FieldLoan.Follows p s owner keys v (parentAccess e) ↔ readPlace s x.slot x.path = .ok v := by
  have spelling : (receiver p.script plan.arguments.scope e input).name.splitOn "." = base :: keys := by simpa [Receiver.lexical,written] using x.named
  obtain ⟨b,fs,i,terms,origin,path_⟩ := x.origin
  obtain ⟨rfl,rfl⟩ := List.cons.inj (terms.symm.trans spelling)
  exact ⟨i,origin,path_,fun _ _ => FieldLoan.Follows.read path_⟩

def Settled (x : Bound plan inv p q e input) (encoding : Encoding) (policy : RunPolicy)
    (initial before : Slots) (start : List Event) (entry : Nat) (supplied : Slots) (replied events : List Event) :=
  ∃ r : Route, r.slot = x.slot ∧ r.path = x.path ∧ r.target = x.supply.full ∧ r.method.encoding? = some encoding ∧
    r.Issued p.graph q policy initial before start ∧
    let release := r.closing q encoding x.descriptor
    (release.edit → r.toPlace.bare) ∧ release.Occurs p.graph q policy entry supplied replied events

theorem Bound.settled (x : Bound plan inv p q term_ input)
    (encoding : x.supply.method.bind Method.encoding? = some kind)
    (applied : inv.Applied ctx slots name_ ts args ws) (size : initial.size = q.decl.slots.length)
    (run : Actual p.graph q policy initial pc slots log) (site : q.code[pc]? = some (.step (.call name_ ts args ws) yes no))
    (done : Performs p.graph q.decl policy slots (.call name_ ts args ws) sample tag t)
    (tail_ : Continuation p.graph q policy (if tag then yes else no) t (log++[sample]) last out events)
    (ret : q.code[last]? = some (.ret status)) :
    Settled x kind policy initial slots log (if tag then yes else no) t (log++[sample]) events := by
  have here : x.descriptor ∈ args := applied.2.2.1 ▸ List.mem_of_getElem? x.position
  obtain path_ | ⟨_,_,_,eq,_⟩ := x.supply.owner
  case inr =>
    rw [eq] at encoding
    contradiction
  generalize method_eq : x.supply.method = method at encoding path_
  cases path_ with
  | same | bridge => contradiction
  | sibling b =>
    cases part : b.part? <;> cases layout : b.layout <;>
      simp [Siblings.Call.method?,part,Siblings.opening,layout,Method.encoding?] at encoding
  | issued r h src dst held ended =>
    obtain ⟨ok,plain⟩ := ended kind encoding
    exact ⟨r,h,src,dst,encoding,held.issued size run site here,plain,ok.occurs _ here run site done tail_ ret⟩

end Vive.Compiler.Correspondence.Framed.Grants
