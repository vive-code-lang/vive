-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Frame

/-! Unpacking a checked, one-field loan such as a validated key transfers
    the exact member. Its original parent and every other argument survive. -/
namespace Vive.Compiler.Correspondence.Frame
open Core Reference Reference.Machine

private abbrev Transfers (fields : List Port) (src dst parent : Nat) :=
  src ≠ dst ∧ src ≠ parent ∧ dst ≠ parent ∧
  src < fields.length ∧ dst < fields.length ∧ parent < fields.length ∧
  (fields[src]?.bind (·.exact)) = some parent ∧ (fields[dst]?.bind (·.exact)) = some parent ∧
  ∀ j : Fin fields.length, fields[j].yes = if j.val = src then false else if j.val = dst then true else fields[j].entry

structure Unpack (s : Source) (q : CheckedProc) where
  frame : Contract s q
  src : Nat
  dst : Nat
  parent : Nat
  yes : Nat
  no : Nat
  transfer : Transfers frame.authored src dst parent
  fetch : q.code[0]? = some (.step (.unpack src [dst]) yes no)
  next : q.code[yes]? = some (.ret true)

def unpack? (s : Source) (q : CheckedProc) : Option (Unpack s q) := do
  let frame ← (contract s q).toOption
  match site : (q.code[0]? : Option Instr) with
  | some (.step (.unpack src [dst]) yes no) =>
    let parent ← frame.authored[src]?.bind (·.exact)
    if h : Transfers frame.authored src dst parent ∧ q.code[yes]? = some (.ret true)
    then some ⟨frame,src,dst,parent,yes,no,h.1,site,h.2⟩
    else none
  | _ => none

theorem Unpack.run (cert : Unpack s q)
    (count : args.size = cert.frame.authored.length)
    (held : args[cert.src]? = some (some (.record [child])))
    (live : ∀ (i : Nat) port, cert.frame.authored[i]? = some port → args[i]?.join.isSome = port.entry) :
    ∃ out, exec graph policy (fuel+2) (Reference.Machine.frame q args) [] m = .ok (.returned true out,m) ∧
      out[cert.src]? = some none ∧ out[cert.dst]? = some (some child) ∧
      out[cert.parent]? = args[cert.parent]? ∧
      cert.frame.authored[cert.src]?.bind (·.exact) = some cert.parent ∧
      cert.frame.authored[cert.dst]?.bind (·.exact) = some cert.parent ∧
      ∀ (i : Nat) port, cert.frame.authored[i]? = some port → out[i]?.join.isSome = port.yes := by
  obtain ⟨apart,srcParent,dstParent,srcIn,dstIn,inside,left,right,exits⟩ := cert.transfer
  let original := entrySlots q args
  let out := (original.set! cert.src none).set! cert.dst (some child)
  have field {i : Nat} (h : i < cert.frame.authored.length) : original[i]? = args[i]? := by
    unfold original entrySlots
    rw [Array.getElem?_append_left (by omega)]
  have read : liveAt original cert.src = .ok (.record [child]) := by simp [liveAt,field srcIn,held]
  have extent : cert.frame.authored.length ≤ original.size := by simp [original, entrySlots, count]
  have moved : out[cert.dst]? = some (some child) := by
    have : cert.dst < original.size := by omega
    simp [out,Array.set!_eq_setIfInBounds,this]
  have empty : out[cert.src]? = some none := by
    have : cert.src < original.size := by omega
    simp [out,Array.set!_eq_setIfInBounds,apart.symm,this]
  have other {i : Nat} (h : i < cert.frame.authored.length) (a : cert.src ≠ i) (b : cert.dst ≠ i) :
      out[i]? = args[i]? := by simpa [out,Array.set!_eq_setIfInBounds,a,b] using field h
  refine ⟨out,?_,empty,moved,other inside srcParent dstParent,left,right,?_⟩
  · have take : runOp policy original m (.unpack cert.src [cert.dst]) = .ok ⟨true,out,m⟩ := by
      simp [runOp,read,bind,Except.bind,pure,Except.pure,out]
    change exec graph policy (fuel+1+1) ⟨q,0,original⟩ [] m = _
    simp [exec,advance,cert.fetch,take,cert.next,bind,Except.bind,pure,Except.pure]
  · intro i f hi
    obtain ⟨bound,rfl⟩ := List.getElem?_eq_some_iff.mp hi
    have expected := exits ⟨i,bound⟩
    simp only [Fin.getElem_fin] at expected
    rw [expected]
    split
    · subst i; simp [empty]
    split
    · subst i; simp [moved]
    rw [other bound (by omega) (by omega)]
    exact live i _ hi

end Vive.Compiler.Correspondence.Frame
