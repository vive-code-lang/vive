-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Authority
import Vive.Core.Check.Names

/-! In a fork graph without protocol effects, the empty grant
    suffices at every site. Only the linkage and the control-flow
    destinations of calls and forks are required. -/
namespace Vive.Core.Capabilities
open Typing

private abbrev empty := ({} : IR.Grants).model
private abbrev usual := ({} : IR.Grants).callCut

private theorem split_empty : Standard.rules.split usual.model empty = some (empty,empty) := rfl
private theorem join_empty : Standard.rules.join usual.model empty empty = some empty := rfl
private theorem fits : Standard.rules.fits empty empty := Authority.grant_equal.mpr rfl

private theorem unused (no : (g : IR.Grants).used = false) : g = {} := by
  rcases g with ⟨⟨a,b⟩,s,t⟩
  cases a <;> cases b <;> cases s <;> cases t <;> first | rfl | contradiction

private theorem blank (no : (c : IR.CapabilityFrame).used = false) : c = {} := by
  simp only [IR.CapabilityFrame.used,Bool.or_eq_false_iff] at no
  cases c
  obtain ⟨⟨e,y⟩,n⟩ := no
  cases unused e; cases unused y; cases unused n; rfl

private theorem exit (no : d.capabilities = {}) : exits d b = empty := by
  unfold exits
  rw [no]
  cases b <;> rfl

private def NoCut (q : CheckedProc) := ∀ line ∈ q.decl.body.toList, line.grantCut.isNone

private instance : Decidable (NoCut q) := by unfold NoCut; infer_instance

private theorem NoCut.simple (no : NoCut q) (pc : Nat) : cut q pc usual = usual.model := by
  unfold cut
  cases h : q.decl.body[pc]?
  · rfl
  have absent := Option.isNone_iff_eq_none.mp (no _ (Array.mem_toList_iff.mpr (Array.mem_of_getElem? h)))
  simp [absent]

private def claims : Nat → Grants
  | 0 => {}
  | n+1 => (claims n).insert n empty

private theorem at_pc {pc : Nat} (hi : pc < n) : (claims n)[pc]? = some empty := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    by_cases h : n = pc
    · simp [claims,h]
    simp [claims,Std.HashMap.getElem?_insert,h,ih (by omega)]

private theorem arrives (q : CheckedProc) {pc : Nat} (hi : pc < q.code.size) : Arrives q (claims q.code.size) pc empty :=
  ⟨hi,empty,at_pc hi,fits⟩

def ForkTargets (p : Checked) (q : CheckedProc) (s : Parallel.Site) :=
  (p.findProc? s.left.name).isSome ∧ (p.findProc? s.right.name).isSome ∧
    (∀ a b : Bool, s.continuation a b < q.code.size) ∧ s.unstarted < q.code.size

instance : Decidable (ForkTargets p q s) := by unfold ForkTargets; infer_instance

def targets (p : Checked) (q : CheckedProc) (pc : Nat) : Instr → Prop
  | .ret _ | .fault => True
  | .jump dst => dst < q.code.size
  | .step (.protocol _) .. => False
  | .step (.call n ..) y z => (p.findProc? n).isSome ∧ y < q.code.size ∧ z < q.code.size
  | .step .joinStart .. => Found (Parallel.site q pc).toOption (ForkTargets p q)
  | .step op y z => y < q.code.size ∧ (op.canTakeFailure → z < q.code.size)

instance : Decidable (targets p q pc ins) := by unfold targets; split <;> infer_instance

def Neutral (p : Checked) := ∀ q ∈ p.procs,
  q.decl.capabilities.used = false ∧ NoCut q ∧ ∀ loc ∈ q.code.toList.zipIdx, targets p q loc.2 loc.1

instance : Decidable (Neutral p) := by unfold Neutral; infer_instance

private theorem Neutral.callee (ok : Neutral p) (exists_ : (p.findProc? n).isSome) :
    ∃ q, p.findProc? n = some q ∧ q.decl.capabilities = {} := by
  obtain ⟨q,found⟩ := Option.isSome_iff_exists.mp exists_
  exact ⟨q,found,blank (ok _ (findDecl?_member found).1).1⟩

private theorem Neutral.fork (ok : Neutral p) (no : NoCut q) (edges : ForkTargets p q s) :
    Fork p q (claims q.code.size) s empty := by
  obtain ⟨left,l,first⟩ := ok.callee edges.1
  obtain ⟨right,r,second⟩ := ok.callee edges.2.1
  refine ⟨left,l,right,r,?_⟩
  have both : left.decl.capabilities.entry.forkCut right.decl.capabilities.entry = usual := by rw [first,second]; rfl
  simp only [both,no.simple]
  refine ⟨_,split_empty,?_,?_,?_,fun _ => arrives _ edges.2.2.2⟩
  · rw [first]; exact fits
  · rw [second]; exact fits
  intro a b
  rw [exit first,exit second]
  exact ⟨_,join_empty,arrives _ (edges.2.2.1 a b)⟩

private theorem Neutral.step (ok : Neutral p) (cap : q.decl.capabilities = {}) (no : NoCut q)
    (edges : targets p q pc ins) : Authorized p q pc (claims q.code.size) faults empty ins := by
  unfold Authorized
  split
  · rw [exit cap]; exact fits
  · exact fits
  · exact arrives _ edges
  · contradiction
  · rename_i n ts args ws y z
    obtain ⟨target,found,blank_⟩ := ok.callee edges.1
    refine ⟨target,found,?_⟩
    have choose : target.decl.capabilities.entry.callCut = usual := by rw [blank_]
    simp only [choose,no.simple]
    refine ⟨_,split_empty,?_,fun _ => fits,?_,fun _ => arrives _ edges.2.2⟩
    · rw [blank_]; exact fits
    intro b
    rw [exit blank_]
    refine ⟨_,join_empty,?_⟩
    cases b
    · exact arrives _ edges.2.2
    exact arrives _ edges.2.1
  · obtain ⟨site,found,linked⟩ := edges
    exact ⟨site,found,ok.fork no linked⟩
  simp only [targets] at edges
  exact ⟨arrives _ edges.1,fun h => arrives _ (edges.2 h)⟩

theorem Neutral.protocols (ok : Neutral p) (mem : q ∈ p.procs) : ∃ held, Protocols p q held faults := by
  obtain ⟨unused_,cuts,links⟩ := ok _ mem
  have eq := blank unused_
  refine ⟨claims q.code.size,by simp [unused_],fun hi => ?_,?_⟩
  · rw [eq]; exact arrives _ hi
  intro pc bound g get
  have hi := List.mem_range.mp bound
  rw [at_pc hi] at get
  cases List.mem_singleton.mp get
  have at_ := getElem?_pos q.code pc hi
  refine ⟨_,at_,ok.step eq cuts ?_⟩
  exact links (q.code[pc],pc) (List.mem_zipIdx_iff_getElem?.mpr (by simp [hi]))

end Vive.Core.Capabilities
