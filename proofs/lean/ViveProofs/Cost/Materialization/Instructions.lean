-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.KeyRequests.Sites
import Vive.Core.Check.Sharing.Repeated
import Vive.Core.KeyLower.Clone

/-! Feasible source calls have their concrete symbol, and borrowed key readers retain their referent in the body-visible frame. Reification is total on these inputs. -/
namespace ViveProofs.Cost.Materialization

open Vive.Core KeyLower

open Packages.Instances
open KeyRequests (Site SourceType)

theorem snapshot_fresh (d : Proc) (locals : List Slot) :
    snapshotName d locals ∉ (d.slots ++ locals).map (·.name) := by
  let used := Std.HashSet.ofList ((d.slots ++ locals).map (·.name))
  have fresh : snapshotName d locals ∉ used := Vive.Identifier.fresh_unused used.inner '_' _
  simpa [used,Std.HashSet.mem_iff_contains,Std.HashSet.contains_ofList] using fresh

def Symbols (all : List ProcInstance) (named : List (ProcInstance × String)) :=
  ∀ i ∈ all, ∃ n, named.lookup i = some n

def NamesCall (p : Checked) (names : List (ProcInstance × String)) (bs : List (String × Ty)) (n : String) (ts : List Ty) :=
  ∃ target symbol, p.selectMethod (ProcInstance.ofCall n ts bs) = .ok target ∧ names.lookup target = some symbol

theorem call (found : p.instancesFrom roots = .ok all) (names : Symbols all named)
    (inst : i ∈ all) (hit : p.findProc? i.name = some q) (at_ : q.Invokes name ts) :
    NamesCall p named (q.decl.params.zip i.types) name ts := by
  have ok := covers found
  have req : Requested p i (ProcInstance.ofCall name ts (q.decl.params.zip i.types)) := ⟨q,hit,name,ts,at_,rfl⟩
  obtain ⟨t,sel⟩ := (ok.resolved i inst).2 _ req
  obtain ⟨n,sym⟩ := names t (ok.closed _ inst t ⟨_,req,sel⟩)
  exact ⟨t,n,sel,sym⟩

private theorem borrowed (key : Site q (kind,j)) (read : kind.isBorrowedOp) (ok : check raw = .ok p) (member : q ∈ p.procs)
    (vs : List (String × Ty)) : ∃ t, (Check.slotAt (ValueInputs.bodyScope q.decl) j).ty.subst vs = .ref t := by
  have h := (key.typed ok member).1
  change (Check.slotAt q.decl j).ty = if kind.isBorrowedOp then _ else _ at h
  rw [if_pos read] at h
  rw [←Check.indexedSlot,ValueInputs.body_type,Check.indexedSlot,h,Ty.subst]
  exact ⟨_,rfl⟩

def Inputs (p : Checked) (named : List (ProcInstance × String)) (d : Proc) (bs : List (String × Ty)) : Instr → Prop
  | .step (.call n ts ..) .. => NamesCall p named bs n ts
  | .step (.hashRef _ i) .. | .step (.relateRefs _ _ i _) .. => ∃ t, (Check.slotAt d i).ty.subst bs = .ref t
  | _ => True

theorem inputs (src : check raw = .ok p) (found : p.instancesFrom roots = .ok all) (names : Symbols all named)
    (inst : i ∈ all) (hit : p.findProc? i.name = some q) (selected : q.reachable = .ok rows)
    (mem : (ins,pc) ∈ rows) : Inputs p named (ValueInputs.bodyScope q.decl) (q.decl.params.zip i.types) ins := by
  obtain ⟨loc,live,row⟩ := (CheckedProc.reachable_iff selected).mp mem
  unfold Inputs
  split
  · exact call found names inst hit (.inl ⟨loc,pc,_,_,_,_,live,row⟩)
  · exact borrowed (kind:=.hashRef) ⟨loc,pc,_,live,row,rfl⟩ rfl src (findDecl?_member hit).1 _
  · have use (rel : RefRelation) : (Keys.Kind.ofRef rel).isBorrowedOp := by cases rel <;> rfl
    exact borrowed ⟨loc,pc,_,live,row,rfl⟩ (use _) src (findDecl?_member hit).1 _
  trivial

/-- Reification constructs rows for the concrete checker. An unresolved
    integer endpoint stays symbolic. Admission still requires an integer
    destination under `CoreSyntax.StorageOp.Integer.result_iff`. -/
theorem reifies (ready : Inputs p named d bs ins) :
    ∃ emitted, reifyInstruction (.build p named key) d bs locals line ins more = .ok emitted := by
  unfold reifyInstruction
  dsimp only
  split <;> try exact ⟨_,rfl⟩
  split
  · obtain ⟨target,sym,chosen,lookup⟩ := ready
    simp only [chosen,bind,Except.bind,InstanceNames.lookup_build,lookup]
    exact ⟨_,rfl⟩
  all_goals first
    | exact ⟨_,rfl⟩
    | (obtain ⟨t,read⟩ := ready; rw [read]; repeat' first | exact ⟨_,rfl⟩ | split)
    | (repeat' first | exact ⟨_,rfl⟩ | split)

end ViveProofs.Cost.Materialization
