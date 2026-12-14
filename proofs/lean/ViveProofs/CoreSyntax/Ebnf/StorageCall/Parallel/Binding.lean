-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.StorageCall.Parallel.Read
import ViveProofs.CoreSyntax.Dispatch.Binding
import ViveProofs.CoreSyntax.Linked.Sites
import Vive.Compiler.Correspondence.Link.Frame

/-! A worker's capture arrives as a structured invocation at
    its designated edge. Only an entirely omitted parallel cut
    uses implicit caller formals. -/
namespace ViveProofs.CoreSyntax.Ebnf.StorageCall.Parallel
open Vive.Core (Proc Line)
open Vive.Source (Invocation)
open Vive.Frontend.Body (parallelCut)

theorem explicit (written : partitioned = true ∨ args ≠ []) :
    parallelCut partitioned args = ⟨some (Dispatch.operands args),Call.grants args⟩ := by
  have use_ : (partitioned || !args.isEmpty) = true := by
    rcases written with rfl | h <;> simp_all
  rw [parallelCut,use_]
  exact Call.explicit args

theorem binding_iff (written : partitioned = true ∨ args ≠ []) :
    (parallelCut partitioned args).bind name locals arity = .ok xs ↔ xs.length = arity ∧ xs = Dispatch.operands args := by
  rw [explicit written,Call.bind_iff]
  simp [eq_comm]

theorem empty_cut (written : partitioned = true ∨ args ≠ []) (empty_ : Call.places args = [] ∨ Call.places args = ["-"]) :
    (parallelCut partitioned args).bind name locals arity = .ok xs ↔ xs = [] ∧ arity = 0 := by
  rw [binding_iff written]
  have none_ : Dispatch.operands args = [] := by
    rcases empty_ with h|h <;> simp [Dispatch.operands,Call.explicitSlots,h]
  rw [none_]
  constructor <;> rintro ⟨rfl,rfl⟩ <;> exact ⟨rfl,rfl⟩

theorem omitted : (parallelCut false []).bind name locals arity = .ok xs ↔
    arity ≤ locals.length ∧ xs = locals.take arity :=
  Dispatch.tail_iff (bad:="")

def Installed (out : Proc) (index : Nat) (call : Invocation) :=
  ∃ row, out.body[index]? = some row ∧ row.content.call? = .ok (some call)

theorem Produced.applied (h : Produced resolve ln p out) (at_ : (p.steps ln.totalFork)[i]? = some (.invoke call)) :
    ∃ row, out.body[p.proc.body.size+i]? = some row ∧ row.content = .invoke call := by
  have index := congrArg (fun xs => xs[p.proc.body.size+i]?) h.content.1
  dsimp only at index
  rw [List.getElem?_append_right (by simp),List.length_map,Array.length_toList,Nat.add_sub_cancel_left,at_,
    List.getElem?_map,Array.getElem?_toList] at index
  exact Option.map_eq_some.mp index

private theorem Resolved.issuer (h : Resolved resolve params ln x row) :
    row.issuedIn = ln.issuers[if x.2 < 2 then 0 else 1]?.join := by
  unfold Resolved at h
  dsimp only at h
  split at h
  · obtain ⟨_,_,rfl⟩ := h; exact Linked.target_issuer ..
  · cases h; exact Linked.target_issuer ..

/-- Both right-worker branches retain the second operand's grant, even
    when its spelling matches the first worker. -/
theorem Produced.issuers (h : Produced resolve ln p out) :
    ((out.body.toList.drop (p.proc.body.size+1)).map Line.issuedIn) =
      [ln.issuers[0]?.join,ln.issuers[1]?.join,ln.issuers[1]?.join] := by
  have route {ws rows} (r : Types.Each (Resolved resolve p.proc.params ln) ws rows) :
      rows.map Line.issuedIn = ws.map (fun x => ln.issuers[if x.2 < 2 then 0 else 1]?.join) := by
    induction r with
    | nil => rfl
    | cons head _ ih => rw [List.map_cons,Resolved.issuer head,ih,List.map_cons]
  obtain ⟨_,ready,rfl⟩ := h
  simp [Plan.emitted,List.drop_append,List.map_drop,route ready,Plan.steps]

theorem Produced.invoked (h : Produced resolve ln p out) (at_ : (p.steps ln.totalFork)[i]? = some (.invoke call)) :
    Installed out (p.proc.body.size+i) call := by
  obtain ⟨row,found,same⟩ := h.applied at_
  exact ⟨row,found,by rw [same]; rfl⟩

theorem Produced.workers (h : Produced resolve ln p out) :
    Installed out (p.proc.body.size+1) (p.leftCall ln.totalFork) ∧
      Installed out (p.proc.body.size+2) (p.rightCall ln.totalFork true) ∧
      Installed out (p.proc.body.size+3) (p.rightCall ln.totalFork false) :=
  ⟨h.invoked rfl,h.invoked rfl,h.invoked rfl⟩

/-- Resolution of a native target changes its name and retains the
    invocation's type suffix, physical binding and branch. -/
theorem retarget (src : (site : Line).content = .invoke call) (target : String) :
    let row := Vive.Core.Check.retargetWorker target site
    let full := target ++ call.target.drop (Vive.Source.Targets.name call.target).length
    row.content.call? = .ok (some {call with target:=full}) ∧ row.resolvedCall = site.resolvedCall ∧ row.grantCut = site.grantCut ∧
      row.issuers = #[] := by
  dsimp only
  simp [Vive.Core.Check.retargetWorker,src,Vive.Source.Targets.mapInstruction,Vive.Source.Targets.mapName,
    Linked.TargetPositions.spelling,Id.run,Vive.Source.Instruction.call?,pure,Except.pure]

def forwarding (target : String) (callee : Proc) : Invocation :=
  ⟨target,⟨some (callee.args.map (·.name)),[]⟩,.branch "ok" "err"⟩

theorem adapter (name target : String) (callee caller : Proc) (line : Line) :
    let p := Vive.Core.Check.providerWorker name target callee caller line
    p.name = name ∧ p.isPrivate = true ∧ p.origin = caller.origin ∧ p.args = callee.args ∧
    p.yes = callee.yes ∧ p.no = callee.no ∧ Installed p 0 (forwarding target callee) ∧
    p.labels = [("ok",1),("err",2)] ∧ p.body[0]?.bind Line.issuedIn = line.issuedIn :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,⟨_,rfl,rfl⟩,rfl,rfl⟩

open Vive.Compiler.Correspondence.Link (SameFrame places_slots) in
theorem adapter_frame (name target : String) (callee caller : Proc) (line : Line) (bare : callee.locals = [])
    (noAliases : callee.valueInputs = []) (noGrants : callee.capabilities = {}) :
    SameFrame (Vive.Core.Check.providerWorker name target callee caller line) callee := by
  refine ⟨rfl,?_,rfl,noGrants.symm,?_⟩
  · rw [places_slots,places_slots]
    simp only [Vive.Core.Check.providerWorker,Proc.slots,Proc.liveOnExit,bare,noAliases]
  · rw [bare]; rfl

end ViveProofs.CoreSyntax.Ebnf.StorageCall.Parallel
