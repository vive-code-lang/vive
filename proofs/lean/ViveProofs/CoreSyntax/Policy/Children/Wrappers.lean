-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ExclusiveSlices.Parameters

/-! Generated slice and resident adapters supply their complete
    formal suffix as structured operands. A name that denotes a
    continuation in source text still selects its original slot. -/
namespace ViveProofs.CoreSyntax.Policy.Children.Wrappers
open Vive.Core ExclusiveSlices
open Result (bind_ok)

def pc : PairForm → Nat
  | .owner .split | .child .split => 3
  | .owner .ranges => 9
  | .child .ranges => 10
  | .owner .window | .child .window => 4

def coordinates (n : Names) : PairForm → List String
  | .owner .split => [n.root,"0",n.cut,n.cut,n.right]
  | .child .split => [n.root,n.first,n.cut,n.first++"_end",n.right]
  | .owner .ranges => [n.root,n.first++"_a",n.cut++"_width",n.first++"_c",n.right++"_width"]
  | .child .ranges => [n.root,n.cut,n.cut++"_width",n.right,n.right++"_width"]
  | .owner .window => [n.root,n.first++"_a",n.first++"_b"]
  | .child .window => [n.root,n.cut,n.first++"_b"]

def Present (n : Names) (d : Proc) (key : String) (k : PairForm) (w : Proc) :=
  let args := (d.args.drop (children d).length).map (·.name)
  w.body[pc k]? = some (wrapperCall d key (coordinates n k ++ args) (.otherwise n.refusal))

def All (n : Names) (d : Proc) (key : String) (ws : List Proc) := ∀ w ∈ ws, ∃ k, Present n d key k w

theorem adapters (ok : lowerProc records scope ids edits n pairs bound src = .ok group) :
    All n src group.worker.name group.wrappers := by
  cases group_origin ok with
  | ordinary _ _ => simp [All]
  | child _ _ _ inputs =>
    rw [inputs.shape]
    simp only [All,List.forall_mem_map]
    intro kind _
    refine ⟨kind,?_⟩
    cases kind <;> cases ‹PairKind› <;> rfl

def editPC : EditOwner → Nat
  | .buffer | .child | .ownedArray _ => 4
  | .view | .slots => 1
  | .array _ | .cell => 3

private theorem called (a : AdapterBody) (d : Proc) :
    (a.lines d)[a.before.length]? = some (wrapperCall d a.target a.args a.edge) := by
  simp [AdapterBody.lines,List.getElem?_append]

theorem editor (ok : editWorker n spelling sym d kind = .ok (out,r)) :
    out.body[editPC kind]? = some (wrapperCall d spelling (d.args.map (·.name)) (.branch "keep_yes" "keep_no")) := by
  obtain ⟨item,extra,_,_,rfl⟩ := edit_installed ok
  have h := called (residentWrapper n spelling sym d kind item extra).1.code d
  cases kind <;> exact h

theorem read (d target names edge) :
    (wrapperCall d target names edge).content.call? = .ok (some ⟨target,⟨some names,[]⟩,edge⟩) := rfl

end ViveProofs.CoreSyntax.Policy.Children.Wrappers
