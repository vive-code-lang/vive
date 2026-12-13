-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ExclusiveSlices.Parameters

/-! Generated slice and resident adapters supply their complete
    formal suffix as structured operands. A name that denotes a
    continuation in source text still selects its original slot. -/
namespace ViveProofs.CoreSyntax.Policy.Children.Wrappers
open Vive.Core ExclusiveSlices
open Result (bind_ok)

inductive Form where
  | split | nested | outer | inner | window | childWindow

def Form.pc : Form → Nat
  | .split | .nested => 3
  | .outer => 1
  | .inner => 10
  | .window | .childWindow => 4

def Form.dest (name : String) : Form → String
  | .outer => name ++ "_ranges_child"
  | _ => name

def Form.coordinates (n : Names) : Form → List String
  | .split => [n.root,"0",n.cut,n.cut,n.right]
  | .nested => [n.root,n.first,n.cut,n.first++"_end",n.right]
  | .outer => [n.root,"0",n.size,n.first++"_a",n.first++"_b",n.first++"_c",n.first++"_e"]
  | .inner => [n.root,n.cut,n.cut++"_width",n.right,n.right++"_width"]
  | .window => [n.root,n.first++"_a",n.first++"_b"]
  | .childWindow => [n.root,n.cut,n.first++"_b"]

def Present (n : Names) (d : Proc) (key : String) (k : Form) (w : Proc) :=
  let args := (d.args.drop (children d).length).map (·.name)
  w.body[k.pc]? = some (wrapperCall d (k.dest key) (k.coordinates n ++ args) (.otherwise n.refusal))

def All (n : Names) (d : Proc) (key : String) (ws : List Proc) := ∀ w ∈ ws, ∃ k, Present n d key k w

theorem adapters (ok : lowerProc records scope ids edits n pairs bound src = .ok group) :
    All n src group.worker.name group.wrappers := by
  cases group_origin ok with
  | ordinary _ _ => simp [All]
  | child _ _ _ inputs =>
    rw [inputs.shape]
    simp only [All,List.forall_mem_map]
    intro kind _
    match kind with
    | .owner .split => exact ⟨.split,rfl⟩
    | .child .split => exact ⟨.nested,rfl⟩
    | .owner .ranges => exact ⟨.outer,rfl⟩
    | .child .ranges => exact ⟨.inner,rfl⟩
    | .owner .window => exact ⟨.window,rfl⟩
    | .child .window => exact ⟨.childWindow,rfl⟩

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
