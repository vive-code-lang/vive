-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ExclusiveSlices
import Vive.Core.Result.Lists

/-! Generated slice and resident adapters supply their complete
    formal suffix as structured operands. A name that denotes a
    continuation in source text still selects its original slot. -/
namespace ViveProofs.CoreSyntax.Policy.Children.Wrappers
open Vive.Core ExclusiveSlices
open Result (bind_ok)

inductive Form where
  | split | nested | outer | inner

def Form.pc : Form → Nat
  | .split | .nested => 3
  | .outer => 1
  | .inner => 10

def Form.dest (name : String) : Form → String
  | .outer => name ++ "_ranges_child"
  | _ => name

def Form.coordinates (n : Names) : Form → List String
  | .split => [n.root,"0",n.cut,n.cut,n.right]
  | .nested => [n.root,n.first,n.cut,n.first++"_end",n.right]
  | .outer => [n.root,"0",n.size,n.first++"_a",n.first++"_b",n.first++"_c",n.first++"_e"]
  | .inner => [n.root,n.cut,n.cut++"_width",n.right,n.right++"_width"]

def Present (n : Names) (d : Proc) (key : String) (k : Form) (w : Proc) :=
  let args := (d.args.drop (children d).length).map (·.name)
  w.body[k.pc]? = some (wrapperCall d (k.dest key) (k.coordinates n ++ args) (.otherwise n.refusal))

def All (n : Names) (d : Proc) (key : String) (ws : List Proc) := ∀ w ∈ ws, ∃ k, Present n d key k w

private theorem ranges (flag : Bool) (out : Present n d key .outer a) (inside : Present n d key .inner b) :
    All n d key (if flag then [a,b] else []) := by
  cases flag <;> simp [All]
  exact ⟨⟨.outer,out⟩,⟨.inner,inside⟩⟩

private theorem add (h : Present n d key kind w) (ws : All n d key xs) : All n d key (w::xs) :=
  List.forall_mem_cons.mpr ⟨⟨kind,h⟩,ws⟩

private theorem workerName {test : Bool}
    (h : (if test then Check.atSource loc (ValueInputs.addGenerated d names) else pure d) = .ok r) :
    r.name = d.name := by
  split at h
  · obtain ⟨⟨_,_⟩,_,run⟩ := bind_ok (Result.of_mapError h)
    cases Except.ok.inj run; rfl
  · cases Except.ok.inj h; rfl

private theorem branch {test : Prop} [Decidable test] {a b : Result α}
    (ok : (if test then a else b) = .ok v) : test ∧ a = .ok v ∨ ¬test ∧ b = .ok v := by
  split at ok <;> simp_all

theorem adapters (ok : lowerProc records scope ids edits n pairs bound src = .ok group) :
    All n src group.worker.name group.wrappers := by
  unfold lowerProc at ok
  rcases branch ok with ⟨_,ok⟩ | ⟨_,ok⟩ <;> try contradiction
  obtain ⟨_,_,ok⟩ := bind_ok ok
  obtain ⟨_,_,ok⟩ := bind_ok ok
  rcases branch ok with ⟨_,ok⟩ | ⟨_,ok⟩
  · obtain ⟨_,_,ok⟩ := bind_ok ok
    cases Except.ok.inj ok; simp [All]
  rcases branch ok with ⟨_,ok⟩ | ⟨_,ok⟩ <;> try contradiction
  obtain ⟨_,_,ok⟩ := bind_ok ok
  split at ok <;> try contradiction
  obtain ⟨_,_,ok⟩ := bind_ok ok
  obtain ⟨_,_,ok⟩ := bind_ok ok
  split at ok <;> try contradiction
  obtain ⟨_,_,ok⟩ := bind_ok ok
  obtain ⟨worker,wrap,ok⟩ := bind_ok ok
  have name := workerName wrap
  dsimp only at name
  obtain ⟨_,_,ok⟩ := bind_ok ok
  rcases branch ok with ⟨_,ok⟩ | ⟨_,ok⟩
  · cases Except.ok.inj ok; simp [All]
  obtain ⟨_,_,ok⟩ := bind_ok ok
  rcases branch ok with ⟨_,ok⟩ | ⟨_,ok⟩ <;> cases Except.ok.inj ok
  all_goals
    change All n src worker.name _
    rw [name]
    apply add (kind:=.split) <;> try rfl
  · apply ranges <;> rfl
  · apply add (kind:=.nested) <;> try rfl
    apply ranges <;> rfl

def editPC : EditOwner → Nat
  | .buffer | .child | .ownedArray _ => 4
  | .view | .slots => 1
  | .array _ | .cell => 3

private theorem beforeTail {xs ys : Array Line} {i : Nat} (h : xs[i]? = some call) :
    (xs ++ ys)[i]? = some call := by
  rw [Array.getElem?_append_left (Array.getElem?_eq_some_iff.mp h).choose]
  exact h

theorem editor (ok : editWorker n spelling sym d kind = .ok (out,r)) :
    out.body[editPC kind]? = some (wrapperCall d spelling (d.args.map (·.name)) (.branch "keep_yes" "keep_no")) := by
  simp only [editWorker,pure_bind] at ok
  split at ok <;> try contradiction
  rename_i item extra eq
  rw [eq]
  rcases branch ok with ⟨_,ok⟩ | ⟨_,ok⟩ <;> try contradiction
  rcases branch ok with ⟨_,ok⟩ | ⟨_,ok⟩ <;> try contradiction
  cases kind <;> cases Except.ok.inj ok
  all_goals
    change ((_ ++ _) : Array Line)[_]? = _
    apply beforeTail
    first | rfl | apply beforeTail; rfl

theorem read (d target names edge) :
    (wrapperCall d target names edge).content.call? = .ok (some ⟨target,⟨some names,[]⟩,edge⟩) := rfl

end ViveProofs.CoreSyntax.Policy.Children.Wrappers
