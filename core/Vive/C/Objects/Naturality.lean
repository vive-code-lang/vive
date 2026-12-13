-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Execution

namespace Vive.C.Objects
/-- The object semantics is polymorphic in the elements assigned
    by array.fill. Change their representation at the boundary. -/
def Inputs.map (f : α → β) (env : Inputs α) : Inputs β :=
  ⟨env.vars,env.descriptor,env.aggregate,fun p => (env.element p).map f,env.address,env.uninitialized⟩

def Assignment.map (f : α → β) : Assignment α → Assignment β
  | .array xs => .array (xs.map f)
  | .inline bs => .inline bs
  | .descriptor d => .descriptor d

def Exit.map (f : α → β) (out : Exit α) : Exit β :=
  ⟨out.ok,out.target,out.publish.map (Prod.map id (Assignment.map f)),out.regions⟩

private theorem collect (f : α → β) (xs : List Nat) (v : Option α) :
    (xs.mapM fun _ => v.map f) = (xs.mapM fun _ => v).map (List.map f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons,List.mapM_cons,ih]
    cases xs.mapM (fun _ => v) <;> cases v <;> rfl

private theorem pipe (v : Option α) (k : α → Option β) (f : β → γ) :
    (v.bind k).map f = v.bind (fun x => (k x).map f) := by cases v <;> rfl

@[simp] theorem map_word (env : Inputs α) : (env.map f).word e = env.word e := rfl
@[simp] theorem map_bytes (env : Inputs α) : (env.map f).bytes src stage = env.bytes src stage := by cases stage <;> rfl

private theorem window_map (f : α → β) :
    (window mem p v b off n w a elem y z).map (Exit.map f) = window mem p v b off n w a elem y z := by
  simp only [window,bind,pure,pipe]
  cases v.opening b off n w a elem <;> rfl

private theorem project_map (f : α → β) :
    (project mem p v i w tests off n y z).map (Exit.map f) = project mem p v i w tests off n y z := by
  unfold project
  by_cases out : i ≥ v.length
  · simp only [if_pos out]; rfl
  simp only [if_neg out,bind,pure,pipe]
  congr 1
  funext _
  congr 1
  funext _
  congr 1
  funext flag
  cases flag <;> rfl

private theorem read_map (f : α → β) :
    (read mem p v i w moves tests y z scratch).map (Exit.map f) = read mem p v i w moves tests y z scratch := by
  unfold read
  by_cases out : i ≥ v.length
  · simp only [if_pos out]; rfl
  simp only [if_neg out,bind,pure,pipe]
  congr 1
  funext _
  congr 1
  funext _
  congr 1
  funext _
  congr 1
  funext flag
  cases flag <;> rfl

private theorem write_map (f : α → β) :
    (write mem v i w moves src y z).map (Exit.map f) = write mem v i w moves src y z := by
  unfold write
  split <;> simp only [bind,pure,pipe] <;> rfl

theorem Command.natural (env : Inputs α) (cmd : Command) :
    (cmd.exec env mem).map (Exit.map f) = cmd.exec (env.map f) mem := by
  cases cmd with
  | fill dst src n y =>
    simp only [exec,Objects.fill,Inputs.map,bind,collect]
    cases (List.range n).mapM (fun _ => env.element src) <;> rfl
  | reborrow | window | project | read | write =>
    simp only [exec,bind,pipe,window_map,project_map,read_map,write_map,map_word,map_bytes]
    rfl

theorem Exit.empty {x : Exit α} (h : x.map f = ⟨flag,label,none,mem⟩) : x = ⟨flag,label,none,mem⟩ := by
  obtain ⟨ok,target,pub,regions⟩ := x
  cases pub <;> cases h
  rfl

theorem Exit.full {x : Exit α} (h : x.map f = assign mem label p a) :
    ∃ payload, Assignment.map f payload = a ∧ x = assign mem label p payload := by
  obtain ⟨ok,target,pub,regions⟩ := x
  cases pub with
  | none => cases h
  | some pair =>
    obtain ⟨dst,item⟩ := pair
    cases h
    exact ⟨item,rfl,rfl⟩

end Vive.C.Objects
