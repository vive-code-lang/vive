-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.KeyLower.Clone

/-! VC-018. A specialized declaration is rechecked in blocks. Each
    block has one source PC and the generated row range of the key
    instruction reified at that PC, including its optional snapshot. -/
namespace ViveProofs.Diagnostics.Clone
open Vive.Core KeyLower
open Vive.Source (Instruction)

abbrev Emit := List Slot → Line → Instr → List (Instr × Nat) → Result (List Instruction × Option (Slot × String))

def snapshot (line : Line) (temp : Slot × String) : Line :=
  {line with content := .text ["set",temp.1.name,temp.2], keySnapshot := true, resolvedCall := none}

def written (leaves : Thunk (Std.HashSet String)) (bs : List (String × Ty)) (line : Line) (content : Instruction) : Line :=
  let resolvedCall := match content with
    | .invoke _ | .text ("call" :: _) => some []
    | .text (op :: _) =>
      if (Vive.Source.LayoutQuery.fromOp? op).isSome then
        line.resolvedCall.map fun ts => ts.map (·.subst bs)
      else none
    | _ => none
  let source := match content with
    | .invoke call => if !line.issuers.isEmpty && leaves.get.contains call.target then line.issuers else #[]
    | _ => #[]
  {line with content,resolvedCall,issuers := source}

def segment (leaves : Thunk (Std.HashSet String)) (bs : List (String × Ty)) (line : Line) (instructions : List Instruction) (extra : Option (Slot × String)) :=
  extra.toList.map (snapshot line) ++ instructions.map (written leaves bs line)

def extend (locals : List Slot) (extra : Option (Slot × String)) :=
  locals ++ extra.toList.map Prod.fst

theorem inherits {line : Line} (row : l ∈ segment leaves bs line instructions extra) : l.location = line.location := by
  rcases List.mem_append.mp row with left|right
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp left
    rfl
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp right
    rfl

/-- The original PC stream, local-slot supply and next output index
    determine the complete labeled stream of reified source rows. -/
inductive Blocks (leaves : Thunk (Std.HashSet String)) (src : Array Line) (bs : List (String × Ty)) (emit : Emit) : List (Instr × Nat) → List Slot → Nat →
    List Slot → List (String × Nat) → List Line → Prop where
  | nil : Blocks leaves src bs emit [] locals start locals [] []
  | cons (made : emit locals src[pc]! ins rest = .ok (code,extra))
      (later : Blocks leaves src bs emit rest (extend locals extra) (start + (segment leaves bs src[pc]! code extra).length)
        final labels rows) :
      Blocks leaves src bs emit ((ins,pc)::rest) locals start final ((blockName pc,start)::labels)
        (segment leaves bs src[pc]! code extra ++ rows)

private theorem pushed {xs : List Instruction} {rows : Array Line}
    (ran : forIn xs rows (fun x out => (pure (ForInStep.yield (out.push (written leaves bs line x))) : Result _)) = .ok final) :
    final.toList = rows.toList ++ xs.map (written leaves bs line) := by
  induction xs generalizing rows with
  | nil => cases ran; simp
  | cons x xs ih =>
    rw [List.forIn_cons,pure_bind] at ran
    rw [ih ran]
    simp

private theorem advance {d : Proc} {emit : Emit}
    (out : clone.visit d bs emit leaves ((ins,pc)::rest) locals labels prior = .ok result) :
    ∃ code extra body, emit locals d.body[pc]! ins rest = .ok (code,extra) ∧
      body.toList = prior.toList ++ segment leaves bs d.body[pc]! code extra ∧
      clone.visit d bs emit leaves rest (extend locals extra) ((blockName pc,prior.size)::labels) body = .ok result := by
  rw [clone.visit] at out
  obtain ⟨⟨code,extra⟩,got,out⟩ := Result.bind_ok out
  refine ⟨code,extra,?_⟩
  cases extra with
  | none =>
    simp only [pure_bind] at out
    obtain ⟨body,emit_,out⟩ := Result.bind_ok out
    refine ⟨body,got,?_,by simpa [extend] using out⟩
    simpa [segment] using (pushed (leaves := leaves) (bs := bs) (line := d.body[pc]!) emit_)
  | some temp =>
    obtain ⟨name,source⟩ := temp
    simp only [pure_bind] at out
    obtain ⟨body,emit_,out⟩ := Result.bind_ok out
    refine ⟨body,got,?_,by simpa [extend] using out⟩
    simpa [segment,snapshot] using (pushed (leaves := leaves) (bs := bs) (line := d.body[pc]!) emit_)

theorem expand {d : Proc} {emit : Emit}
    (out : clone.visit d bs emit leaves pending locals labels body = .ok (final,names,stream)) :
    ∃ starts rows, names = labels.reverse ++ starts ∧ stream.toList = body.toList ++ rows ∧
      Blocks leaves d.body bs emit pending locals body.size final starts rows := by
  induction pending generalizing locals labels body with
  | nil =>
    change Except.ok (locals,labels.reverse,body) = Except.ok (final,names,stream) at out
    cases out
    exact ⟨[],[],by simp,by simp,.nil⟩
  | cons pair rest ih =>
    obtain ⟨ins,pc⟩ := pair
    obtain ⟨code,extra,after,entered,added,out⟩ := advance out
    obtain ⟨labels',rows',names_,stream_,cert⟩ := ih out
    let pieces := segment leaves bs d.body[pc]! code extra
    have size_ : after.size = body.size + pieces.length := by
      have := congrArg List.length added
      simpa [pieces] using this
    rw [size_] at cert
    exact ⟨(blockName pc,body.size)::labels',pieces ++ rows',by simp [names_],by simp [stream_,added,pieces],
      .cons entered cert⟩

end ViveProofs.Diagnostics.Clone
