-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Compacting.State

/-! Each command acts on one originally selected resident.
    Replacements enter the retained prefix in order. Extraction
    transfers the old value out and leaves the suffix intact. -/
namespace Vive.Core.Reference.Library.Collection

namespace Compacting

inductive Change where | keep | extract | replace (value : Value)
def Change.retained (c : Change) (old : Value) : Option Value := match c with
  | .keep => some old | .extract => none | .replace v => some v
def transform : List Value → List Change → List Value
  | [],_ => []
  | xs,[] => xs
  | x::xs,c::cs => (c.retained x).toList ++ transform xs cs
namespace Scan
def move (s : Scan) (c : Change) := match s.current with
  | some x => s.process (c.retained x)
  | none => s
def final (s : Scan) : List Change → Scan
  | [] => s
  | c::cs => (s.move c).final cs
def observed (s : Scan) : List Change → List Value
  | [] => []
  | c::cs => s.current.toList ++ (s.move c).observed cs
variable (s : Scan)
@[simp] theorem step_kept (hit : s.current=some x) (c) : (s.move c).kept=s.kept++(c.retained x).toList := by
  rw [move,hit]; cases e : c.retained x <;> simp [process,drop,put,e]
@[simp] theorem step_unread (c) : (s.move c).unread=s.unread.tail := by
  unfold move current
  cases h : s.unread with
  | nil => simp [h]
  | cons x xs => cases hc : c.retained x <;> simp [process,drop,put,h,hc]
def attributes := (s.cap,s.suffix,s.mem,s.policy)
theorem step_attrs (c) : (s.move c).attributes=s.attributes := by
  unfold move; split
  · rename_i a h
    unfold process; cases c.retained a <;> rfl
  · rfl
theorem attrs (cmds) : (s.final cmds).attributes=s.attributes := by
  induction cmds generalizing s with
  | nil => rfl
  | cons c cs ih => rw [final,ih,step_attrs]
theorem seen (cmds) : s.observed cmds=s.unread.take cmds.length := by
  induction cmds generalizing s with
  | nil => rfl
  | cons c cs ih =>
    rw [observed,ih,step_unread,current]; cases s.unread <;> simp
theorem remain (cmds) : (s.final cmds).unread=s.unread.drop cmds.length := by
  induction cmds generalizing s with
  | nil => rfl
  | cons c cs ih =>
    rw [final,ih,step_unread]; cases s.unread <;> simp
theorem updated (cmds) : (s.final cmds).contents=s.kept++transform s.unread cmds++s.suffix := by
  induction cmds generalizing s with
  | nil => unfold final contents remaining; cases s.unread <;> simp [transform,List.append_assoc]
  | cons c cs ih =>
    rw [final,ih]
    have unchanged : (s.move c).suffix=s.suffix := congrArg (·.2.1) (step_attrs s c)
    rw [step_unread,unchanged]
    cases h : s.unread
    · have no : s.current=none := by simp [current,h]
      simp [move,no,transform]
    · rename_i x xs
      have hit : s.current=some x := by simp [current,h]
      rw [step_kept s hit]
      simp [transform,List.append_assoc]
theorem finished (cmds) : (s.final cmds).vector=Value.buffer s.cap (s.kept++transform s.unread cmds++s.suffix).toArray := by
  have cap : (s.final cmds).cap=s.cap := congrArg Prod.fst (attrs s cmds)
  rw [vector,cap,updated]
end Scan

theorem preserved (xs : List Value) (n) : transform xs (List.replicate n Change.keep)=xs := by
  induction xs generalizing n with
  | nil => simp [transform]
  | cons x xs ih => cases n <;> simp [List.replicate_succ,transform,Change.retained,ih]
theorem removed (xs : List Value) (n) : transform xs (List.replicate n Change.extract)=xs.drop n := by
  induction xs generalizing n with
  | nil => simp [transform]
  | cons x xs ih => cases n <;> simp [List.replicate_succ,transform,Change.retained,ih]
theorem replacements (xs ys : List Value) :
    transform xs (ys.map Change.replace)=ys.take xs.length ++ xs.drop ys.length := by
  induction xs generalizing ys with
  | nil => simp [transform]
  | cons x xs ih => cases ys <;> simp [transform,Change.retained,ih]
theorem filter (xs : List Value) (p : Value → Bool) :
    transform xs (xs.map (fun x => if p x then .keep else .extract))=xs.filter p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;> simp [transform,h,Change.retained,ih]

end Compacting

end Vive.Core.Reference.Library.Collection
