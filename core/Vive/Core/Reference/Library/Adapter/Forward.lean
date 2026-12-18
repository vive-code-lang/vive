-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.Contract
import Vive.Core.Reference.Library.Adapter.Visit

/-! Forward an existing worker contract through the caller's actual
    instructions. Stable scalar inputs may pass through fresh snapshots.
    Other fields can be arbitrary residents, loans or vacant slots. -/
namespace Vive.Core.Reference.Library.Adapter

structure Forward where
  width : Nat
  copies : List Nat := []
  total : Bool := false

namespace Forward
abbrev Width (f : I → Call) (n : Nat) := ∀ x, (f x).args.size = n ∧ (f x).out.size = n

private def world (c : Call) : Env Nat Empty where
  scalar i := match c.args[i]! with | some (.word w) => w | _ => 0
  object v := nomatch v
  policy := c.policy
  memory state := if state = 0 then c.initial else c.final
  units := c.units
  saved := c.args ++ c.out

private def slots (l : Forward) (offset : Nat) : Template Nat Empty :=
  Array.ofFn fun (i : Fin l.width) => if i.val ∈ l.copies then .word (.ref i.val) else .saved (offset+i.val)

private def pattern (l : Forward) (hit : Bool) : Pattern Nat Empty :=
  ⟨l.slots 0,l.total || hit,l.slots l.width,1⟩

def fits (l : Forward) (c : Call) := (l.pattern c.ok).eval (world c) = c

variable {I K : Type} {spec : I → Call}

private def paths (p : Checked) (all : List K) (covers : ∀ k, k ∈ all)
    (pick : I → K) (pattern : K → Pattern Nat Empty)
    (agrees : ∀ x, (pattern (pick x)).eval (world (spec x)) = spec x) :
    Cases spec K Nat Empty p where
  all := all
  covers := covers
  classify := pick
  world _ x := world (spec x.val)
  pattern := pattern
  meaning k x := by rcases x with ⟨r,h⟩;subst k;exact agrees r
  reader _ := {}

def inspect? (l : Forward) (fits_ : ∀ r, l.fits (spec r))
    (read : ∀ p q, Option (Implementation spec p q)) (p : Checked) (q : CheckedProc) :
    Option (Implementation spec p q) :=
  if h : l.total then
    (paths p [()] (by intro k;cases k;decide) (fun _ => ()) (fun _ => l.pattern true) (fun r => by
      simpa [fits,pattern,h] using fits_ r)).forward? (read p) q
  else
    (paths p [false,true] (by decide) (fun r => (spec r).ok) l.pattern fits_).forward? (read p) q

private def predicate (inputs : Nat) (hit : Bool) : Pattern Nat Empty :=
  let l : Forward := {width := inputs}
  let out := (l.slots (inputs+1)).push (.word (.lit (if hit then 1 else 0)))
  ⟨(l.slots 0).push .vacant,true,out,1⟩

/-- The last slot starts vacant and receives a Boolean. Checking both
    answers lets a caller branch on the result or widen it to a word. -/
def predicate? (inputs : Nat) (hit : I → Bool)
    (agrees : ∀ x, (predicate inputs (hit x)).eval (world (spec x)) = spec x)
    (read : ∀ p q, Option (Implementation spec p q)) (p : Checked) (q : CheckedProc) :=
  (paths p [false,true] (by decide) hit (predicate inputs) agrees).forward? (read p) q

private theorem initial (c : Call) : (world c).slots (slots {width:=c.args.size} 0) = c.args := by
  apply Array.ext (by simp [Env.slots,slots])
  intro i _ h
  simp only [Env.slots,slots,Array.getElem_map,Array.getElem_ofFn,List.not_mem_nil,↓reduceIte,Env.value,world,Nat.zero_add]
  rw [getElem!_pos (c.args ++ c.out) i (by simp;omega),Array.getElem_append_left h]

private theorem final (c : Call) : (world c).slots (slots {width:=c.out.size} c.args.size) = c.out := by
  apply Array.ext (by simp [Env.slots,slots])
  intro i _ h
  simp only [Env.slots,slots,Array.getElem_map,Array.getElem_ofFn,List.not_mem_nil,↓reduceIte,Env.value,world]
  rw [getElem!_pos (c.args ++ c.out) (c.args.size+i) (by simp;omega),
    Array.getElem_append_right (by omega : c.args.size ≤ c.args.size+i)]
  congr 1;omega

theorem ofWidth (size : Width spec n) (x) : fits {width:=n} (spec x) := by
  obtain ⟨args,out⟩ := size x
  have a := initial (spec x)
  have z := final (spec x)
  rw [args] at a
  rw [args,out] at z
  simp only [fits,pattern,Pattern.eval,a,z];rfl

def read? (n : Nat) (size : Width spec n) (read : ∀ p q, Option (Implementation spec p q)) :
    ∀ p q, Option (Implementation spec p q) :=
  inspect? {width:=n} (ofWidth size) read

def total? (n : Nat) (size : Width spec n) (ok : ∀ x, (spec x).ok = true)
    (read : ∀ p q, Option (Implementation spec p q)) : ∀ p q, Option (Implementation spec p q) :=
  inspect? {width:=n,total:=true} (by
    intro r
    have h := ofWidth size r
    unfold fits at h ⊢
    rw [ok r] at h ⊢
    exact h) read

end Forward

def Raw.Contract.forward (c : Raw.Contract) (l : Forward) (h : ∀ x, l.fits (c.spec x)) : Raw.Contract :=
  {c with read? := l.inspect? h c.read?}

def Raw.Contract.forwardWidth (c : Raw.Contract) (n : Nat) (h : Forward.Width c.spec n) :=
  c.forward {width:=n} (Forward.ofWidth h)

end Vive.Core.Reference.Library.Adapter
