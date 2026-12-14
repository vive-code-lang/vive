-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.Visit

/-! A worker with a fixed physical arity can be called from a differently
    named procedure. Keep its input and output slots symbolic and require
    the caller to propagate both exits and the complete final memory. -/
namespace Vive.Core.Reference.Library.Adapter
namespace Forward
abbrev Width (f : I → Call) (n : Nat) :=
  ∀ x, (f x).args.size = n ∧ (f x).out.size = n

private def frame (offset n : Nat) : Template Unit Unit :=
  Array.ofFn fun (i : Fin n) => .saved (offset+i.val)

private def world (c : Call) : Env Unit Unit :=
  { scalar _ := 0, object _ := .word 0, saved := c.args ++ c.out,
    policy := c.policy, memory m := if m=0 then c.initial else c.final, units := c.units }

private theorem initial (c : Call) : (world c).slots (frame 0 c.args.size) = c.args := by
  apply Array.ext (by simp [Env.slots,frame])
  intro i _ h
  simp only [Env.slots,frame,Array.getElem_map,Array.getElem_ofFn,Env.value,world,Nat.zero_add]
  rw [getElem!_pos (c.args ++ c.out) i (by simp;omega),Array.getElem_append_left h]

private theorem final (c : Call) : (world c).slots (frame c.args.size c.out.size) = c.out := by
  apply Array.ext (by simp [Env.slots,frame])
  intro i _ h
  simp only [Env.slots,frame,Array.getElem_map,Array.getElem_ofFn,Env.value,world]
  rw [getElem!_pos (c.args ++ c.out) (c.args.size+i) (by simp;omega),
    Array.getElem_append_right (by omega : c.args.size ≤ c.args.size+i)]
  congr 1;omega

variable {I K : Type} {spec : I → Call}
private def paths (p : Checked) (size : Width spec n) (all : List K) (covers : ∀ k, k ∈ all)
    (pick : I → K) (exit : K → Bool) (agrees : ∀ x, exit (pick x) = (spec x).ok) :
    Cases spec K Unit Unit p where
  all := all
  covers := covers
  classify := pick
  world _ x := world (spec x.val)
  pattern k := ⟨frame 0 n,exit k,frame n n,1⟩
  meaning b x := by
    obtain ⟨args,out⟩ := size x.val
    have a := initial (spec x.val)
    have z := final (spec x.val)
    rw [args] at a
    rw [args,out] at z
    simp only [Pattern.eval,a,z,←x.property,agrees]
    rfl
  reader _ := {}

def read? (n : Nat) (size : Width spec n)
    (read : ∀ p q, Option (Implementation spec p q)) (p : Checked) (q : CheckedProc) :
    Option (Implementation spec p q) :=
  (paths p size [false,true] (by intro b;cases b <;> decide)
    (fun x => (spec x).ok) id (fun _ => rfl)).forward? (read p) q

def total? (n : Nat) (size : Width spec n) (ok : ∀ x, (spec x).ok = true)
    (read : ∀ p q, Option (Implementation spec p q)) (p : Checked) (q : CheckedProc) :
    Option (Implementation spec p q) :=
  (paths p size [()] (by intro k;cases k;decide)
    (fun _ => ()) (fun _ => true) (fun x => (ok x).symm)).forward? (read p) q

end Forward
end Vive.Core.Reference.Library.Adapter
