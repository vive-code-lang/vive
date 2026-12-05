-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Numbers.Rows.Code

/-! The larger row must be a whole number of 32-bit
    words and the smaller row must have the matching
    number of 16-bit words. Both precede the first write. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Numbers.Rows
open Reference Reference.Library

namespace Guard
variable {f : Format} {r : Windows} {p : Checked} {q : CheckedProc} {err spare : Nat} {tail : List Instr}
  (b : Body q (checks f err ++ tail) (spare+6))
local notation "op" => runOp r.policy
local notation "go" => run p r.policy q r.mem
def slots (r : Windows) (f : Format) (spare k : Nat) : Slots :=
  let field := fun (n : Nat) (x : Option Value) => if n≤k then x else none
  (Bytes.view r.dst :: Bytes.view r.src :: field 2 (r.n f) :: field 1 (r.w f) :: field 3 (r.w f) ::
    field 4 (r.rem f) :: field 6 (r.s f) :: field 7 (r.two f) :: List.replicate spare none).toArray
local notation "ss" => slots r f spare
theorem size2 : r.count f*2<2^64 := by have := r.wide_size f; unfold Windows.count; omega
private theorem m1 : op (ss 0) r.mem (.len 3 f.big)=.ok ⟨true,ss 1,r.mem⟩ := by cases f <;> rfl
private theorem m2 : op (ss 1) r.mem (.bin .shr 2 (.reg 3) (.lit 2))=.ok ⟨true,ss 2,r.mem⟩ :=
  binary (count (r.wide_size f)) rfl rfl
private theorem m3 : op (ss 2) r.mem (.len 4 f.big)=.ok ⟨true,ss 3,r.mem⟩ := by cases f <;> rfl
private theorem m4 : op (ss 3) r.mem (.bin .band 5 (.reg 4) (.lit 3))=.ok ⟨true,ss 4,r.mem⟩ := rfl
abbrev aligned (r : Windows) (f : Format) := r.wide f%4=0
abbrev match_ (r : Windows) (f : Format) := r.half f=r.count f*2
private theorem g1 : op (ss 4) r.mem (.cmp .eq (.reg 5) (.lit 0))=.ok ⟨decide (aligned r f),ss 4,r.mem⟩ := by
  rw [←partial_ (r.wide_size f)];rfl
private theorem m6 : op (ss 4) r.mem (.len 6 f.little)=.ok ⟨true,ss 6,r.mem⟩ := by cases f <;> rfl
private theorem m7 : op (ss 6) r.mem (.bin .shl 7 (.reg 2) (.lit 1))=.ok ⟨true,ss 7,r.mem⟩ := by
  cases spare <;> exact binary (scaled false (r.count_size f)) rfl rfl
private theorem g2 : op (ss 7) r.mem (.cmp .eq (.reg 6) (.reg 7))=.ok ⟨decide (match_ r f),ss 7,r.mem⟩ := by
  rw [←equal (r.half_size f) size2]
  cases spare <;> rfl
include b
private theorem first : Machine.exec p r.policy (n+5) (Machine.frame q r.args) [] r.mem=
    go n (if aligned r f then 5 else err) (ss 4) := by
  have init : r.args ++ Array.replicate (spare+6) none = ss 0 := by
    apply Array.toList_inj.mp
    simp [Windows.args,slots,List.replicate_succ]
  rw [Machine.frame,entry_vacant_locals b.vacant,init]
  change go (n+5) 0 (ss 0)=_
  rw [step (b.site 0) m1,if_pos rfl,step (b.site 1) m2,if_pos rfl,step (b.site 2) m3,if_pos rfl,
    step (b.site 3) m4,if_pos rfl,step (b.site 4) g1]
  simp only [decide_eq_true_eq]
private theorem second (h : aligned r f) : Machine.exec p r.policy (n+8) (Machine.frame q r.args) [] r.mem=
    go n (if match_ r f then 8 else err) (ss 7) := by
  rw [first b,if_pos h,step (b.site 5) m6,if_pos rfl,step (b.site 6) m7,if_pos rfl,step (b.site 7) g2]
  simp only [decide_eq_true_eq]
theorem passed (h : r.ready f) : Machine.exec p r.policy (n+8) (Machine.frame q r.args) [] r.mem=
    go n 8 (ss 7) := by
  rw [second b h.1,if_pos h.2]
theorem rejected (errRet : q.code[err]? = some (.ret false)) (h : ¬r.ready f) : Returns p r.policy 9 (Machine.frame q r.args) r.mem false r.args r.mem := by
  have no (k : Nat) : Returns p r.policy 1 ⟨q,err,ss k⟩ r.mem false r.args r.mem := ⟨_,ret errRet,rfl⟩
  by_cases align : aligned r f
  · have misfit : ¬match_ r f := fun t=>h ⟨align,t⟩
    have trip := second (p:=p) (n:=1) b align
    rw [if_neg misfit] at trip
    exact (no 7).before trip
  · have trip := first (r:=r) (p:=p) (n:=1) b
    rw [if_neg align] at trip
    exact ((no 4).before trip).extend (by decide)
omit b
theorem accepted (reader : Reader f p q) (h : r.ready f) :
    Machine.exec p r.policy (n+10) (Machine.frame q r.args) [] r.mem=go n 10 (r.form f 0 {}) := by
  let init := slots r f 8 7
  let mid := init.set! 8 (r.n f)
  have m9 : op init r.mem (.set 8 (.reg 2))=.ok ⟨true,mid,r.mem⟩ := rfl
  have m10 : op mid r.mem (.set 10 (.lit 0))=.ok ⟨true,r.form f 0 {},r.mem⟩ := rfl
  rw [passed (spare:=8) reader.body h]
  exact (step (reader.body.site 8) m9).trans (step (reader.body.site 9) m10)
theorem refused (reader : Reader f p q) (h : ¬r.ready f) :
    Returns p r.policy 9 (Machine.frame q r.args) r.mem false r.args r.mem :=
  rejected (spare:=8) reader.body (reader.body.site 22) h
end Guard
end Numbers.Rows

end ViveProofs.Libraries.Authored
