-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Joining.Lookup.Code
import Vive.Core.Reference.Library.Body

/-! Unpacking and repacking establish the same role at
    entry and exit, with all source descriptors preserved. -/
namespace Vive.Core.Reference.Library.Collection

namespace Joining
namespace Lookup

variable {s : Context} {u : Point} {p : Checked} {q : CheckedProc} {m : Bool}
local notation "op" => runOp s.policy
local notation "go" => run p s.policy q s.mem
private theorem solo :
    op (s.packed false u none false) s.mem (.unpack 1 [5,6,7,8])=.ok ⟨true,s.work false u,s.mem⟩ := by
  simp [runOp,liveAt,Context.packed,Context.work,Context.pair,Context.pending,Context.taken,Context.after,Context.full,
    Context.token,Point.rowToken,Point.sepToken,fields,locals,Array.replicate,Array.set!_eq_setIfInBounds,bind,Except.bind,pure,Except.pure] <;> rfl
private theorem pair_ :
    op (s.packed true u none false) s.mem (.unpack 2 [5,6,9,10,11])=.ok ⟨true,s.pair u none true true,s.mem⟩ := by
  simp [runOp,liveAt,Context.packed,Context.work,Context.pair,Context.pending,Context.taken,Context.after,Context.full,
    Context.token,Point.rowToken,Point.sepToken,fields,locals,Array.replicate,Array.set!_eq_setIfInBounds,bind,Except.bind,pure,Except.pure] <;> rfl
private theorem row :
    op (s.pair u none true true) s.mem (.unpack 5 [7,12])=.ok ⟨true,s.pair u none false true,s.mem⟩ := rfl
private theorem off :
    op (s.pair u none false true) s.mem (.unpack 6 [13])=.ok ⟨true,s.work true u,s.mem⟩ := rfl
private theorem unpack (b : Shape q m) :
    Machine.exec p s.policy (n+(if m then 3 else 1)) (Machine.frame q (s.pending m u)) [] s.mem=
      go n (if m then 3 else 1) (s.work m u) := by
  rw [Machine.frame,entry_vacant_locals b.vacant]
  cases m
  · have trip := step (p:=p) (n:=n) (b.site 0) (solo (s:=s) (u:=u))
    exact trip
  · change go (n+3) 0 (s.packed true u none false)=go n 3 (s.work true u)
    exact (step (b.site 0) pair_).trans ((step (b.site 1) row).trans (step (b.site 2) off))
private theorem zero :
    op (s.work m u) s.mem (.cmp .eq (.reg (if m then 10 else 8)) (.lit 0))=
      .ok ⟨s.n==0,s.work m u,s.mem⟩ := by cases m <;> rfl
private theorem gap :
    op (s.work true u) s.mem (.cmp .eq (.reg 11) (.lit 0))=.ok ⟨!u.gap,s.work true u,s.mem⟩ := by
  have eq : (u.flag.toUInt64==0)=!u.gap := by unfold Point.flag;cases u.gap <;> rfl
  rw [←eq];rfl
theorem live (b : Shape q m) (h : s.n≠0) :
    Machine.exec p s.policy (n+(if m then 5 else 2)) (Machine.frame q (s.pending m u)) [] s.mem=
      go n (pc m u.gap) (s.work m u) := by
  have no : (s.n==0)=false := by simp [h]
  have t := zero (s:=s) (m:=m) (u:=u)
  rw [no] at t
  cases m
  · have trip := step (p:=p) (n:=n) (b.site 1) t
    exact (unpack b).trans trip
  · have used := step (n:=n) (p:=p) (b.site 4) (gap (s:=s) (u:=u))
    have pos : (if !u.gap then 5 else 14)=pc true u.gap := by cases u.gap <;> rfl
    rw [pos] at used
    exact (unpack b).trans ((step (b.site 3) t).trans used)
theorem empty (b : Shape q m) (h : s.n=0) :
    Machine.exec p s.policy (n+(if m then 4 else 2)) (Machine.frame q (s.pending m u)) [] s.mem=
      go n (finish m false) (s.work m u) := by
  have t := zero (s:=s) (m:=m) (u:=u)
  have yes : (s.n==0)=true := beq_iff_eq.mpr h
  rw [yes] at t
  cases m
  · have trip := step (p:=p) (n:=n) (b.site 1) t
    exact (unpack b).trans trip
  · have trip := step (p:=p) (n:=n) (b.site 3) t
    exact (unpack b).trans trip
private theorem concat (ok : Bool) :
    op (s.work false u none x) s.mem (.pack (if ok then 2 else 1) [5,6,7,8])=
      .ok ⟨true,s.packed false u x ok,s.mem⟩ := by cases ok <;> rfl
private theorem packRow :
    op (s.work true u none x) s.mem (.pack 5 [7,12])=.ok ⟨true,s.pair u x true false,s.mem⟩ := rfl
private theorem packGap :
    op (s.pair u x true false) s.mem (.pack 6 [13])=.ok ⟨true,s.pair u x true true,s.mem⟩ := rfl
private theorem pack (ok : Bool) :
    op (s.pair u x true true) s.mem (.pack (if ok then 3 else 2) [5,6,9,10,11])=
      .ok ⟨true,s.packed true u x ok,s.mem⟩ := by cases ok <;> rfl
private theorem same : Prefix (s.after m u x ok) (s.packed m u x ok) := by
  simp [Prefix,Context.packed]
theorem closed (b : Shape q m) (ok : Bool) :
    Returns p s.policy 4 ⟨q,finish m ok,s.work m u none x⟩ s.mem ok (s.after m u x ok) s.mem := by
  cases m <;> cases ok
  · exact ⟨_,(step (b.site 2) (concat false)).trans (ret (b.site 3)),same⟩
  · exact ⟨_,(step (b.site 11) (concat true)).trans (ret (b.site 12)),same⟩
  · exact ⟨_,(step (b.site 21) packRow).trans ((step (b.site 22) packGap).trans ((step (b.site 23) (pack false)).trans (ret (b.site 24)))),same⟩
  · exact ⟨_,(step (b.site 17) packRow).trans ((step (b.site 18) packGap).trans ((step (b.site 19) (pack true)).trans (ret (b.site 20)))),same⟩
end Lookup
end Joining

end Vive.Core.Reference.Library.Collection
