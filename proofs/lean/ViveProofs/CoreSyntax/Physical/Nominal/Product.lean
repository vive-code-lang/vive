-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Nominal.Fields
import ViveProofs.CoreSyntax.Resolved.Header

/-! The source field reader returns ordered fields with distinct
    names and the ordered subset marked readable. -/
namespace ViveProofs.CoreSyntax.Physical.Nominal
open Vive.Core (Slot Field TypeScope)
open Vive.Frontend.RecordSource (readFields readField)
open Vive.Frontend.RecordSource.readFields (gather)
open Header (bind_iff)

private theorem marked (m : Marker x) (free : x ∉ flags) :
    gather resolve raw (x::ws) flags a b = gather resolve raw ws (x::flags) a b := by
  rw [gather]
  simp [(marker_iff x).mpr m,free]

private def project (flags : List String) (s : Slot) (b : Array String) :=
  if flags.contains "read" then b.push s.name else b

private theorem reads (s : Slot) : (project flags s b).toList = b.toList ++ readable flags s := by
  by_cases h : "read" ∈ flags <;> simp [project,readable,h]

private theorem value (plain : ¬Marker x) : gather resolve raw (x::ws) flags a b =
    (readField resolve raw x >>= fun s => gather resolve raw ws [] (a.push (mark flags s)) (project flags s b)) := by
  rw [gather]
  simp [marker_iff,plain,mark,project]

private theorem collected (scope : TypeScope) (done : gather scope.resolve raw ws flags a b = .ok (xs,ys)) :
    ∃ fs rs, Fields scope raw ws flags fs rs ∧ xs = a.toList ++ fs ∧ ys = b.toList ++ rs := by
  induction ws generalizing flags a b with
  | nil =>
    cases flags <;> cases done
    exact ⟨[],[],.done,by simp⟩
  | cons x ws ih =>
    by_cases flag : Marker x
    · by_cases repeat_ : x ∈ flags
      · rw [gather] at done
        simp [marker_iff,flag,repeat_,throw,bind,Except.bind] at done
      rw [marked flag repeat_] at done
      obtain ⟨fs,rs,read,orig⟩ := ih done
      exact ⟨fs,rs,.flag flag repeat_ read,orig⟩
    · rw [value flag,bind_iff] at done
      obtain ⟨s,head,tail⟩ := done
      obtain ⟨fs,rs,values,xx,yy⟩ := ih tail
      exact ⟨_,_,.field flag ((field_iff scope).mp head) values,by simpa using xx,by simpa [reads] using yy⟩

private theorem collect (f : Fields scope raw ws marks fs rs) (a : Array Field) (b : Array String) :
    gather scope.resolve raw ws marks a b = .ok (a.toList ++ fs,b.toList ++ rs) := by
  induction f generalizing a b with
  | done => simp [gather,pure,Except.pure]
  | flag m fresh _ ih => rw [marked m fresh,ih]
  | field plain slot _ ih =>
    rw [value plain,(field_iff scope).mpr slot]
    simp [bind,Except.bind,ih,reads]

theorem fields_iff (scope : TypeScope) : readFields scope.resolve raw ws = .ok (fs,rs) ↔
    Fields scope raw ws [] fs rs ∧ (fs.map Field.name).Nodup := by
  simp only [readFields,bind_iff,Prod.exists,pure,Except.pure,Except.ok.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨xs,ys,read,⟨⟩,distinct_,rfl,rfl⟩
    obtain ⟨_,_,ok,rfl,rfl⟩ := collected scope read
    exact ⟨ok,Vive.Identifier.distinct_iff.mp distinct_⟩
  · rintro ⟨ok,unique⟩
    exact ⟨fs,rs,collect ok #[] #[],(),Vive.Identifier.distinct_iff.mpr unique,rfl,rfl⟩

end ViveProofs.CoreSyntax.Physical.Nominal
