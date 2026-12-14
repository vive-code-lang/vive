-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Dense.Append.Worker
import Vive.Core.Reference.Library.Collection.Dense.Split.Worker

/-! The tagged vector adapters encode both outcomes as successful
    returns. The underlying owners and allocation traces are those of
    the generic dense transfer. -/
namespace Vive.Core.Reference.Library.WordVector.Transfer
open Adapter Collection.Dense
inductive Operation where | append | splitOff
  deriving DecidableEq

def Operation.name : Operation → String | .append => "append" | .splitOff => "split_off"
def Operation.all : List Operation := [.append,.splitOff]

def Operation.signature (proc : CheckedProc) (q : Operation) : List Edit.Format :=
  match q,proc.decl.args.map (fun s => (s.ty,s.live)) with
  | .append,(Ty.buf dst,true)::(Ty.buf src,true)::out =>
    if src == dst then (Edit.replies true out).map (·.format) else []
  | .splitOff,[(.buf _,true),(.word,true),(.named _ _,false)] => Edit.Format.sums
  | _,_ => []

abbrev Request : Operation → Type
  | .append => Append.Request
  | .splitOff => Split.Request

namespace Request

def spec (format : Edit.Format) : {q : Operation} → Request q → Call
  | .append => Collection.Dense.Append.tagged format
  | .splitOff => Collection.Dense.Split.tagged format

def owner : {q : Operation} → Request q → Collection.Dense.Buffer
  | .append,r => r.src | .splitOff,r => r.src
def retained : {q : Operation} → Request q → Collection.Dense.Buffer
  | .append,r => r.result.src
  | .splitOff,r => if r.ok then r.front else r.src

def ok : {q : Operation} → Request q → Bool
  | .append,r => r.result.ok | .splitOff,r => Split.Request.ok r

theorem no_source (r : Request q) (no : ok r = false) : retained r = owner r := by
  cases q with
  | append => exact (Append.declined r no).2.1
  | splitOff =>
    change Split.Request.ok r = false at no
    simp only [retained,owner,no,Bool.false_eq_true,↓reduceIte]

theorem sourceValid (r : Request q) : Valid (retained r) ∧ (retained r).cap = (owner r).cap := by
  cases q with
  | append =>
    refine ⟨(Append.valid r).2,?_⟩
    cases h : r.result.ok
    · exact congrArg _ (no_source r h)
    · exact (Append.accepted r h).2.2
  | splitOff =>
    simp only [retained,owner]
    split
    · exact ⟨(Split.valid_parts r).1,rfl⟩
    · exact ⟨r.valid,rfl⟩

theorem append_empty (r : Append.Request) (empty : r.src.len = 0) :
    r.result = ⟨true,r.dst,r.src,r.mem⟩ := by
  rw [Append.Request.result,if_pos empty]

theorem append (r : Append.Request) (yes : r.result.ok) :
    Valid r.result.dst ∧ r.result.src.items=#[] ∧ r.result.src.cap=r.src.cap ∧
      r.result.dst.items=r.dst.items++r.src.items :=
  let h := Append.accepted r yes
  ⟨(Append.valid r).1,h.2.1,h.2.2,h.1⟩

theorem append_refused (r : Append.Request) (no : r.result.ok=false) :
    r.result.dst=r.dst ∧ r.result.src=r.src ∧ r.result.mem.held=r.mem.held :=
  Append.declined r no

theorem splitOff (r : Split.Request) (yes : r.ok) :
    r.inside ∧ Valid r.back ∧ r.front.items.toList=r.src.items.toList.take r.index.toNat ∧
      r.back.items.toList=r.src.items.toList.drop r.index.toNat ∧ r.back.cap=r.units := by
  have inside := (Bool.and_eq_true_iff.mp yes).1
  exact ⟨of_decide_eq_true inside,(Split.valid_parts r).2,Split.before r,Split.after r,rfl⟩

theorem split_invalid (r : Split.Request) (bad : ¬ r.inside) :
    r.ok = false ∧ r.after = r.mem := by
  simp [Split.Request.ok,Split.Request.after,bad]

theorem split_end (r : Split.Request) (stop : r.index.toNat = r.src.len) :
    r.ok ∧ r.front = r.src ∧ r.back = ⟨0,#[]⟩ ∧ r.after = r.mem := by
  have z : r.units = 0 := by simp [Split.Request.units,stop]
  have h : r.inside := Nat.le_of_eq stop
  have grant : r.acquire = (true,r.mem) := by simp [Split.Request.acquire,z,Reference.request]
  have nil_ := List.length_eq_zero_iff.mp ((Split.count r).trans z)
  have all : (r.src.items.toList.take r.index.toNat).toArray = r.src.items := by
    change r.index.toNat = r.src.items.toList.length at stop
    simp [stop]
  simp [Split.Request.ok,Split.Request.after,h,grant,Split.Request.front,prefix_,all,
    Split.Request.back,Split.Request.fresh,z,nil_]

end Request

structure Certificate (p : Checked) (proc : CheckedProc) (q : Operation) where
  format : Edit.Format
  shape : format ∈ q.signature proc
  worker : Implementation (Request.spec format (q := q)) p proc

def certify? [DecidableEq Instr] (p : Checked) (proc : CheckedProc) (q : Operation) : Option (Certificate p proc q) :=
  (q.signature proc).attach.findSome? fun ⟨format,h⟩ =>
    match q with
    | .append => (Append.tagged? format p proc).map (Certificate.mk format h)
    | .splitOff => (Split.tagged? format p proc).map (Certificate.mk format h)

end Vive.Core.Reference.Library.WordVector.Transfer
