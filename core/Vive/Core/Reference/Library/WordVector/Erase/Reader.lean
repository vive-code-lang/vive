-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Compaction.Clear
import Vive.Core.Reference.Library.Collection.Dense.Edit.Remove

namespace Vive.Core.Reference.Library.WordVector.Erase
open Adapter Collection.Dense.Preflight Compaction
open Collection.Dense.Edit (ReplyKind)
private abbrev Input := Collection.Dense.Edit.Pick false

private def trim (clear : Bool) (r : Input) : Truncate.Request :=
  ⟨r.cap,r.items,if clear then 0 else r.first,r.mem,r.policy⟩
def rawTrim (clear : Bool) (r : Input) :=
  let t := trim clear r
  if clear then Truncate.clear t else t.spec

private def values (t : Truncate.Request) : Env Bool Bool where
  scalar len := if len then t.items.size.toUInt64 else t.length
  object shorter := .buffer t.cap (if shorter then Truncate.kept t.items t.length else t.items)
  policy := t.policy
  units := t.spec.units
  memory i := if i=0 then t.mem else t.spec.final

private def order (t : Truncate.Request) := position t.length.toNat t.items.size
private abbrev Source (clear) := Sample (order ∘ trim clear)
private def env (x : Source clear o) := (values (trim clear x.val)).structured
private def stage (o : Ordering) := if o=.lt then 1 else 0
private def target (clear : Bool) : Number Bool := if clear then .lit 0 else .ref false
private def fields (shorter clear : Bool) : Structured Bool Bool := #[.object (.atom shorter),.word (target clear)]

private theorem exactEffects (t : Truncate.Request) :
    (values t).object (order t == .lt) = .buffer t.cap (Truncate.kept t.items t.length) ∧
    (values t).memory (stage (order t)) = t.spec.final := by
  by_cases small : t.length.toNat < t.items.size
  · simp [order,position,small,values,stage]
  · have longer : t.items.toList.length ≤ t.length.toNat := Nat.le_of_not_gt small
    have no : order t ≠ .lt := by unfold order position;rw [if_neg small];split <;> decide
    simp [values,stage,no,Truncate.kept,Truncate.Request.spec,Truncate.discard,
      List.take_of_length_le longer,List.drop_eq_nil_of_le longer]

private theorem delegated (x : Source clear o) :
    (env x).object (.atom (o == .lt)) = .buffer x.val.cap (Truncate.kept x.val.items (trim clear x.val).length) ∧
    (env x).memory (stage o) = (trim clear x.val).spec.final := by
  rcases x with ⟨r,rfl⟩
  exact exactEffects (trim clear r)

private theorem args (x : Source clear o) (shorter : Bool) :
    (env x).slots (fields shorter clear) = #[some ((env x).object (.atom shorter)),word (trim clear x.val).length] := by
  cases clear <;> rfl

private def shorten (d : Implementation Truncate.Request.spec p q) :
    Summary (env (clear:=clear) (o:=o)) p (entry env q (fields false clear)) 0 :=
  ⟨true,fields (o == .lt) clear,stage o,d.cost,false,fun x => by
    have run := d.executes (trim clear x.val)
    change Returns _ _ _ (Machine.frame q ((env x).slots (fields false clear))) _ _
      ((env x).slots (fields (o == .lt) clear)) ((env x).memory (stage o))
    rw [args,args,(delegated x).1,(delegated x).2]
    exact run,by intro z;contradiction⟩

private def shape (clear shorter : Bool) : Structured Bool Bool :=
  if clear then #[.object (.atom shorter)] else fields shorter clear

private def paths [DecidableEq Instr] (clear : Bool) (p : Checked) :
    Cases (rawTrim clear) Ordering Bool (Payload Bool Bool) p where
  all := [.lt,.eq,.gt]
  covers := by intro b;cases b <;> decide
  classify := order ∘ trim clear
  world _ := env
  pattern b := ⟨shape clear false,true,shape clear (b == .lt),stage b⟩
  meaning b x := by
    simp only [Pattern.eval,(delegated x).2]
    cases clear
    · simp only [shape,Bool.false_eq_true,↓reduceIte,args,(delegated x).1];rfl
    · change (⟨_,_,_,_,true,#[some ((env x).object (.atom (b == .lt)))],_⟩ : Call) = _
      rw [(delegated x).1];rfl
  reader b := observe
    {primitive := structured? (fun x : Source clear b => values (trim clear x.val))
     worker := fun q f m => do
      if h : f=fields false clear ∧ m=0 then
        let d ← Truncate.certify? p q
        return h.1 ▸ h.2 ▸ shorten d
      none}
    (.atom false) (target clear) true b
    (fun x => ⟨x.val.cap,x.val.items,rfl,rfl⟩)
    (by
      intro x
      have stop : (env x).number (target clear) = (trim clear x.val).length := by cases clear <;> rfl
      change position ((env x).number (target clear)).toNat x.val.items.size.toUInt64.toNat = _
      rw [stop,UInt64.toNat_ofNat_of_lt' x.val.toRequest.fits]
      exact x.property)

def trim? [DecidableEq Instr] (clear : Bool) (format : Collection.Dense.Edit.Format) (p : Checked) (q : CheckedProc) :=
  format.read? (flow:=.status) (paths clear p) (fun _ _ => ⟨_,rfl⟩) q

inductive Operation where | remove | truncate | clear deriving DecidableEq

namespace Operation
def name : Operation → String | .remove => "remove" | .truncate => "truncate" | .clear => "clear"
def all : List Operation := [.remove,.truncate,.clear]
def arity : Operation → Nat | .clear => 0 | _ => 1
def signature (q : Operation) (proc : CheckedProc) := Collection.Dense.Edit.replyShapes proc q.arity (q == .remove)
abbrev Inputs (q : Operation) (form : ReplyKind) := Collection.Dense.Edit.Pick (q == .remove && form.scalar)
def spec (q : Operation) (form : ReplyKind) : q.Inputs form → Call :=
  match q with
  | .remove => Collection.Dense.Edit.extracted form
  | .truncate => form.format.returned (flow:=.status) ∘ rawTrim false
  | .clear => form.format.returned (flow:=.status) ∘ rawTrim true

open Collection.Dense.Edit
theorem removed (form : ReplyKind) (r : Inputs .remove form) (h : r.first.toNat < r.items.size) :
    (spec .remove form r).out = reply form.format #[r.toRequest.owner r.toRequest.survivors,word r.first] true r.items[r.first.toNat] ∧
    r.toRequest.survivors.size = r.items.size-1 := by
  refine ⟨?_,?_⟩
  · simp only [spec,extracted,Function.comp_apply,Format.returned,selected,Request.remove,h,↓reduceDIte,↓reduceIte,decide_true,decide_false]
    rfl
  · simp [Request.survivors,Request.front,Request.tail,Request.i];omega

theorem refused (form : ReplyKind) (r : Inputs .remove form) (bad : r.items.size ≤ r.first.toNat) :
    (spec .remove form r).out = reply form.format #[r.toRequest.owner r.items,word r.first] false (.word 0) := by
  simp only [spec,extracted,Function.comp_apply,Format.returned,selected,Request.remove,Nat.not_lt.mpr bad,↓reduceDIte,↓reduceIte,decide_true,decide_false]
  rfl

theorem retained (q : Operation) (form : ReplyKind) (r : q.Inputs form) :
    ∃ xs, (q.spec form r).out[0]? = some (r.toRequest.owner xs) ∧ xs.size ≤ r.cap ∧ r.cap < 2^64 := by
  cases q
  · by_cases h : r.first.toNat < r.items.size
    · obtain ⟨slots,size⟩ := removed form r h
      refine ⟨r.toRequest.survivors,by rw [slots];cases form.format <;> rfl,by rw [size];exact Nat.le_trans (Nat.sub_le ..) r.valid,r.fit⟩
    · exact ⟨r.items,by rw [refused form r (Nat.le_of_not_gt h)];cases form.format <;> rfl,r.valid,r.fit⟩
  · refine ⟨Truncate.kept r.items r.first,by simp only [spec,Function.comp_apply];cases form.format <;> rfl,?_,r.fit⟩
    simp only [Truncate.kept,List.size_toArray,List.length_take,Array.length_toList]
    exact Nat.le_trans (Nat.min_le_right ..) r.valid
  · exact ⟨#[],by simp only [spec,Function.comp_apply];cases form.format <;> rfl,Nat.zero_le _,r.fit⟩

theorem memory (q : Operation) (form : ReplyKind) (r : q.Inputs form) (words : ∀ v ∈ r.items.toList, ∃ x, v=.word x) :
    (q.spec form r).final = r.mem := by
  cases q
  · rfl
  · exact Truncate.discard_words _ _ (fun x h => words x (List.mem_of_mem_drop h))
  · exact Truncate.discard_words _ _ words

end Operation

structure Certificate (p : Checked) (proc : CheckedProc) (q : Operation) where
  form : ReplyKind
  shape : form ∈ q.signature proc
  worker : Implementation (q.spec form) p proc

def certify? [DecidableEq Instr] (p : Checked) (proc : CheckedProc) (q : Operation) : Option (Certificate p proc q) :=
  (q.signature proc).attach.findSome? fun ⟨form,h⟩ =>
    match q with
    | .remove => (Collection.Dense.Edit.extracted? form p proc).map (Certificate.mk form h)
    | .truncate => (trim? false form.format p proc).map (Certificate.mk form h)
    | .clear => (trim? true form.format p proc).map (Certificate.mk form h)

end Vive.Core.Reference.Library.WordVector.Erase
