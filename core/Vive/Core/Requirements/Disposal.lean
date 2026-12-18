-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Requirements.Duties

/-! If the compiler can skip constraint inference, every declared slot
    can be disposed. Recursive records use the finite nominal closure.
    Their entire instantiated field graph must admit disposal. -/
namespace Vive.Core.Requirements.Disposal

open Typing

private def leaf : Ty → Prop
  | .boolean | .word | .octet | .integer _ | .fp _ | .owner | .host _
  | .span | .bytes | .mutbytes | .packedBytes .. | .ref _ | .slice _ | .view .. => True
  | _ => False

private inductive Settled (rs : List Record) : Ty → Prop
  | atomic : leaf t → Settled rs t
  | var : Settled rs (.var n)
  | named : findDecl? rs Record.name name = some r → (∀ t ∈ args, Settled rs t) → Settled rs (.named name args)
  | array : Settled rs t → Settled rs (.array count t)
  | arrayPrefix : Settled rs t → Settled rs (.arrayPrefix count t)
  | buf : Settled rs t → Settled rs (.buf t)
  | cell : Settled rs t → Settled rs (.cell t)
  | slots : Settled rs t → Settled rs (.slots t)
  | compact : Settled rs t → Settled rs (.compact t)

private theorem formed (h : Formed (findDecl? rs Record.name) params loc t) (safe : ownsDestination t = false) :
    Settled rs t := by
  induction h
  case named n r ts read _ _ _ _ _ ih =>
    rw [ownsDestination_named,List.any_eq_false] at safe
    exact .named read (fun t ht => ih t ht (by simpa using safe t ht))
  all_goals simp [ownsDestination] at safe
  all_goals first | exact .atomic trivial | exact .var | apply Settled.array | apply Settled.arrayPrefix | apply Settled.buf | apply Settled.cell | apply Settled.slots | apply Settled.compact
  all_goals rename_i ih; exact ih safe

private theorem slots (h : SlotType rs params t) (safe : ownsDestination t = false) : Settled rs t := by
  unfold SlotType at h
  split at h <;> first | exact .atomic trivial | exact formed h safe

private theorem field (h : FieldType rs r f) (safe : ownsDestination f.ty = false) : Settled rs f.ty := by
  have choose {A B : Prop} {flag : Bool} (cond : if flag then A else B) : A ∨ B := by
    split at cond <;> first | exact .inl cond | exact .inr cond
  rcases choose h with left | right
  · exact slots left.2 safe
  rcases choose right with left | right
  · exact slots left safe
  exact formed right.1 safe

private theorem Settled.subst (h : Settled rs t) (valid : ∀ b ∈ bindings, Settled rs b.2) : Settled rs (t.subst bindings) := by
  induction h <;> try simp only [Ty.subst]
  case atomic t l => cases t <;> first | contradiction | (simp only [Ty.subst]; exact .atomic trivial)
  case var n =>
    cases hit : bindings.lookup n with
    | none => exact .var
    | some t =>
      apply valid (n,t)
      obtain ⟨_,_,rfl,_⟩ := List.lookup_eq_some_iff.mp hit
      simp
  case named n r arg seen _ ih =>
    refine .named seen ?_
    intro t h
    obtain ⟨_,mem,rfl⟩ := List.mem_map.mp h
    exact ih _ mem
  case array _ _ _ ih => exact .array ih
  case arrayPrefix _ _ _ ih => exact .arrayPrefix ih
  case buf _ _ ih => exact .buf ih
  case cell _ _ ih => exact .cell ih
  case slots _ _ ih => exact .slots ih
  case compact _ _ ih => exact .compact ih

private def Stores (rs : List Record) :=
  ∀ r ∈ rs, r.isResource = false ∧ r.isHostOwned = false ∧ ∀ f ∈ r.fields, Settled rs f.ty

private theorem Settled.children (hs : Settled rs t) (good : Stores rs) :
    ∃ ts, Property.dispose.children rs t = some ts ∧ ∀ s ∈ ts, Settled rs s := by
  cases hs
  case named n r ts seen args =>
    obtain ⟨res,host,ok⟩ := good r (findDecl?_member seen).1
    refine ⟨(r.fieldsAt ts).map Field.ty,?_,?_⟩
    · simp [Property.children_eq,ParamStep.children,Property.step,Ty.dropStep,Ty.dropStepWith,seen,res,host,Except.toOption]
    simp only [Record.fieldsAt,List.forall_mem_map]
    intro f mem
    apply (ok f mem).subst
    intro b hb
    exact args _ (List.of_mem_zip hb).2
  case atomic a =>
    cases t <;> first | contradiction | exact ⟨[],rfl,by simp⟩
  case var => exact ⟨[],rfl,by simp⟩
  all_goals rename_i inner; exact ⟨[_],rfl,by simpa using inner⟩

private theorem Settled.valid (hs : Settled rs t) (good : Stores rs) (admit_ : Nominals.Admitted rs) :
    Valid rs .dispose t := by
  classical
  obtain ⟨_,_,rank,cap⟩ := admit_.ranks
  obtain ⟨dom,seed,complete⟩ := Nominals.finite rank cap [(.dispose,t)]
  let wanted (v : Permit) := v.1 = .dispose ∧ Settled rs v.2
  let ps := Std.HashSet.ofList (dom.filter (fun v => decide (wanted v)))
  have member (v) : v ∈ ps ↔ v ∈ dom ∧ wanted v := by
    simp [ps,Std.HashSet.mem_iff_contains,Std.HashSet.contains_ofList]
  have used : (.dispose,t) ∈ ps := (member _).mpr ⟨seed (by simp),rfl,hs⟩
  apply validates _ used (by decide)
  rintro ⟨k,s⟩ stored
  obtain ⟨here,rfl,ready⟩ := (member _).mp (Std.HashSet.mem_toList.mp stored)
  obtain ⟨cs,yes,sub⟩ := ready.children good
  exact ⟨cs,yes,fun u h => (member _).mpr ⟨complete _ here _ (by rw [yes];exact h),rfl,sub u h⟩⟩

private theorem records (disabled : needsInference p = false) (fields : ∀ r ∈ p.records, Nominal p.records r) :
    Stores p.records := by
  simp only [needsInference,hasDestinations,Bool.or_eq_false_iff,List.any_eq_false] at disabled
  intro r mem
  have res := disabled.1.1.1 r mem
  have dest := disabled.2.1 r mem
  simp at res dest
  exact ⟨res.1,res.2,fun f hf => field ((fields r mem).2.2.2 f hf) (dest f hf)⟩

theorem dispose_when_disabled (plain : needsInference p = false)
    (admitted : Nominals.Admitted p.records) (fields : ∀ r ∈ p.records, Nominal p.records r)
    (member : q ∈ p.procs) (slot : s ∈ q.decl.slots) (type_ : SlotType p.records q.decl.params s.ty) :
    Valid p.records .dispose s.ty := by
  have available := records plain fields
  simp only [needsInference,hasDestinations,Bool.or_eq_false_iff,List.any_eq_false] at plain
  have absent := plain.2.2 q member
  simp at absent
  have clear : ownsDestination s.ty = false := by
    rcases List.mem_append.mp slot with arg | local_
    · exact absent.1 s arg
    exact absent.2 s local_
  exact (slots type_ clear).valid available admitted

end Vive.Core.Requirements.Disposal
