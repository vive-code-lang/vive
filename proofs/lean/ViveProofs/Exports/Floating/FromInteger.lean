-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Exports.Floating.Formula
import ViveProofs.Arithmetic.Conversion.FromInteger

/-! Every integer in the declared interval has a legal public
    argument with that exact C value. The parsed wrapper and all
    reached workers publish its nearest-even IEEE encoding. -/
namespace ViveProofs.Exports.Floating.FromInteger
open Vive.Core Reference
open Native.FloatingC.Export (parameters intervals)
open Vive.IEEE (Precision Raw ofInt)
open Vive.Compiler.Correspondence.Conversion (inputs)
open Vive.Compiler.Correspondence.Conversion.FromInteger (Formula Encoding)
open Arithmetic (InRange)
open Arithmetic.Conversion.FromInteger (rounded tree_eval decoded encoded_eval)
open Arithmetic.Floating (IntegerBits Rounded)

variable {c : Artifact graph name output}
variable (f : Formula p graph c.original)

def argument (d : IntDomain) (n : Int) : Datum :=
  if d == .octet then .octet (intWord n).toUInt8 else .word (intWord n)

def result (p : Precision) (bits : Bool) (x : Raw p) : Datum :=
  if bits then .word x.toNat.toUInt64 else .fp p x

private theorem pattern (fit : InRange d.rep n) : intWord (argument d n).bits = intWord n := by
  unfold argument
  split
  · rename_i hex
    cases beq_iff_eq.mp hex
    change 0 ≤ n ∧ n ≤ 255 at fit
    have eq : (((intWord n).toUInt8.toNat : Nat) : Int) = n := by simp [intWord]; omega
    change intWord (intWord n).toUInt8.toNat = _
    rw [eq]
  · exact Renderer.intWord_nat _

private theorem offered (type_ : ty.intDomain? = some d) (fit : InRange d.rep n) (ok : d.contains n) :
    Offered [ty] [argument d n] := by
  cases ty <;> try contradiction
  case word | octet =>
    cases type_
    apply Offered.ofTypes
    rfl
  case integer t =>
    cases Option.some.inj type_
    refine ⟨⟨?_,?_⟩,?_⟩
    · unfold argument payloadKind
      split <;> simp_all [Datum.ty]
    · intro i ty word at_ held
      cases i <;> try contradiction
      cases Option.some.inj at_
      change some (argument t.storage n) = some (.word word) at held
      unfold argument at held
      split at held
      · cases Option.some.inj held
      · cases Datum.word.inj (Option.some.inj held)
        change intWord (t.storage.rep.decode (intWord n)) = _
        rw [Arithmetic.decode_exact _ _ fit]
    · change (t.storage.contains (t.storage.rep.decode (intWord (argument t.storage n).bits)) && true) = true
      rw [pattern fit,Arithmetic.decode_exact _ _ fit,ok]
      rfl

private theorem signature : parameters c.call.image.proc.decl c.call.arity = [f.ty] := by
  rw [←same_types c.parameters,argument_types f.program]
  rfl

private theorem fits (ok : f.domain.contains n) : InRange f.domain.rep n := by
  have checked := c.call.checks.1
  rw [signature f] at checked
  have valid : Arithmetic.Representable f.domain := by
    have kind := f.input
    generalize f.ty = ty at kind checked
    generalize f.domain = d at kind ⊢
    cases ty <;> try contradiction
    case word | octet => cases kind; unfold Arithmetic.Representable; decide
    case integer t =>
      cases kind
      exact checked (t.storage,0) (by simp [intervals])
  simp only [IntDomain.contains,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨Int.le_trans valid.1 ok.1,Int.le_trans ok.2 valid.2.2⟩

theorem legal (ok : f.domain.contains n) : Legal c [argument f.domain n] := by
  change Offered (parameters c.original.decl c.call.arity) _
  rw [argument_types f.program]
  exact offered f.input (fits f ok) ok

theorem actual (ok : f.domain.contains n) :
    actuals c.call.adapter.call.inputs [argument f.domain n] = [n] := by
  have fit := fits f ok
  have h := (legal f ok).target
  have hit : (parameters c.call.image.proc.decl c.call.arity)[0]? = some f.ty := by
    rw [signature f]
    rfl
  obtain ⟨_,x,z,_,_,read,val,_,eq⟩ := integer_at h.toPayloads hit f.input
  cases Option.some.inj read
  rw [pattern fit,Arithmetic.decode_exact _ _ fit] at eq
  have one : (actuals c.call.adapter.call.inputs [argument f.domain n]).length = 1 := by
    have size : c.call.adapter.call.inputs.length = 1 := arity f.program
    simp [actuals,size]
  obtain ⟨y,single⟩ := List.length_eq_one_iff.mp one
  rw [single] at val ⊢
  simpa using (Option.some.inj val).trans eq.symm

private theorem input_pattern (d : IntDomain) (n : Int) :
    inputs (slots [argument d n]) 0 = intWord (argument d n).bits := by
  simp only [inputs,slot_join,List.getElem?_cons_zero,Option.map_some]
  by_cases byte : d == .octet <;> simp only [argument,byte,Bool.false_eq_true,↓reduceIte]
  · apply UInt64.toNat_inj.mp
    simp [Datum.value,Datum.bits,intWord] <;> omega
  · exact (Renderer.intWord_nat _).symm

theorem value (ok : f.domain.contains n) :
    Finished graph c.original policy mem c.call.arity [argument f.domain n] (some (result p f.bits (ofInt p n))) := by
  have fit := fits f ok
  apply formula f.program (legal f ok)
  let v := inputs (slots [argument f.domain n])
  have read : f.domain.rep.decode (v 0) = n := by
    unfold v
    rw [input_pattern,pattern fit,Arithmetic.decode_exact _ _ fit]
  have law := tree_eval (p := p) (bits := f.bits) (v := v) f.domain
  rw [read] at law
  rw [Vive.Compiler.Correspondence.Conversion.FromInteger.schema,law]
  cases f.bits <;> rfl

private theorem rounded_result (p : Precision) (bits : Bool) (n : Int) :
    Published caller dst (some (result p bits (ofInt p n))) status out ↔
      status = true ∧ ∃ raw, IntegerBits p n raw ∧ out = publish caller dst (some (result p bits raw)) := by
  constructor
  · rintro ⟨yes,store⟩
    exact ⟨yes,_,rounded p n,store⟩
  · rintro ⟨yes,raw,law,store⟩
    rw [Rounded.unique law Nat.zero_lt_one (rounded p n)] at store
    exact ⟨yes,store⟩

theorem public_iff (ok : f.domain.contains n)
    (admit : Admitted c.call ctrl) (ready : Ready c.call dst caller)
    (one : c.call.image.singleResult) (target : Renderer.Floating.Group.Requires c.call.image platform) :
    (∃ fuel, run c.call ctrl platform [argument f.domain n] dst caller fuel = .returned status out) ↔
      status = true ∧ ∃ raw, IntegerBits p n raw ∧ out = publish caller dst (some (result p f.bits raw)) := by
  have both := unique_iff (policy := {}) (mem := {}) (legal f ok) admit ready one target
  rw [known_iff both (value f ok),rounded_result]

variable (form : Encoding p graph c.original)

theorem encoded_value (x : UInt64) :
    Finished graph c.original policy m c.call.arity [.word x]
      (some (result p form.bits (ofInt p (decoded form.rep x)))) := by
  apply formula form.program (typed form.program rfl)
  rw [encoded_eval]
  cases form.bits <;> rfl

theorem encoded_iff (x : UInt64)
    (admit : Admitted c.call ctrl) (ready : Ready c.call dst caller)
    (one : c.call.image.singleResult) (target : Renderer.Floating.Group.Requires c.call.image platform) :
    (∃ fuel, run c.call ctrl platform [.word x] dst caller fuel = .returned status out) ↔
      status = true ∧ ∃ raw, IntegerBits p (decoded form.rep x) raw ∧
        out = publish caller dst (some (result p form.bits raw)) := by
  have legal := typed (xs := [.word x]) form.program rfl
  have both := unique_iff (policy := {}) (mem := {}) legal admit ready one target
  rw [known_iff both (encoded_value form x), rounded_result]

end ViveProofs.Exports.Floating.FromInteger
