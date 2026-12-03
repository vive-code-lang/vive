-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Exports.Source
import ViveProofs.Expressions.Structured
import ViveProofs.Expressions.Reader

/-! The lexical reader and the C reader can refer to the same selected
    procedure. Its finite results then have an interpretation directly
    in the original typed brace body. -/
namespace ViveProofs.Exports
open Vive.Core Reference Vive.Compiler.Correspondence
open Renderer.Workers (raw)
open Vive.C.Scalar

private theorem bind_words (bound : Carriers ds xs) (words : IntDomain.octet ∉ ds) :
    arguments ds xs = Lexical.callArgs (xs.map intWord) := by
  apply Array.ext_getElem?
  intro i
  simp only [Lexical.callArgs, List.getElem?_toArray]
  by_cases inside : i < ds.length
  · have hit : ds[i]? = some ds[i] := getElem?_pos ..
    obtain ⟨n, val, _⟩ := bound.range _ _ hit
    have word : ds[i] ≠ IntDomain.octet := fun eq => words (eq ▸ List.getElem_mem ..)
    rw [argument hit val]
    simp [List.getElem?_append, bound.length, inside, integerValue, word]
    exact congrArg intWord (List.getElem?_eq_some_iff.mp val).2.symm
  · have rest := bound.length
    by_cases last : i = ds.length
    · simp [arguments, last, rest]
    · have size : ds.length + 1 ≤ i := by omega
      rw [Array.getElem?_eq_none (by simp [size]), List.getElem?_eq_none (by simp [rest, size])]

private theorem observation {slots : Slots} {i : Nat} {result : Option UInt64} (stored : slots[i]? = some (result.map Value.word)) :
    sourceResult i result.isSome slots = result := by
  cases result <;> simp [sourceResult,stored,raw]

section Artifact
variable (c : Artifact graph target action)
  (lex : Lexical.Validation program graph symbol root target)

theorem Artifact.input_arity : c.call.inputs.length = lex.entry.profile.arity := by
  have n := width c
  have arity := lex.entry.valid.arity
  have scalar : lex.entry.profile.result.width = 1 := lex.formOk.2
  change lex.entry.proc.decl.args.length = lex.entry.profile.arity + lex.entry.profile.result.width at arity
  rw [scalar] at arity
  rw [Option.some.inj (c.found.symm.trans lex.selected)] at n
  omega

include lex in
/-- The lexical program evaluates to a word or refusal exactly when the
    public C call returns the corresponding status and visible result. -/
theorem Artifact.lexical_iff (words : IntDomain.octet ∉ c.call.inputs)
    (bound : Carriers c.call.inputs xs) (good : valid c.call.inputs xs)
    (dstReady : Writable c.call.adapter.result dst caller) :
    program.returns root (xs.map intWord) value ↔
      ∃ fuel out, c.run xs dst caller fuel = .returned value.isSome out ∧ hostResult dst value.isSome out = value := by
  have arity : (xs.map intWord).length = c.call.inputs.length := by simp [bound.length]
  have len := arity.trans (input_arity c lex)
  rw [c.selected_iff (policy := {}) (m := {}) bound good dstReady, bind_words bound words, ←arity]
  simp only [Answer, AnswerWith, completed_iff_exec lex.selected]
  constructor
  · intro source
    obtain ⟨fuel,slots,ran,result⟩ := (lex.exec_iff (policy := {}) (mem := {}) len).mp source
    exact ⟨slots,⟨fuel,ran⟩,observation result⟩
  · rintro ⟨_,⟨fuel,done⟩,observed⟩
    have run := Provider.Execution.of_exec (host := ()) (oracle := Provider.closed) done
    obtain ⟨v,_,read,result,eq,_⟩ := lex.backward len run
    obtain ⟨ok,same⟩ := Machine.Stop.returned.inj eq
    rw [ok, same, observation result.1] at observed
    rwa [observed] at read

end Artifact

def scalarInputs (args : List UInt64) : List Int := args.map (fun x => (x.toNat : Int))

private theorem scalar_words (args : List UInt64) : (scalarInputs args).map intWord = args := by
  simp [scalarInputs, List.map_map, Function.comp_def, Renderer.intWord_nat]

private theorem word_inputs {ds : List IntDomain} (full : ∀ d ∈ ds, d = .word)
    (args : List UInt64) (size : args.length = ds.length) :
    Carriers ds (scalarInputs args) ∧ valid ds (scalarInputs args) := by
  have bounds (i : Nat) d (found : ds[i]? = some d) :
      ∃ n, (scalarInputs args)[i]? = some n ∧ Arithmetic.InRange d.rep n ∧ d.lo ≤ n ∧ n ≤ d.hi := by
    have inside : i < args.length := by rw [size]; exact (List.getElem?_eq_some_iff.mp found).1
    have rng := Renderer.word_range args[i]
    rw [full d (List.mem_iff_getElem?.mpr ⟨_,found⟩)]
    exact ⟨args[i].toNat, by simp [scalarInputs, inside], rng, rng⟩
  refine ⟨⟨by simp [scalarInputs, size], ?_⟩,valid_iff.mpr ?_⟩
  · intro i d hit
    obtain ⟨n, got, fit, _⟩ := bounds i d hit
    exact ⟨n,got,fit⟩
  · intro i d hit
    obtain ⟨n, got, _, range⟩ := bounds i d hit
    exact ⟨n,got,range⟩

/-- A worker accepting one unsigned word for each source parameter. -/
structure WordCall (graph : Checked) (target : String) (output : Result Vive.C.Export) where
  code : Artifact graph target output
  words : ∀ d ∈ code.call.inputs, d = .word

def Artifact.wordCall (c : Artifact graph target output) : Result (WordCall graph target output) :=
  if words : ∀ d ∈ c.call.inputs, d = .word then .ok ⟨c,words⟩
  else .error "lexical scalar parameters require word carriers"

namespace WordCall
variable (v : WordCall graph target output)
  (lex : Lexical.Validation program graph symbol root target)

private theorem bound (count : xs.length = lex.entry.profile.arity) :
    Carriers v.code.call.inputs (scalarInputs xs) ∧ valid v.code.call.inputs (scalarInputs xs) :=
  word_inputs v.words xs (count.trans (v.code.input_arity lex).symm)

/-- For every tuple of unsigned 64-bit words of the declared arity,
    the lexical program and the C function have exactly the same
    terminating observations. The caller supplies one result object. -/
theorem returns_iff (xs : List UInt64) (count : xs.length = lex.entry.profile.arity)
    (out : Writable v.code.call.adapter.result dst caller) :
    program.returns root xs value ↔ ∃ fuel final,
      v.code.run (scalarInputs xs) dst caller fuel = .returned value.isSome final ∧
        hostResult dst value.isSome final = value := by
  have words : IntDomain.octet ∉ v.code.call.inputs := by
    intro member
    cases v.words _ member
  obtain ⟨fit, good⟩ := v.bound lex count
  simpa only [scalar_words] using v.code.lexical_iff lex words fit good out

private theorem status (p : Publication ty i dst caller slots ok final) : (hostResult dst ok final).isSome = ok := by
  cases p <;> simp [hostResult, put]

/-- When the lexical program has no finite return, the C worker remains
    active at every finite block budget, and conversely. -/
theorem continues_iff (xs : List UInt64) (count : xs.length = lex.entry.profile.arity)
    (out : Writable v.code.call.adapter.result dst caller) :
    (∀ value, ¬ program.returns root xs value) ↔
      ∀ fuel, ∃ st, v.code.run (scalarInputs xs) dst caller fuel = .running st := by
  constructor
  · intro infinite fuel
    obtain ⟨fit, good⟩ := v.bound lex count
    have h := v.code.agreement (policy := {}) (m := {}) fit good out fuel
    cases ran : v.code.run (scalarInputs xs) dst caller fuel with
    | running st => exact ⟨_,rfl⟩
    | undefined => rw [ran] at h; exact h.elim
    | returned ok final =>
      rw [ran] at h
      obtain ⟨_,_,pub⟩ := h
      let value := hostResult dst ok final
      have which : value.isSome = ok := status pub
      have returned := (v.returns_iff lex (value := value) xs count out).mpr
      rw [which] at returned
      exact (infinite value (returned ⟨fuel,final,ran,rfl⟩)).elim
  · intro running value returned
    obtain ⟨fuel,_,ran,_⟩ := (v.returns_iff lex xs count out).mp returned
    obtain ⟨_,more⟩ := running fuel
    rw [more] at ran
    cases ran

end WordCall

/-- A lexical program and the C export of its retained declaration. -/
structure ValueCall (s : Surface.Selected input src catalog root) (r : Request)
    extends WordCall s.graph root (r.emit input root) where
  body : Lexical.ProgramCertificate catalog s.graph s.named root
  source : Expression.Source
  read : catalog.retained root = .ok (.value source)

def certifyValue (s : Surface.Selected input src catalog root) (r : Request) : Result (ValueCall s r) := do
  let body ← Expressions.structuredProgram s
  let code ← (← certify s r).wordCall
  match src : catalog.retained root with
  | .ok (.value source) => return ⟨code,body,source,src⟩
  | .ok _ => throw "expected a retained value declaration"
  | .error why => throw why

namespace ValueCall
variable {s : Surface.Selected input src catalog root} (v : ValueCall s r)

theorem retained_arity : v.body.entry.profile.arity = v.source.fn.params.size := by
  obtain ⟨_, hit, declared, _⟩ := v.body.retained
  cases Except.ok.inj (hit.symm.trans v.read)
  exact v.body.formOk.1.trans (Lexical.Procedure.param_count declared)

theorem returns_iff (xs : List UInt64) (count : xs.length = v.source.fn.params.size)
    (out : Writable v.code.call.adapter.result dst caller) :
    (Lexical.Program.read catalog).returns root xs value ↔ ∃ fuel final,
      v.code.run (scalarInputs xs) dst caller fuel = .returned value.isSome final ∧
        hostResult dst value.isSome final = value :=
  v.toWordCall.returns_iff v.body xs (count.trans v.retained_arity.symm) out

theorem continues_iff (xs : List UInt64) (count : xs.length = v.source.fn.params.size)
    (out : Writable v.code.call.adapter.result dst caller) :
    (∀ value, ¬ (Lexical.Program.read catalog).returns root xs value) ↔
      ∀ fuel, ∃ st, v.code.run (scalarInputs xs) dst caller fuel = .running st :=
  v.toWordCall.continues_iff v.body xs (count.trans v.retained_arity.symm) out

/-- Read the expression fragment with a total mathematical evaluator. -/
def expression : Result (Expressions.WordProcedure v.source v.body.entry.proc) := do
  Expressions.fromExpression (← Expression.certify v.source v.body.entry.proc)

private theorem supplied_words (xs : List UInt64) : Words xs.length (Lexical.callArgs xs) := by
  intro i hi
  exact ⟨xs[i],by simp [Lexical.callArgs,List.getElem?_append,hi]⟩

/-- A validated expression body terminates on every input tuple. Both
    lexical execution and the emitted C call deliver its mathematical answer. -/
theorem total (expr : Expressions.WordProcedure v.source v.body.entry.proc) (xs : List UInt64)
    (count : xs.length = v.source.fn.params.size) (out : Writable v.code.call.adapter.result dst caller) :
    let answer := expr.answer (Lexical.callArgs xs)
    (Lexical.Program.read catalog).returns root xs answer ∧ ∃ fuel final,
      v.code.run (scalarInputs xs) dst caller fuel = .returned answer.isSome final ∧
        hostResult dst answer.isSome final = answer := by
  obtain ⟨cost,slots,ran,got⟩ := expr.exec (p := s.graph) (policy := {}) (m := {}) (args := Lexical.callArgs xs)
    (by simp [Lexical.callArgs,count]) (count ▸ supplied_words xs) (by simp [Lexical.callArgs,←count])
  rw [←count] at got
  have lexical := (v.body.exec_iff (policy := {}) (mem := {}) (count.trans v.retained_arity.symm)).mpr ⟨_,slots,ran 0,got⟩
  exact ⟨lexical,(v.returns_iff xs count out).mp lexical⟩

end ValueCall
/-- Capture the original brace source and certify its public C function. -/
structure TextCall (text root : String) (req : Request) where
  source : Surface.BraceTranslation text root
  value : ValueCall source.selected req

def certifyText (text root : String) (req : Request) : Result (TextCall text root req) := do
  let source ← Surface.certifyBrace text root
  return ⟨source, ← certifyValue source.selected req⟩

theorem TextCall.original (call : TextCall text root req) : call.value.source = call.source.body := by
  have retained := call.value.read
  simp [Catalog.retained, call.source.source, bind, Except.bind, pure, Except.pure] at retained
  exact retained.symm

end ViveProofs.Exports
