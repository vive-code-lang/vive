-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Mapped
import ViveProofs.ABI.Mapped.Bodies.Publication
import ViveProofs.ABI.Mapped.Bodies.Footprint
import ViveProofs.ABI.Tuple.Packet

/-!
# Complete invocation through the C application mapping (VC-013)

The file reader retains the checked graph and the issued unit. The
paired labels cover its public worker and every helper it can call.
After an admitted preflight, the host lends initialized fields, arrays
and bytes representing the logical inputs. At every instruction budget
the public C result agrees with the selected Reference invocation.
-/
namespace ViveProofs.ABI.Mapped.Bodies
open Vive.Core Native.MappedC Native.MappedC.Bodies Reference Reference.Machine
open Vive.C.Mapped (Heap Kind Wrapper)
open Vive.C.Mapped.Body (Space)
open Vive.C.Scalar (Store TupleResult)
open Vive.Compiler.Rendered (Request)
variable {input : Checked} {name : String} {req : Request}

def program (e : Export input name req issued_) :=
  inventory e.graph e.binding e.product.unit.definitions

abbrev CheckedBody (e : Export input name req issued_) := Entry (program e) name e.wrapper

def check (e : Export input name req issued_) : Result (CheckedBody e) :=
  attach (program e) name e.wrapper

structure Files (files : Vive.Source.Files) (spec name symbol : String) (style : Bool) where
  captured : Mapped.Files files spec name symbol style
  body : CheckedBody captured.issued

def certifyFiles (files : Vive.Source.Files) (spec name symbol : String) (style := false) :
    Result (Files files spec name symbol style) := do
  let c ← Mapped.certifyFiles files spec name symbol style
  return ⟨c,← check c.issued⟩

/-- Project the emitted public reply to the status and success words of a host report. -/
def runStatus (product : Vive.C.Export) (inputs : List Kind) (header : String) (clang : Bool)
    (hints : Vive.C.Scalar.Helpers) (heap : Heap) (space : Space) (caller : Store) (fuel : Nat)
    (words : Vive.C.Scalar.Helpers := .specified) (loops : Vive.C.Mapped.Body.LoopHelpers := .standard) : Option TupleResult := do
  let (wrap,rt) ← Mapped.parse product inputs header clang hints
  return statusView wrap (wrap.runBody product.unit.definitions rt heap space caller fuel words loops)

variable (e : Export input name req issued_) (c : CheckedBody e)
variable (runtime : Vive.C.Views.Runtime.Checked clang header) (hints : Vive.C.Scalar.Helpers)
variable {space : Space} {mem : Memory} {heap : Heap} {caller : Store} {xs : List Value} {policy : RunPolicy}

/-- Every selected helper has a complete definition in the issued C
text. The same parser supplies its executable control-flow graph. -/
theorem definition (hit : (program e).lookup key = some ctx) :
    ∃ text, Exports.Occurs text e.product.code ∧ Vive.C.Mapped.Body.Parser.parse text = some ctx.worker := by
  have found := (Inventory.contains hit).2
  obtain ⟨text,mem_,parse_⟩ := List.mem_filterMap.mp (List.mem_of_find?_eq_some found)
  exact ⟨text,Exports.inUnit _ mem_,parse_⟩

theorem selected : c.group.root.proc = e.proc := by
  have h := (Inventory.contains c.group.selected).1
  change e.graph.findProc? name = some c.group.root.proc at h
  have found := e.found
  rw [Checked.procedure,h] at found
  exact Except.ok.inj found

include runtime in
/-- A rejected preflight needs no representation of the worker's
inputs. Neither invocation nor publication occurs. -/
theorem refusal (sized : e.loans.Sized heap) (bad : ¬e.loans.Admitted heap) (fuel : Nat) :
    runStatus e.product e.image.args header clang hints heap space caller fuel =
      some (Tuple.declined e.byValue e.image.count caller) := by
  have no := mt (e.allows runtime hints sized).mp bad
  have eq := Vive.C.Mapped.Guards.defined e.image.ordered (runtime.library.link hints) heap
  change Vive.C.Mapped.evaluate e.loans _ heap e.wrapper.checks.sequence = _ at eq
  rw [eq,Option.some.injEq] at no
  rw [Bool.eq_false_iff.mpr no] at eq
  change Vive.C.Mapped.evaluate e.image.wrapper.footprints _ heap e.image.wrapper.checks.sequence = some false at eq
  simp [runStatus,statusView,e.parsed runtime hints,Wrapper.runBody,eq,Wrapper.refusal,Tuple.declined,Export.wrapper,
    e.image.style,e.image.output,Export.byValue]

def source (e : Export input name req issued_) (policy : RunPolicy) (xs : List Value) (mem : Memory) (fuel : Nat) :=
  exec e.graph policy fuel (frame e.proc (arguments xs e.image.count)) [] mem

include runtime in
/-- The body certificate may use a graph selected by a particular
caller. It always checks the definitions of this exact issued unit. -/
theorem invoke (native : Entry (withSchema graph schema e.product.unit.definitions) name e.wrapper)
    (sized : e.loans.Sized heap) (ok : e.loans.Admitted heap)
    (size : args.size = native.group.root.proc.decl.args.length)
    (slots : Holds schema space mem (inputs native.group.root.proc) (e.wrapper.cells heap)
      (entrySlots native.group.root.proc args))
    (objects : ¬e.byValue → Tuple.Writable (e.wrapper.destinations heap) caller e.image.count) (fuel : Nat) :
    ∃ result, runStatus e.product e.image.args header clang hints heap space caller fuel = some result ∧
      Tuple.Behavior e.byValue (e.wrapper.destinations heap) caller e.wrapper.arity e.image.count mem
        (exec graph policy fuel (frame native.group.root.proc args) [] mem) result := by
  have same := workers_agree (policy := policy) native.group size slots fuel
  have yes := (e.allows runtime hints sized).mpr ok
  change Vive.C.Mapped.evaluate e.wrapper.footprints _ heap _ = some true at yes
  have k : e.wrapper.count = e.image.count := e.image.output
  have mode : e.wrapper.byValue = e.byValue := e.image.style
  have apart : ¬e.byValue → Tuple.Distinct (e.wrapper.destinations heap) e.image.count :=
    fun ptr => separate e.image ptr ok
  rw [← mode,← k] at objects apart
  have receipt := observed native same objects apart
  rw [mode,k] at receipt
  refine ⟨_,?_,receipt⟩
  simp [runStatus,e.parsed runtime hints,Wrapper.runBody,yes]

include runtime c in
/-- Whole-wrapper correspondence. An admitted call can continue,
refuse with unmodified caller cells, or succeed with its initialized
logical result words in the struct or the designated objects. -/
theorem behavior (sized : e.loans.Sized heap) (ok : e.loans.Admitted heap)
    (repr_ : Represents (program e).schema e.proc e.wrapper space heap mem xs)
    (objects : ¬e.byValue → Tuple.Writable (e.wrapper.destinations heap) caller e.image.count) (fuel : Nat) :
    ∃ result, runStatus e.product e.image.args header clang hints heap space caller fuel = some result ∧
      Tuple.Behavior e.byValue (e.wrapper.destinations heap) caller e.wrapper.arity e.image.count mem
        (source e policy xs mem fuel) result := by
  have chosen := selected e c
  rw [← chosen] at repr_
  obtain ⟨size,slots⟩ := entry c.form repr_
  have k : e.wrapper.count = e.image.count := e.image.output
  have result := invoke (policy := policy) e runtime hints c sized ok size slots objects fuel
  rwa [chosen,k] at result

include runtime c in
/-- On declared refusal the raw C struct has its marker and every published
    word. Unselected members are zero, and caller storage is unchanged. -/
theorem declared_refusal (sized : e.loans.Sized heap) (ok : e.loans.Admitted heap)
    (repr_ : Represents (program e).schema e.proc e.wrapper space heap mem xs)
    (declared : e.proc.decl.errorSlots e.byValue = some fields)
    (returned : source e policy xs mem fuel = .ok (.returned false slots,mem)) :
    e.wrapper.runBody e.product.unit.definitions (runtime.library.link hints) heap space caller fuel =
      .refused (errorValues fields slots) caller := by
  have chosen := selected e c
  rw [← chosen] at repr_
  obtain ⟨size,held⟩ := entry c.form repr_
  have same := workers_agree (policy := policy) c.group size held fuel
  have k : e.wrapper.count = e.image.count := e.image.output
  have yes := (e.allows runtime hints sized).mpr ok
  change Vive.C.Mapped.evaluate e.wrapper.footprints _ heap _ = some true at yes
  rw [Wrapper.runBody,yes]
  apply refused_body c.form same _ (e.image.errors.trans declared)
  rwa [chosen,k]

include runtime c in
/-- Status and success words agree at the same instruction budget. -/
theorem packet_iff (sized : e.loans.Sized heap) (ok : e.loans.Admitted heap)
    (repr_ : Represents (program e).schema e.proc e.wrapper space heap mem xs)
    (objects : ¬e.byValue → Tuple.Writable (e.wrapper.destinations heap) caller e.image.count) (fuel : Nat) :
    Tuple.Answered e.wrapper.arity e.image.count mem (source e policy xs mem fuel) packet ↔
      ∃ result, runStatus e.product e.image.args header clang hints heap space caller fuel = some result ∧
        Tuple.Reply e.byValue e.image.count (e.wrapper.destinations heap) caller result packet := by
  obtain ⟨r,ran,h⟩ := behavior (policy := policy) e c runtime hints sized ok repr_ objects fuel
  rw [← h.packet_iff,ran]
  simp

end ViveProofs.ABI.Mapped.Bodies
