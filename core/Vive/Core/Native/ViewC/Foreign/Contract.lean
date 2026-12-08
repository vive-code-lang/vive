-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Foreign.Stage
import Vive.Core.Native.ViewC.Public
import Vive.Core.Native.ScalarC.Hosted.Contract
import Vive.Core.Reference.Interleaving.Memory

/-!
# Contract for a synchronous borrowed-byte provider

The source gives the host its ordered word, readable-view and
writable-view arguments, with vacant positions for staged word
outputs. For a nonempty view the region, offset and length are
observable. Empty views can have a null data pointer. The service
must respect that representation choice. Its return can edit
the mutable coordinates on either exit while retaining the heap
shape and all descriptors.
-/
namespace Vive.Core.Native.ViewC.Foreign
open Reference
open C.Views.Foreign (Host Input Output normalize canonical)
open ScalarC.Hosted (Ports ports positions produce Writes)

def supported (d : Proc) (a : Slot) :=
  a.ty == .word || (a.ty.isByteView && d.foreignMode.borrowsBytes && a.live && d.liveOnExit true a && d.liveOnExit false a)

abbrev Direct (d : Proc) := d.args.all (supported d) ∧ Provider.direct d ∧ d.callback.isNone ∧ d.cCall?.isNone

structure Profile where
  modes : Ports
  kinds : List (Option C.Views.Kind)
  deriving DecidableEq

def profile (d : Proc) : Profile := ⟨ports d,d.args.map (kind? ∘ (·.ty))⟩

abbrev Catalog := String → Option Profile

def catalog (p : Checked) : Catalog := fun sym => p.procs.findSome? fun q =>
  match q.decl.nativeLeaf with
  | some (.external name) => if name = sym ∧ Direct q.decl then some (profile q.decl) else none
  | _ => none

def Consistent (reg : Catalog) (q : CheckedProc) : Prop :=
  match q.decl.nativeLeaf with
  | some (.external name) => reg name = none ∨ reg name = some (profile q.decl) ∧ Direct q.decl
  | _ => True

instance : Decidable (Consistent reg q) := by unfold Consistent; split <;> infer_instance
abbrev Covers (reg : Catalog) (p : Checked) := ∀ q ∈ p.procs, Consistent reg q

def encode : Value → Option C.Views.Value
  | .word n => some (.word n)
  | .byteView v => v.region.stored?.map fun r => normalize (.view ⟨some ⟨r,v.start⟩, v.length.toUInt64⟩)
  | _ => none

def request (ps : Profile) (slots : Slots) (m : Memory) : Input :=
  let args := (positions ps.modes).map fun r => r.bind fun j => slots[j]?.join.bind encode
  ⟨args.toArray,m.regions⟩

def permitted (ps : Profile) (xs : Slots) (region : ByteRegion) (offset : Nat) :=
  ∃ (j : Nat) (v : ByteView), ps.kinds[j]? = some (some (.bytes true)) ∧ xs[j]? = some (some (.byteView v)) ∧
    Interleaving.covers v region offset

def edited (m : Memory) (r : Output) := {m with regions := r.heap}

def oracle (registry : Catalog) (host : Host σ) : Provider.Oracle σ
  | .external name, args, m, state, out, final =>
    ∃ ps reply, registry name = some ps ∧ host name (request ps args m) state reply final ∧
      out = ⟨reply.words.ok,produce ps.modes args reply.words,edited m reply⟩
  | _, _, _, _, _, _ => False

structure Supplies (registry : Catalog) (host : Host σ) : Prop where
  empty : ∀ name args st r after, host name args st r after ↔ host name (canonical args) st r after
  writes : ∀ {name ps xs m st r after}, registry name = some ps → host name (request ps xs m) st r after →
    Writes ps.modes r.words ∧ Interleaving.Confined (permitted ps xs) m (edited m r)

end Vive.Core.Native.ViewC.Foreign
