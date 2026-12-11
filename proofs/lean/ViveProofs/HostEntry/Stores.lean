-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IndexedBuffer.Equality
import Vive.Core.Reference.Typing.ScalarEntry
import Vive.Core.ByteLiterals.Issuance
import ViveProofs.HostEntry.Arguments

/-! Entry memory consists of the interned literals followed by the
    supplied byte and string regions in lexical input order. The same
    table initializes the interpretation used throughout execution. -/
namespace ViveProofs.HostEntry
open Vive.Core Reference
open FrameOccupancy.Composition (Inputs)

def literals (g : Checked) : List Region := g.byteData.toList.map (fun b => .bytes ⟨b⟩)

def table (g : Checked) (xs : List HostInput) := literals g ++ emitted xs

def memory (rows : List Region) : Memory := {regions := (rows.map Region.data).toArray}

theorem Initial.memory (h : Initial graph d inputs args m) : m = memory (table graph inputs) := by
  obtain ⟨extra, fields, rfl⟩ := h
  unfold HostEntry.memory table literals
  congr 1
  apply Array.toList_inj.mp
  simp [fields.emitted, List.map_map, Function.comp_def, Region.data]

theorem Initial.inputs (h : Initial graph proc.decl xs slots m) (forms : HostProducts graph.records)
    (typing : Typing.WellTyped graph name notes) (lookup : graph.findProc? name = some proc) :
    @Inputs (context (table graph xs)) graph.records proc.decl slots := by
  have source := (assigned (table graph xs)).right
  apply h.interpreted forms typing lookup
  simpa only [literals, List.length_map, Array.length_toList, Nat.zero_add] using source

private theorem original {i : Nat} {s : String} {rows : List Region} (hit : rows[i]? = some (.text s)) :
    (memory rows).regions[i]? = some s.toUTF8 := by simp [memory, hit, Region.data]

private theorem region_store (rows : List Region) : Typed.Regions (context rows) (memory rows) (memory rows) := by
  constructor
  · intro i
    constructor
    · rintro other v ⟨s, ⟨j,reg,hit⟩, _⟩ eq
      cases ByteRegion.stored.inj (eq.trans reg)
      exact other s hit
    · intro apart s hit
      let view := ByteView.mk i 0 s.toUTF8.size
      exact apart view ⟨s, ⟨i,rfl,hit⟩, rfl, rfl⟩ rfl
  · rintro v ⟨_, ⟨i,reg,hit⟩, start, size⟩
    have data := original hit
    have valid := (Array.getElem?_eq_some_iff.mp data).1
    refine ⟨?_,rfl⟩
    unfold Interleaving.valid
    rw [reg]
    refine ⟨valid, ?_, by simp [memory, ByteRegion.stored?]⟩
    simp [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, data, start, size]

theorem Initial.stores (h : Initial graph d xs slots m) (pool : ByteLiterals.Interned graph) :
    Typed.Stores (context (table graph xs)) graph m m := by
  rw [h.memory]
  refine ⟨region_store _, .empty (fun _ _ h => h), ?_⟩
  intro q member slot loc b source
  have issued := pool q member slot loc b (by simp [Slot.byteLiteral, source])
  have inside : b.region < (literals graph).length := by
    simpa [literals] using (Array.getElem?_eq_some_iff.mp issued).1
  intro s same
  rw [table, List.getElem?_append_left inside] at same
  simp [literals, issued] at same

/-- In a running activation the descriptor still denotes the same
    string occurrence and the region still holds its complete bytes. -/
theorem string_source {f : Machine.Frame} {r : Resources}
    (h : Initial p d xs args m) (later : Typed.Later (context (table p xs)) r) (stores : Typed.Stores r p m current)
    (active : Typed.Active p root n policy f.proc start f.pc f.slots)
    (declared : (Typing.env p f.proc.decl n.plan).ty i = .host .text)
    (read : readByteView f.slots i = .ok v) :
    ∃ s, Origin (table p xs) v (.text s) ∧ current.regions[v.region]? = some s.toUTF8 ∧
      v.start = 0 ∧ v.length = s.toUTF8.size := by
  have text := active.physical.textRegion declared read
  have kept := stores.regions.kept v text
  rw [later.2] at text
  obtain ⟨s, ⟨i,reg,hit⟩, geometry⟩ := text
  have data := original hit
  rw [← h.memory] at data
  refine ⟨s, ⟨i,reg,hit⟩, ?_, geometry⟩
  have inside : i < current.regions.size := by simpa [reg, ByteRegion.valid] using kept.valid.1
  have same := kept.same
  simp only [reg, ByteRegion.get_stored] at same
  rw [reg, ByteRegion.get_stored?, getElem?_pos current.regions i inside, ← getElem!_pos current.regions i inside, same]
  simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, data, Option.getD_some]

private theorem extract (bs : ByteArray) : (bs.extract 0 bs.size).data = bs.data := by
  simp [ByteArray.extract, ByteArray.copySlice, ByteArray.size, ByteArray.empty, ByteArray.emptyWithCapacity]

private theorem string_bytes (s : String) : (s.toUTF8.extract 0 s.utf8ByteSize).data = s.toUTF8.data := by
  simpa using extract s.toUTF8

/-- Each text comparison at a reached site compares the UTF-8 bytes
    of two original host input occurrences. -/
def Comparison (p : Checked) (xs : List HostInput) (policy : RunPolicy) (s : Slots) (m : Memory) (i j : Nat) :=
  ∃ (a b : ByteView) (left right : String), readByteView s i = .ok a ∧ readByteView s j = .ok b ∧
    Origin (table p xs) a (.text left) ∧ Origin (table p xs) b (.text right) ∧
    runOp policy s m (.host (.textEq i j)) = .ok ⟨left.toUTF8.data == right.toUTF8.data, s, m⟩

theorem comparison {f : Machine.Frame} {r : Resources}
    (h : Initial p d xs args m) (later : Typed.Later (context (table p xs)) r) (stores : Typed.Stores r p m current)
    (active : Typed.Active p root n policy f.proc start f.pc f.slots) (typed : Typing.WellTyped p root n)
    (site : f.proc.code[f.pc]? = some (.step (.host (.textEq i j)) y z)) :
    Comparison p xs policy f.slots current i j := by
  obtain ⟨types, reads⟩ := Typed.local_operands typed active.position.reached site
  obtain ⟨a, b, l, r⟩ := (active.physical.retire _).textInputs types reads
  obtain ⟨x, first, payload, off, len⟩ := string_source h later stores active types.1.1 l
  obtain ⟨y, second, data, pos, size⟩ := string_source h later stores active types.1.2 r
  refine ⟨a, b, x, y, l, r, first, second, ?_⟩
  simp [runOp, hostOp, hostResult, IndexedBuffer.equalBytes_eq, l, r, payload, data, off, pos, len, size, string_bytes,
    Vive.HostView.Operation.destination, bind, Except.bind, pure, Except.pure]

end ViveProofs.HostEntry
