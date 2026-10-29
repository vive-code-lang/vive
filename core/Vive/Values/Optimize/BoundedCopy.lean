-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Values.Optimize.WordUpdate

/-! Batch the straight-line prefix of a byte-copy loop with two exit tests.
    The destination test runs after the store, so it wins when both cursors
    reach their limits on the same iteration. -/
namespace Vive.Values.BoundedCopy

structure Loop (p : CheckedProc) (head : Nat) where
  src : Nat
  dst : Nat
  read : Nat
  written : Nat
  byte : Nat
  readStop : Arg
  writeStop : Arg
  readExit : Nat
  writeExit : Nat
  postTest : Nat
  distinct : [read, written, byte].Nodup
  stable : ∀ i ∈ [read, written, byte], readStop ≠ .reg i ∧ writeStop ≠ .reg i
  path : ∃ load store first second loadNo storeNo firstNo secondNo a b,
    p.code[head]? = some (.step (.cmp .lt (.reg read) readStop) load readExit) ∧
    p.code[load]? = some (.step (.byteLoad byte src (.reg read) .u8) store loadNo) ∧
    p.code[store]? = some (.step (.byteStore dst (.reg written) (.reg byte) .u8) first storeNo) ∧
    WordUpdate.At p first a 1 second firstNo ∧ WordUpdate.At p second b 1 postTest secondNo ∧
    ((a = read ∧ b = written) ∨ (a = written ∧ b = read)) ∧
    p.code[postTest]? = some (.step (.cmp .lt (.reg written) writeStop) head writeExit)

def find? (p : CheckedProc) (head : Nat) : Option (Loop p head) := do
  match header : p.code[head]? with
  | some (.step (.cmp .lt (.reg read) readStop) load readExit) =>
    match readAt : p.code[load]? with
    | some (.step (.byteLoad byte src (.reg i) .u8) store loadNo) =>
      match writeAt : p.code[store]? with
      | some (.step (.byteStore dst (.reg written) (.reg value) .u8) first storeNo) =>
        let a ← WordUpdate.read? p first
        let b ← WordUpdate.read? p a.yes
        match testAt : p.code[b.yes]? with
        | some (.step (.cmp .lt (.reg j) writeStop) back writeExit) =>
          if shape : i = read ∧ value = byte ∧ j = written ∧ back = head ∧ a.delta = 1 ∧ b.delta = 1 ∧
              ((a.slot = read ∧ b.slot = written) ∨ (a.slot = written ∧ b.slot = read)) then
            if live : [read,written,byte].Nodup ∧
                ∀ k ∈ [read,written,byte], readStop ≠ .reg k ∧ writeStop ≠ .reg k then
              return ⟨src,dst,read,written,byte,readStop,writeStop,readExit,writeExit,b.yes,live.1,live.2,by
                obtain ⟨rfl,rfl,rfl,rfl,firstOne,secondOne,order⟩ := shape
                exact ⟨load,store,first,a.yes,loadNo,storeNo,a.no,b.no,a.slot,b.slot,
                  header,readAt,writeAt,firstOne ▸ a.atPC,secondOne ▸ b.atPC,order,testAt⟩⟩
            else none
          else none
        | _ => none
      | _ => none
    | _ => none
  | _ => none

structure Site (p : CheckedProc) where
  head : Nat
  loop : Loop p head

def select (p : CheckedProc) : List (Site p) := Id.run do
  unless p.decl.args.any (·.ty == .mutbytes) || p.decl.locals.any (·.ty == .mutbytes) do return []
  let mut sites := []
  for head in [:p.code.size] do
    if let some (.step (.cmp .lt (.reg _) _) ..) := p.code[head]? then
      if let some loop := find? p head then sites := ⟨head,loop⟩ :: sites
  return sites

/-- Large handlers with a backward edge can carry a second loop's live
    registers into the byte-copy loop when the backend inlines them. -/
def outlineBoundary (p : CheckedProc) : Bool :=
  p.code.size ≥ 32 && p.code.toList.zipIdx.any fun (ins,pc) =>
    (ins.mapEdges () (fun _ _ => ())).any (fun e => e.1 ≤ pc)

/-- Use the smaller of each view size and loop limit as the corresponding
    stop. Every earlier pair of indices takes the original load and store.
    At the endpoint a limit is reached or the next scalar access can refuse. -/
theorem prefix_exits {i j readStop writeStop : Nat} (hr : i < readStop) (hw : j < writeStop) :
    let n := min (readStop-i) (writeStop-j)
    0 < n ∧ (∀ k < n, i+k < readStop ∧ j+k < writeStop) ∧
    i+n ≤ readStop ∧ j+n ≤ writeStop ∧ (j+n = writeStop ∨ i+n = readStop) := by
  dsimp
  by_cases first : readStop-i ≤ writeStop-j
  · rw [Nat.min_eq_left first]
    exact ⟨by omega, fun k h => ⟨by omega, by omega⟩, by omega, by omega, Or.inr (by omega)⟩
  · rw [Nat.min_eq_right (by omega)]
    exact ⟨by omega, fun k h => ⟨by omega, by omega⟩, by omega, by omega, Or.inl (by omega)⟩

end Vive.Values.BoundedCopy

