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

/-- Filling a fixed slice calls one worker on the destination and resets the
    write cursor before the next byte is read. -/
structure BlockCall (p : CheckedProc) (site : Site p) where
  callee : String
  start : UInt64
  stop : UInt64
  bound : site.loop.writeStop = .lit stop
  nonempty : start < stop
  route : ∃ reset next callNo setNo,
    p.code[site.loop.writeExit]? = some (.step (.call callee [] [site.loop.dst] []) reset callNo) ∧
    p.code[reset]? = some (.step (.set site.loop.written (.lit start)) next setNo) ∧
    (next = site.head ∨ p.code[next]? = some (.jump site.head))

def blockCall? {p : CheckedProc} (site : Site p) : Option (BlockCall p site) :=
  match bound : site.loop.writeStop, invoked : p.code[site.loop.writeExit]? with
  | .lit stop, some (.step (.call callee [] [dst] []) reset callNo) =>
    match resetAt : p.code[reset]? with
    | some (.step (.set cursor (.lit start)) next setNo) =>
      if h : dst = site.loop.dst ∧ cursor = site.loop.written ∧ start < stop then
        let make := fun (back : next = site.head ∨ p.code[next]? = some (.jump site.head)) =>
          BlockCall.mk callee start stop bound h.2.2
            ⟨reset,next,callNo,setNo,h.1 ▸ invoked,h.2.1 ▸ resetAt,back⟩
        if direct : next = site.head then some (make (Or.inl direct))
        else match back : p.code[next]? with
          | some (.jump pc) => if eq : pc = site.head then some (make (Or.inr (eq ▸ back))) else none
          | _ => none
      else none
    | _ => none
  | _, _ => none

/-- A run of whole blocks stays within the input and leaves precisely the
    suffix shorter than one block to the original loop. -/
theorem complete_blocks {i limit width : Nat} (inside : i ≤ limit) (positive : 0 < width) :
    let n := width * ((limit-i)/width)
    i+n ≤ limit ∧ limit-(i+n) < width := by
  have partition := Nat.div_add_mod (limit-i) width
  have tail := Nat.mod_lt (limit-i) positive
  dsimp
  omega

/-- Each complete block overwrites scratch before its callback. A streaming
    implementation can keep just the state between blocks and must expose
    the last callback's entire result at the end. -/
theorem complete_block_scratch (step : σ → β → σ × τ) (initial : σ × τ)
    (earlier : List β) (last : β) :
    (earlier ++ [last]).foldl (fun frame block => step frame.1 block) initial =
      step (earlier.foldl (fun state block => (step state block).1) initial.1) last := by
  have states (blocks : List β) (frame : σ × τ) :
      (blocks.foldl (fun x b => step x.1 b) frame).1 =
        blocks.foldl (fun s b => (step s b).1) frame.1 := by
    induction blocks generalizing frame with
    | nil => rfl
    | cons block rest ih => exact ih (step frame.1 block)
  rw [List.foldl_append]
  exact congrArg (fun state => step state last) (states earlier initial)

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

