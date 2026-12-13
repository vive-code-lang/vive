-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.Operands

namespace Vive.Core.Native

private def fitted (s : Loops.Storage.Sites) := s!"vv_links_fit_{s.metadata}"

private def ready (s : Loops.Storage.Sites) := s!"vv_ready_{s.metadata}"
private def saved (s : Loops.Storage.Sites) := s!"vv_next_{s.metadata}"

def Emitter.storagePrelude (e : Emitter) : List String :=
  e.loops.storage.sites.toList.map fun s =>
    let record := e.place s.root
    let mask := s!"{record}->{(e.labels s.root).field s.schema.mask}"
    let extent := s!"{record}->{(e.labels s.root).field s.schema.words}.len"
    let capacity := s!"{record}->{(e.labels s.root).field s.schema.cells}.cap"
    let gate := s!"  const bool {fitted s} = {mask} < {extent} && {capacity} <= {extent} - {mask} - 1;"
    if s.readAhead then gate ++ s!" bool {ready s} = false; uint64_t {saved s} = 0;" else gate

/-- The ordinary check remains the fallback for a descriptor whose shape
does not satisfy the version's geometry. -/
def Emitter.storageSite? (e : Emitter) (pc : Nat) (op : Op) : Option Loops.Storage.Sites :=
  (e.loops.storage.guardAt? pc).filter fun site =>
    match e.proc.code[pc]?,op with
    | some (.step (.load _ v i) ..),.load _ a j =>
      site.metadata == pc && v == a && decide (i = j)
    | _,_ => false

def Emitter.storageLoad (e : Emitter) (pc : Nat) (op : Op) (test dst value : String) : String × String :=
  let read := s!"{dst} = {value};"
  match e.storageSite? pc op with
  | none => (test,read)
  | some s =>
    let take := s!"{dst} = {saved s}; {ready s} = false;"
    let stmt := if s.readAhead then "if (" ++ ready s ++ ") { " ++ take ++ " } else { " ++ read ++ " }" else read
    -- With read-ahead, only a queued word bypasses the ordinary load check.
    let bypass := if s.readAhead then ready s else fitted s
    (s!"(({test}) || {bypass})",stmt)

/-- Queue a read only after the matching checked borrow has succeeded.
    Its destination may change, so sample the index and base first. -/
def Emitter.storageNext? (e : Emitter) (pc : Nat) (op : Op) : Option Loops.Storage.Sites :=
  (e.loops.storage.sites.find? (·.cell == pc)).filter fun s => s.readAhead &&
    match e.proc.code[pc]?,op with
    | some (.step (.borrowCell d v (.reg i)) ..), .borrowCell c a (.reg j) => d == c && v == a && i == j
    | _,_ => false

def Emitter.storageNext (e : Emitter) (pc : Nat) (op : Op) (index : String) : String :=
  (e.storageNext? pc op).elim "" fun s =>
    let root := e.place s.root
    let offset := s!"{root}->{(e.labels s.root).field s.schema.mask} + UINT64_C(1) + {index}"
    let value := s!"{root}->{(e.labels s.root).field s.schema.words}.data[{offset}]"
    s!"{ready s} = {fitted s}; {saved s} = {ready s} ? {value} : 0; "

end Vive.Core.Native
