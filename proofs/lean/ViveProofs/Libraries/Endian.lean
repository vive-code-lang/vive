-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Module
import ViveProofs.Libraries.Contract
import Vive.Core.Reference.Library.Endian.Reader
import Vive.Core.Reference.Library.Endian.RoundTrip

/-! Variable-width unsigned fields in the two ordinary Surface codecs.
    The successful interpretation is a base-256 integer. The memory
    contract includes every byte outside the field. -/
namespace ViveProofs.Libraries.Endian
open Vive.Core Reference Library.Endian
variable {o : Supplied.Origin} {s : Supplied.Snapshot o}

def declaration (e : Entry s root) (q : Operation) : Bool :=
  match q,e.source.fn.params.toList,e.source.fn.result with
  | .read,[(_,v),(_,w)],.result ok err =>
    (e.modes == ([.view,.value] : List Vive.Surface.ParamMode)) && (Libraries.kind e.source.types v == Libraries.Kind.bytes) &&
    (e.interval w == some (1,8)) && (e.interval ok == some (0,2^64-1)) && (e.interval err == some (0,1))
  | .write,[(_,v),(_,w),(_,x)],.result ok err =>
    (e.modes == ([.edit,.value,.value] : List Vive.Surface.ParamMode)) && (Libraries.kind e.source.types v == Libraries.Kind.mutbytes) &&
    (e.interval w == some (1,8)) && (e.interval x == some (0,2^64-1)) && (ok == w) && (e.interval err == some (0,1))
  | _,_,_ => false

structure Certificate (s : Supplied.Snapshot o) (root : String) (f : Format) (q : Operation) where
  entry : Entry s root
  signature : declaration entry q
  worker : Library.Endian.Certificate entry.graph entry.proc f q

def inspect (t : Supplied.Translation s root) (f : Format) (q : Operation) : Result (Certificate s root f q) := do
  let e ← Entry.ofSelection t
  if h : declaration e q then
    let some worker := Library.Endian.certify? e.graph e.proc f q | throw s!"'{root}' does not implement std.{f.name}.{q.name}"
    return ⟨e,h,worker⟩
  else throw s!"'{root}' has a different signature from std.{f.name}.{q.name}"

def certify (s : Supplied.Snapshot o) (root : String) (f : Format) (q : Operation) : Result (Certificate s root f q) :=
  Supplied.certify s root >>= fun t => inspect t f q

theorem Certificate.executes (c : Certificate s root f q) (r : Request) :
    ResultAt c.entry r.policy c.worker.worker.cost.fixed (args q r) r.mem (mode q r != .invalid)
      (output f q r) (final f q r) := c.entry.resultAt (c.worker.worker.executes r)

def Publishes (c : Certificate s root f q) (r : Request) (tag payload : UInt64) (m : Memory) :=
  ResultAt c.entry r.policy c.worker.worker.cost.fixed (args q r) r.mem true
    (frame q r (Library.word tag) (Library.word payload)) m

theorem Certificate.invalid (c : Certificate s root f q) (r : Request) (h : ¬r.good) :
    ResultAt c.entry r.policy c.worker.worker.cost.fixed (args q r) r.mem false (args q r) r.mem := by
  simpa [mode,output,final,h] using c.executes r

theorem Certificate.short (c : Certificate s root f q) (r : Request) (valid : r.good) (small : ¬r.room) :
    Publishes c r 1 0 r.mem := by simpa [Publishes,mode,output,final,valid,small] using c.executes r

theorem Certificate.wide (c : Certificate s root f .write) (r : Request) (valid : r.good) (room : r.room) (large : ¬r.fits) :
    Publishes c r 1 1 r.mem := by simpa [Publishes,mode,output,final,valid,room,large] using c.executes r

theorem Certificate.read (c : Certificate s root f .read) (r : Request) (valid : r.good) (room : r.room) :
    Publishes c r 0 (packed f r).toUInt64 r.mem ∧ packed f r < 2^64 :=
  ⟨by simpa [Publishes,mode,output,final,valid,room,returned] using c.executes r,wordFit f _ valid.2⟩

theorem Certificate.write (c : Certificate s root f .write) (r : Request) (valid : r.good) (room : r.room) (fit : r.fits) :
    Publishes c r 0 r.width (stored f r) ∧ Library.Bytes.Edited r.view r.mem (stored f r) (edits f r) :=
  ⟨by simpa [Publishes,mode,output,final,valid,room,fit,returned] using c.executes r,edited (Request.live valid room) r.external room⟩

theorem readAfterWrite (writer : Certificate s a f .write) (reader : Certificate s b f .read)
    (r : Request) (valid : r.good) (room : r.room) (fit : r.fits) :
    let m := stored f r
    Publishes writer r 0 r.width m ∧ Publishes reader (afterWrite f r room) 0 r.value m := by
  have run := (reader.read (afterWrite f r room) valid room).1
  rw [decoded f r room fit,show r.x.toUInt64 = r.value from UInt64.ofNat_toNat] at run
  exact ⟨(writer.write r valid room fit).1,run⟩

theorem writeAfterRead (reader : Certificate s a f .read) (writer : Certificate s b f .write)
    (r : Request) (valid : r.good) (room : r.room) :
    let next := afterRead f r
    Publishes reader r 0 next.value r.mem ∧ Publishes writer next 0 r.width r.mem := by
  have run := (writer.write (afterRead f r) valid room (fitsAgain f r valid)).1
  rw [restored f r valid room] at run
  exact ⟨(reader.read r valid room).1,run⟩

def spec (o : Supplied.Origin) (f : Format) (forwarding : Bool) : Interface Operation o where
  name := "std." ++ f.name
  forwarding := forwarding
  operations := Operation.all
  covers := by intro q; cases q <;> decide
  root := Operation.name
  Claim s q := Certificate s q.name f q
  select q t := inspect t f q
def certifyModule (s : Supplied.Snapshot o) (f : Format) (forwarding := false) :=
  (spec o f forwarding).certify s
end ViveProofs.Libraries.Endian
