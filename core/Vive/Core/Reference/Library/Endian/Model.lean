-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Endian.Memory
import Vive.Core.Reference.Library.Endian.Word
import Vive.Core.Reference.Library.Adapter.Cases

/-! Width admission precedes the short-view and value-fit
    checks. A short view reports Error(0), a wide value Error(1).
    Only an accepted write changes the memory. -/
namespace Vive.Core.Reference.Library.Endian

open Adapter
inductive Operation where | read | write
  deriving DecidableEq
def Operation.all : List Operation := [.read,.write]
def Operation.name : Operation → String | .read => "read" | .write => "write"
def Operation.shape (q : Operation) (proc : CheckedProc) :=
  proc.decl.args.map (fun s => (s.ty,s.live)) =
    (if q = .read then [(Ty.bytes,true),(.word,true)] else [(Ty.mutbytes,true),(.word,true),(.word,true)]) ++
      [(.word,false),(.word,false)]
instance (q : Operation) (proc : CheckedProc) : Decidable (q.shape proc) := inferInstanceAs (Decidable (_ = _))

/-- A codec round trip reads and writes the same external window. -/
structure Request where
  view : ByteView
  policy : RunPolicy
  mem : Memory
  width : UInt64
  value : UInt64
  sized : Bytes.sized view
  backed : Bytes.Backed mem view
  external : view.external

abbrev Request.n (r : Request) := r.width.toNat
abbrev Request.x (r : Request) := r.value.toNat
def Request.data (r : Request) := Bytes.byte r.mem r.view
def Request.good (r : Request) := 0 < r.n ∧ r.n ≤ 8
def Request.room (r : Request) := r.n ≤ r.view.length
def Request.fits (r : Request) := r.x < radix r.n
instance (r : Request) : Decidable r.good := inferInstanceAs (Decidable (_ ∧ _))
instance (r : Request) : Decidable r.room := inferInstanceAs (Decidable (_ ≤ _))
instance (r : Request) : Decidable r.fits := inferInstanceAs (Decidable (_ < _))

theorem Request.live {r : Request} (good : r.good) (fit : r.room) : Interleaving.valid r.mem r.view :=
  r.backed.nonempty (Nat.lt_of_lt_of_le good.1 fit)

def packed (s : Format) (r : Request) := decode s r.data r.n
def stored (s : Format) (r : Request) := written s r.view r.x r.n r.mem
def edits (s : Format) (r : Request) := contents s r.view r.x r.n r.mem
inductive Mode where | invalid | short | wide | ready
  deriving DecidableEq
def mode (q : Operation) (r : Request) :=
  if ¬r.good then Mode.invalid else if ¬r.room then .short else if q=.write ∧ ¬r.fits then .wide else .ready
def returned (s : Format) (q : Operation) (r : Request) :=
  if q=.read then (packed s r).toUInt64 else r.width
def form (q : Operation) (a b c d e : α) := if q=.read then #[a,b,d,e] else #[a,b,c,d,e]
def frame (q : Operation) (r : Request) (u v : Option Value) := form q (Bytes.view r.view) (word r.width) (word r.value) u v
def args (q : Operation) (r : Request) := frame q r none none
def output (s : Format) (q : Operation) (r : Request) := match mode q r with
  | .invalid => args q r
  | .short => frame q r (word 1) (word 0)
  | .wide => frame q r (word 1) (word 1)
  | .ready => frame q r (word 0) (word (returned s q r))
def final (s : Format) (q : Operation) (r : Request) := if mode q r = .ready ∧ q=.write then stored s r else r.mem
def spec (s : Format) (q : Operation) (r : Request) : Call :=
  ⟨args q r,r.mem,r.policy,0,mode q r != .invalid,output s q r,final s q r⟩

structure Certificate (p : Checked) (proc : CheckedProc) (s : Format) (q : Operation) where
  shape : q.shape proc
  worker : Implementation (spec s q) p proc

end Vive.Core.Reference.Library.Endian
