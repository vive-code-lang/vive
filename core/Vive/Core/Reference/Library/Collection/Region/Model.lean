-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Scalar

/-! Byte windows are relative to their parent, which can itself
    be a row of a signed-pitch grid or a narrower byte window. -/
namespace Vive.Core.Reference.Library.Collection

inductive Region where
  | source (s : Source)
  | range (base : Region) (offset count : Scalar)
  | row (base : Region) (first count pitch rows index : Scalar)
  deriving DecidableEq
namespace Region
def atRow (v : ByteView) (first count pitch rows index : UInt64) :=
  (ByteRanges.RowWindows.offset? v.length.toUInt64 first count pitch rows index).bind (fun pos => v.window pos.toNat count.toNat)
def borrow (r : Input) : Region → Option ByteView
  | .source s => some (Store.bytes (r.store s))
  | .range base offset count => ((borrow r base).getD default).window (index r offset) (index r count)
  | .row base first count pitch rows idx =>
    atRow ((borrow r base).getD default) (evaluate r first) (evaluate r count) (evaluate r pitch)
      (evaluate r rows) (evaluate r idx)
def view (r : Input) (s : Region) := (s.borrow r).getD default
end Region

end Vive.Core.Reference.Library.Collection
