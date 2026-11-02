-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program

namespace Vive.Core

/-- Transform word expressions that are read by this operation. Slot
    destinations, custody transfers, descriptors, and call actuals retain
    their checked identities. Call-window offsets and counts are reads. -/
@[specialize] def Op.mapWordReads (f : Arg → Arg) : Op → Op
  | .set d a => .set d (f a)
  | .bin op d a b => .bin op d (f a) (f b)
  | .cmp op a b => .cmp op (f a) (f b)
  | .select op d a b yes no => .select op d (f a) (f b) (f yes) (f no)
  | .divmod q r a b => .divmod q r (f a) (f b)
  | .countZeros side d a => .countZeros side d (f a)
  | .scalar d (.octetOfWord a) => .scalar d (.octetOfWord (f a))
  | .scalar d (.fromBits p a) => .scalar d (.fromBits p (f a))
  | .scalar d (.ofWord p a) => .scalar d (.ofWord p (f a))
  | .host (.get d s i) => .host (.get d s (f i))
  | .bank (.save s a) => .bank (.save s (f a))
  | .bank (.copy d di s si n) => .bank (.copy d (f di) s (f si) (f n))
  | .alloc d n => .alloc d (f n)
  | .fromWords d args => .fromWords d (args.map f)
  | .load d s i => .load d s (f i)
  | .store s i a => .store s (f i) (f a)
  | .byteLoad d s i l => .byteLoad d s (f i) l
  | .octetLoad d s i l => .octetLoad d s (f i) l
  | .byteStore s i a l => .byteStore s (f i) (f a) l
  | .openSpan d s i n => .openSpan d s (f i) (f n)
  | .openSlice d s i n => .openSlice d s (f i) (f n)
  | .borrowCell d s i => .borrowCell d s (f i)
  | .init d n => .init d (f n)
  | .reserve d n => .reserve d (f n)
  | .shrinkTo d n => .shrinkTo d (f n)
  | .exchange s i e => .exchange s (f i) e
  | .swap s a b => .swap s (f a) (f b)
  | .copyWithin s a b d => .copyWithin s (f a) (f b) (f d)
  | .extendWithin s a b => .extendWithin s (f a) (f b)
  | .reverseRange s a n => .reverseRange s (f a) (f n)
  | .copyFromSlice d a b s => .copyFromSlice d (f a) (f b) s
  | .compactOpen d s a => .compactOpen d s (f a)
  | .sinit d n => .sinit d (f n)
  | .smask d s a => .smask d s (f a)
  | .sfind d s a b => .sfind d s (f a) (f b)
  | .shas s i => .shas s (f i)
  | .sput s i e => .sput s (f i) e
  | .stake s i e => .stake s (f i) e
  | .smove s a d b => .smove s (f a) d (f b)
  | .smoveWithin s a b d => .smoveWithin s (f a) (f b) (f d)
  | .srotate s a b c => .srotate s (f a) (f b) (f c)
  | .call name types slots windows =>
    .call name types slots (windows.map fun w => {w with start := f w.start, count := f w.count})
  | op => op

end Vive.Core
