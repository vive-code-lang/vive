-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-!
# Arithmetic window guards in the native shape walk

The compressed walk evaluates the last iteration and remembers how
many earlier iterations precede it. Two divisions check that walking
back over that many strides stays nonnegative. A multiplication guard
bounds the byte offset and the last test checks the extent within the
supplied view. The words are read from the C literal tokens.
-/

namespace Vive.C.Views.Region

structure Window where
  backward : UInt64
  maximum : UInt64
  stride : UInt64
  distance : UInt64
  width : UInt64
  deriving Repr, DecidableEq

def Window.allows (test : Window) (preceding last length : UInt64) : Bool :=
  let offset := last * test.stride
  !(preceding > last / test.backward) && !(last > test.maximum) &&
    !(preceding > offset / test.distance) && !(offset > length || length - offset < test.width)

def Window.check (test : Window) (start limit length : UInt64) : Bool :=
  if start < limit then test.allows (limit - start - 1) (limit - 1) length else true

def Window.linear (width : UInt64) : Window := ⟨1,(-1) / width,width,width,width⟩

end Vive.C.Views.Region
