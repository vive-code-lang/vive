-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.Host
import Vive.Core.Native.MappedC.Owners.Checker

/-! Attach the emitted private owner worker to the original public
host specialization. Its operations include allocation, load,
store, forwarding and release. -/
namespace Vive.Compiler.Rendered.Host.Owners

open Core Native
open MappedC.Bodies (inventory)
open MappedC.Owners (Public attach)

structure Image (e : Artifact input name req output) extends Head e where
  worker : Public (inventory host.program e.binding e.product.unit.definitions) name e.result.image.wrapper

def inspect (e : Artifact input name req output) : Result (Image e) := do
  let h ← prepare e
  let worker ← attach (inventory h.host.program e.binding e.product.unit.definitions) _ e.result.image.wrapper
  return ⟨h,worker⟩

end Vive.Compiler.Rendered.Host.Owners
