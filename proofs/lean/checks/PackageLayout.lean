-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.NativeLayout.Reader

/-! Two packages move to different editions of each other's type.
    A field rename in the provider keeps the checked layout available.
    A pair of independently compiled inline fields can form a cycle
    when each package expected a scalar from the other edition. -/
namespace PackageLayout
open Vive.Core
open ViveProofs.Packages.NativeLayout
open ViveProofs.Packages.Declarations (Image)
open ViveProofs.Cost.Cache (Request)

private def build (name text : String) (deps : List Image := []) : Result (Image × Inventory) := do
  let source ← Vive.Source.parse text (some (name ++ ".vive"))
  let req : Request := {identity := name,modules := [source],dependencies := deps}
  let out ← req.produce []
  return (out.image,← Inventory.read req)

run_cmd
  let (a,_) ← IO.ofExcept (build "a" "record A value:word")
  let (b,_) ← IO.ofExcept (build "b" "record B value:word")
  let (ab,left) ← IO.ofExcept (build "a" "record A child:B" [b])
  let (ba,right) ← IO.ofExcept (build "b" "record B child:A" [a])
  let (moved,_) ← IO.ofExcept (build "moved" "\nrecord B renamed:word")
  let roots := [Ty.named "A" [],Ty.named "B" []]
  for (provider,units) in [(left,[ab,moved]),(right,[a,ba])] do
    let c ← IO.ofExcept (certify [provider] units)
    discard <| IO.ofExcept (Native.Layout.make c.graph roots)
  let mixed := [ab,ba]
  let graph ← IO.ofExcept (Vive.Compiler.Package.link mixed)
  if (certify [left,right] mixed).isOk || (Native.Layout.make graph roots).isOk then
    throwError "mutually recursive inline records from incompatible suppliers"

end PackageLayout
