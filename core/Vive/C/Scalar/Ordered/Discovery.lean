-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Ordered.Front

/-! Locate a proposed counter, limit and stride using the ordinary
    conditional and the renamed body. The proof checker tests the
    resulting candidate against every edge of both functions. -/
namespace Vive.C.Scalar.Ordered

structure Site where
  header : String
  stem : String
  index : String

def Site.read (pc : String) : Option Site := do
  let [header,suffix] := pc.splitOn "_ordered_" | none
  let [version,index] := suffix.splitOn "_" | none
  return ⟨header,header ++ "_ordered_" ++ version ++ "_",index⟩

def Site.original (p : Site) :=
  if p.index == "next" || p.index.endsWith ".for" then p.header else "L" ++ p.index

private def stride (h : Worker) (site : Site) (key : Place) : UInt64 :=
  (h.blocks.findSome? fun (pc,b) => do
    guard (pc.startsWith site.stem)
    let act ← update? b
    let delta ← Motion.amount? act
    guard (act == Motion.bump key delta)
    return delta).getD 1

def Front.identify (h c : Worker) (f : Fragment) : Option (Site × Front) := do
  _root_.guard (f.next.endsWith ".for")
  let site ← Site.read f.next
  let some (.transfer ⟨[],[.branch (.binary .lt (.load (.outer lap)) (.load (.outer laps))) _],_⟩) := h.fetch f.next | none
  let some (.transfer ⟨[],[.branch (.binary cmp (.load (.outer idx)) limit) _],_⟩) := c.fetch site.header | none
  let clock : Clock := ⟨lap,laps,idx,limit,cmp == .le,stride h site idx⟩
  return (site,← Front.read clock site.header f.body)

end Vive.C.Scalar.Ordered
