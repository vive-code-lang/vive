-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Protocol.Types

namespace Vive.Core.IR

/-- The protocol authority held at one procedure boundary. Data lives in the
    procedure's named slots, including when there are no protocol grants. -/
structure Grants where
  ends : Channel.Rights := {}
  publication : Option AtomicLibrary.Ty := none
  transaction : Option ProtocolLibrary.Ty := none
  deriving Repr, BEq

instance : Inhabited Grants := ⟨{}⟩

def Grants.used (g : Grants) := g.ends.tx || g.ends.rx || g.publication.isSome || g.transaction.isSome

inductive GrantSide where
  | left | right | split
  deriving Repr, Inhabited

structure GrantCut where
  ends : Channel.Rights
  publication : GrantSide
  transaction : GrantSide
  deriving Repr

def Grants.callCut (g : Grants) : GrantCut :=
  ⟨g.ends, if g.publication.isSome then .left else .right, if g.transaction.isSome then .left else .right⟩

def Grants.forkCut (l r : Grants) : GrantCut :=
  let side := fun (a b : Bool) => if a && b then GrantSide.split else if a then .left else .right
  ⟨l.ends, side l.publication.isSome r.publication.isSome, side l.transaction.isSome r.transaction.isSome⟩

structure CapabilityFrame where
  entry : Grants := {}
  yes : Grants := {}
  no : Grants := {}
  deriving Repr

instance : Inhabited CapabilityFrame := ⟨{}⟩

def CapabilityFrame.used (c : CapabilityFrame) := c.entry.used || c.yes.used || c.no.used

theorem Grants.empty_of_unused {g : Grants} (no : g.used = false) : g = {} := by
  rcases g with ⟨⟨a,b⟩,s,t⟩
  simp [Grants.used] at no
  obtain ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩ := no
  rfl

theorem CapabilityFrame.empty_of_unused {c : CapabilityFrame} (no : c.used = false) : c = {} := by
  simp only [CapabilityFrame.used,Bool.or_eq_false_iff] at no
  cases c
  obtain ⟨⟨e,y⟩,n⟩ := no
  cases Grants.empty_of_unused e
  cases Grants.empty_of_unused y
  cases Grants.empty_of_unused n
  rfl

end Vive.Core.IR
