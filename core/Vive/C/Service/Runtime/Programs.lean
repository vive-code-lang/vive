-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Runtime.Syntax

/-!
# Decoded service operations

The conditions here include the blocking and refusal paths. The
notification follows the queue update within its mutex. Publication
notifies the first waiting reader when the first ticket is issued.
-/
namespace Vive.C.Service.Runtime

namespace Programs
def get := Expr.field
def off := Expr.number 0
def on := Expr.number 1
def set := Update.assign
def notify := Update.signal .channel true
def seq (xs : List Update) (k := Code.end_) := xs.foldr Code.put k

def init : Program :=
  ⟨none,none,seq [set .tx (get .sending),set .rx (get .receiving)],none⟩

def send (observe : Bool) : Program :=
  let pending := Expr.both (.both (.both (get .blocking) (get .io)) (get .rx)) (get .full)
  let yes := Expr.both (.both (get .rx) (get .io)) (.not (get .full))
  let note := if observe then [Update.record (get .value)] else []
  let store := seq (note ++ [set .pending (get .value),set .full on,notify])
  let code := seq [.let_ .ok yes,set .peerClosed (.not (get .rx))] (.choose (get .ok) store .end_)
  ⟨some .channel,some pending,code,some (get .ok)⟩

def recv (observe : Bool) : Program :=
  let pending := Expr.both (.both (.both (get .blocking) (get .io)) (get .tx)) (.not (get .full))
  let yes := Expr.both (get .io) (get .full)
  let closed := Expr.both (.both (get .io) (.not (get .full))) (.not (get .tx))
  let note := if observe then [Update.bump .received] else []
  let take := seq (note ++ [set .full off,notify])
  let value := get .pending
  let out := Code.choose (get .hasOut) (.put (set .output value) take) take
  let result := seq [set .hasLast on,set .last value] out
  let code := seq [.let_ .ok yes,set .peerClosed closed] (.choose (get .ok) result .end_)
  ⟨some .channel,some pending,code,some (get .ok)⟩

def close : Program :=
  let k := seq [set .peerClosed off,notify]
  let code := Code.choose (get .sending) (seq [set .tx off] k) (seq [set .rx off,set .full off] k)
  ⟨some .channel,none,code,none⟩

def closed : Program := ⟨none,none,.end_,some (get .peerClosed)⟩
def matches_ : Program := ⟨none,none,.end_,some (.both (get .hasLast) (.equal (get .last) (get .word)))⟩

def publish : Program :=
  let bump := seq [.bump .count]
  let first := seq [set .first (get .decimal),.signal .publication false] bump
  let update := Code.choose (.equal (get .count) off) first bump
  let code := Code.put (.let_ .room (.less (get .count) (.number 7))) (.choose (get .room) update .end_)
  ⟨some .publication,none,code,some (get .room)⟩

def acquire : Program :=
  ⟨some .publication,some (.not (get .first)),.end_,some on⟩

def read : Program := ⟨none,none,seq [set .observed (get .first)],none⟩

def expected (observe : Bool) : Method → Program
  | .init => init
  | .send => send observe
  | .recv => recv observe
  | .close => close
  | .closed => closed
  | .matches_ => matches_
  | .publish => publish
  | .acquire => acquire
  | .read => read

end Programs

end Vive.C.Service.Runtime
