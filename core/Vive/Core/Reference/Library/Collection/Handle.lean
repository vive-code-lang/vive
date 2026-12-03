-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Sequence

/-! A handle describes the logical storage and auxiliary fields of an
    owned collection. The same contracts apply at every admitted element
    type. Empty release frees the storage before settling auxiliaries. -/
namespace Vive.Core.Reference.Library.Collection

structure Handle where
  source : Source
  owner : Term
  capacity : Scalar := Collection.capacity source
  release : List Term := []

namespace Handle
def wrapped (h : Handle) := {h with owner:=tuple [h.owner]}
def bare (s : Source) : Handle := {source:=s,owner:=store s}
def dense := bare ⟨.buffer,"cells"⟩
def sparse := bare ⟨.sparse,"entries"⟩
def compact := bare ⟨.compact,"cursor"⟩
def word (name : String) := bits (arg name)
def value (h : Handle) (shared : Bool) := if shared then h.owner.ref else h.owner
def len (h : Handle) := length h.source

def heap := dense.wrapped
def deque := {sparse with owner:=tuple [sparse.owner,word "head"]}
def list := {sparse with
  owner:=tuple [sparse.owner,object "links",word "first",word "last",word "top",word "free"]
  release:=[object "links"]}
private def width : Scalar := arg "mask"+1
def map := {sparse with
  owner:=tuple [sparse.owner,word "mask"]
  capacity:= width - (width >>> (2 : Scalar))}
def set := {sparse with
  owner:=tuple [sparse.owner,object "meta",word "mask",word "top",word "free"]
  release:=[object "meta"]}
def custom := {set with owner:=tuple [sparse.owner,object "meta",word "mask",word "top",word "free",object "policy"]}
def tree := {sparse with
  owner:=tuple [object "nodes",sparse.owner,object "links",word "root",word "top_node",word "free_node",word "top",word "free"]
  release:=[object "links",object "nodes"]}
def treeInto := {sparse with
  owner:=tuple [object "nodes",sparse.owner,object "path",word "root",word "split",word "front",word "back"]
  release:=[object "path",object "nodes"]}
def into := {sparse with owner:=tuple [sparse.owner,word "next"]}
def setDrain := {sparse with owner:=tuple [into.owner,object "meta",word "mask",word "initial"]}
def bytes := {dense with owner:=tuple [dense.owner,word "capacity"],capacity:=arg "capacity"}
def splice := {compact with owner:=tuple [compact.wrapped.wrapped.owner,object "donor",word "cut",word "install"]}

def count (h : Handle) (shared := true) := Sequence.count [h.value shared] h.len
def reserved (h : Handle) := Sequence.count [h.owner.ref] h.capacity
def empty (h : Handle) := Sequence.isEmpty [h.owner.ref] h.len
def discard (h : Handle) : Contract := ⟨fill [h.owner],success [none] [.drop h.owner]⟩
def releaseEmpty (h : Handle) : Contract :=
  ⟨fill [h.owner],.branch (.empty h.source) (success [none] (.free h.source :: h.release.map .drop)) (refuse (fill [h.owner]))⟩
def transfer (src target : Term) : Contract := ⟨[some src,none],success [none,some target]⟩
def wrap (h : Handle) := transfer h.owner h.wrapped.owner
def recover (h : Handle) := transfer h.wrapped.owner h.owner
end Handle

namespace Role
abbrev word := Handle.word
def last := arg "left"
def map := tuple [word "group",word "ready",bits last]
def tree := tuple [object "range",bits last]
def set := tuple [word "next",bits last]
def list := tuple [word "first",word "last",bits last]
def position := tuple [word "first",word "stop"]
def remaining := arg "stop"-arg "first"

def length (source token : Term) := Sequence.count [source,token] last
def count (token : Term) (n := last) := Sequence.count [token.ref] n
def span (zero : Bool) := if zero then Sequence.isEmpty [object "source",position] remaining
  else Sequence.count [object "source",position] remaining
end Role

end Vive.Core.Reference.Library.Collection
