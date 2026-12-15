-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean.Data.Json
import Vive.JsonOutput

open Vive.JsonOutput

#guard Id.run do
  let text := "λ\t\n\r\x1f\\\""
  let value := object [(text,.null),("empty",.array []),(text,.array [.string text,.number (-7)])]
  let expected := Lean.Json.mkObj [("empty",.arr #[]),(text,.arr #[.str text,Lean.toJson (-7 : Int)])]
  let packet := Lean.Json.arr #[expected,.num ⟨-23,2⟩,.bool true,.null,Lean.Json.mkObj []]
  return document packet == packet.compress &&
    canonical (Lean.Json.mkObj [("z",.str "λ"),("a",.null)]) == "{\"a\":null,\"z\":\"λ\"}" &&
    (Lean.Json.parse value.compress).toOption == some expected &&
    (Lean.Json.parse value.pretty).toOption == some expected
