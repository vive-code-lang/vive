"""Prepare map and set versions of the same public checked client."""
import os
from pathlib import Path

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
BIN = CORE/".lake/build/bin"


def prepare(tmp, kind):
    is_map = kind == "map"
    types = "<word,word>" if is_map else "<word>"
    table = "HashMap" + types if is_map else "HashSet" + types
    put = ("xor value i 90\n  call map_insert<word,word> table key value added else refused"
           if is_map else "call set_insert<word> table key added else refused")
    tokens = dict(MODULE="owned_hash_"+kind,TABLE=table,CAP=kind+"_capacity_ref"+types,
                  PUT=put,RETURNED="drop key\n  drop value" if is_map else "drop key",
                  TAKE=("map_remove" if is_map else "set_take")+types,INIT=kind+"_init"+types,
                  LEN=kind+"_len"+types,CLEAR=kind+"_clear"+types,CONTAINS=kind+"_contains"+types)
    source=(HERE/"words.vive.in").read_text()
    for key,val in tokens.items():
        source=source.replace("@"+key+"@",val)
    path=tmp/(kind+".vive")
    source=source.replace("../../std/",os.path.relpath(CORE/"std",tmp)+"/")
    path.write_text(source)
    return path
