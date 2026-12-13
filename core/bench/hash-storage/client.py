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
    put = ("xor value i 90\n  call map_insert_if_absent<word,word> table key value added else refused"
           if is_map else "call set_insert_if_absent<word> table key added else refused")
    tokens = dict(MODULE="owned_hash_"+kind,TABLE=table,CAP=kind+"_capacity"+types,
                  PUT=put,RETURNED="drop key\n  drop value" if is_map else "drop key",
                  TAKE=("map_remove" if is_map else "set_take")+types,INIT=kind+"_init"+types,
                  LEN=kind+"_len"+types,EMPTY=kind+"_is_empty"+types,
                  CLEAR=kind+"_clear"+types,CONTAINS=kind+"_contains"+types)
    source=(HERE/"words.vive.in").read_text()
    for key,val in tokens.items():
        source=source.replace("@"+key+"@",val)
    path=tmp/(kind+".vive")
    source=source.replace("../../std/",os.path.relpath(CORE/"std",tmp.resolve())+"/")
    path.write_text(source)
    return path


def prepare_owners(tmp, kind):
    is_map = kind=="map"
    types="<word,owner>" if is_map else "<owner>"
    table=("HashMap" if is_map else "HashSet")+types
    put=("set key i\n  call map_insert_if_absent<word,owner> table key item added else retained"
         if is_map else "call set_insert_if_absent<owner> table item added else retained")
    take=("set key i\n  call map_remove<word,owner> table key old else missing" if is_map else
          "xor tail i 90\n  owner.from query i tail else refused\n  call set_take<owner> table query old else missing")
    tokens=dict(MODULE="owned_hash_"+kind,TABLE=table,PUT=put,TAKE=take,
                RETURNED="drop key" if is_map else "",DROP_QUERY="drop key" if is_map else "drop query",
                INIT=kind+"_init"+types,LEN=kind+"_len"+types,CLEAR=kind+"_clear"+types)
    source=(HERE/"owners.vive.in").read_text()
    for k,v in tokens.items():source=source.replace("@"+k+"@",v)
    path=tmp/(kind+"_owners.vive")
    path.write_text(source.replace("../../std/",os.path.relpath(CORE/"std",tmp.resolve())+"/"))
    return path
