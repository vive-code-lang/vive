"""Prepare the four concrete drain clients from the same checked trace."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"hash-storage"))
from client import BIN, CORE, prepare


def trace(directory,family,owned,program="trace",*,resize=False):
    map_ = family == "map"
    if map_:
        tag = ("""let test:word
    owner.load test value 0 else invalid
    if test != key then valid = 0
    owner.load test value 1 else invalid""" if owned else "test := value")
        tag += "\n    if test != (key ^ 90) then valid = 0\n    tag = key"
    else:
        tag = "owner.load tag key 0 else invalid" if owned else "tag = key"
    seen = """bit := 1 << tag
    if (digest & bit) != 0 then valid = 0
    digest = digest | bit"""
    operations = dict(
        RET="key value" if map_ else "key", TAG=tag, DROP="drop key\n    drop value" if map_ else "drop key",
        OBSERVE=seen if program=="trace" else "digest += tag",
        BEFORE_DRAIN="resize_code := resize_before_drain(edit table, holes)?" if resize else "",
        RECORD_RESIZE="h = h * 33 + resize_code" if resize else "")
    prepare_resize=(HERE/"resize.vive.in").read_text() if resize else ""
    template=(HERE/"read.vive.in").read_text() + prepare_resize + (HERE/(program+".vive.in")).read_text()
    for name,val in operations.items():template=template.replace("@"+name+"@",val)
    return prepare(directory, family, owned, template)
