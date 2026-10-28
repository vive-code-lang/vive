"""Prepare the four concrete drain clients from the same checked trace."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"hash-storage"))
from client import BIN, CORE, prepare, prepare_owners


def trace(directory,family,owned,program="trace",*,resize=False):
    src = (prepare_owners if owned else prepare)(directory,family)
    payload = "owner" if owned else "word"
    map_ = family == "map"
    types = f"<word,{payload}>" if map_ else f"<{payload}>"
    collection = "HashMap" if map_ else "HashSet"
    operations = {k:family+"_"+name+types for k,name in (("INIT","init"),("LEN","len"),("CAP","capacity_ref"),
                  ("DRAIN","drain"),("DLEN","drain_len"),("NEXT","drain_next"),
                  ("CLOSE","drain_close"),("FINISH","drain_finish_empty"),
                  ("RESERVE","reserve"),("FIT","shrink_to_fit"))}
    if map_:
        observe = ("owner.load test value 0 else invalid\n  select.eq test test key 1 0\n  and valid valid test\n  "
                   "owner.load test value 1 else invalid" if owned else "set test value")
        observe += "\n  xor bit key 90\n  select.eq test test bit 1 0\n  and valid valid test\n  set tag key"
    else:
        observe = "owner.load tag key 0 else invalid" if owned else "set tag key"
    operations.update(TABLE=collection+types,CURSOR=collection+"Drain"+types,
                      KIND=family+("_owner" if owned else "_word"),FILL="fill_owners" if owned else "put_range",CUT="cut_owners" if owned else "remove_range",
                      YIELDED="key:word value:"+payload if map_ else "key:"+payload,RET="key value" if map_ else "key",
                      TAG=observe,DROP="drop key\n  drop value" if map_ else "drop key")
    operations.update(RESIZE_LOCAL="resize_code:word" if resize else "",
                      BEFORE_DRAIN="call resize_before_drain table holes resize_code else discard" if resize else "",
                      RECORD_RESIZE="mul h h 33\n  add h h resize_code" if resize else "")
    prepare_resize=(HERE/"resize.vive.in").read_text() if resize else ""
    template=(HERE/"read.vive.in").read_text() + prepare_resize + (HERE/(program+".vive.in")).read_text()
    for name,val in operations.items():template=template.replace("@"+name+"@",val)
    src.write_text(src.read_text()+template)
    return src
