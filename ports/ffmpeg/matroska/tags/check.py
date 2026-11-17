"""Compare Matroska tag languages, nested keys, repeats and UID targets."""
import argparse
import json
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[2]))
from matroska.check import element, uint
from matroska.lacing.check import observe
from matroska.number.element_cases import document


def tag(name, value, language=None, default=None, children=()):
    row=b"" if name is None else element(0x45a3,name.encode())
    if value is not None:
        row+=element(0x4487,value.encode())
    if language is not None:
        row+=element(0x447a,language.encode())
    if default is not None:
        row+=uint(0x4484,default)
    return element(0x67c8,row+b"".join(children))


def target(tags,fields=()):
    body=element(0x63c0,b"".join(element(k,v) if isinstance(v,bytes) else uint(k,v) for k,v in fields))
    return element(0x7373,body+b"".join(tags))


def movie(groups):
    base=document(b"",b"Audio",b"",nested=False)
    seg=bytes.fromhex("18538067");offset=base.index(seg);size=offset+4
    payload=base[size+9-base[size].bit_length():]
    cluster=payload.index(bytes.fromhex("1f43b675"))
    chapter=uint(0x73c4,44)+uint(0x91,0)+uint(0x92,1000000000)
    chapters=element(0x1043a770,element(0x45b9,element(0xb6,chapter)))
    extra=chapters+element(0x1254c367,b"".join(groups))
    return base[:offset]+element(0x18538067,payload[:cluster]+extra+payload[cluster:])


def cases():
    child=tag("LEAF","child","fra",1)
    yield "language",movie([target([tag("PLAIN","one"),tag("EN","two","eng",0),tag("UND","three","und",0),
                                      tag("MIXED","four","UND",1),tag("EMPTY","five","",0)])])
    yield "nested",movie([target([tag("ROOT","parent","deu",1,[child])],[(0x63ca,b"GROUP")])])
    yield "converted",movie([target([tag("LEAD_PERFORMER","one"),tag("PART_NUMBER","17")])])
    yield "replace",movie([target([tag("REPEAT","before"),tag("REPEAT","after"),tag(None,"invalid")])])
    yield "remove",movie([target([tag("BEFORE","value"),tag("BEFORE",None),tag("LONG"*300,"limit","eng",1)])])
    yield "targets",movie([target([tag("TRACK","track")],[(0x63c5,7)]),
                           target([tag("FILE","attachment")],[(0x63c6,21)]),
                           target([tag("CHAPTER","chapter")],[(0x63c4,44)])])
    yield "target-order",movie([target([tag("ONLY","attachment")],[(0x63c6,21),(0x63c4,44),(0x63c5,7)]),
                                target([tag("SECOND","chapter")],[(0x63c4,44),(0x63c5,7)])])
    yield "missing",movie([target([tag("MISSING","ignored")],[(k,185)]) for k in (0x63c6,0x63c4,0x63c5)])


def grade(stock,checked,work):
    work.mkdir(exist_ok=True,parents=True)
    results={}
    for name,wire in cases():
        path=work/(name+".mkv")
        path.write_bytes(wire)
        for form,src,data in (("file",path,None),("pipe","pipe:0",wire)):
            args=["-loglevel","warning","-f","matroska","-show_format","-show_chapters","-show_streams","-of","json",src]
            original,actual=(observe(arm/"ffprobe",args,data) for arm in (stock,checked))
            assert original==actual,(name,form,original,actual)
            rc,stdout,log=actual
            assert rc==0
            report=json.loads(stdout)
            tags=report["format"].get("tags",{})
            if name=="language":
                assert tags["EN-eng"]=="two" and "EN" not in tags and tags["UND"]=="three"
            if name=="nested":
                assert tags["GROUP/ROOT-deu/LEAF-fra"]=="child"
            if name=="targets":
                assert report["chapters"][0]["tags"]["CHAPTER"]=="chapter"
                assert report["streams"][1]["tags"]["FILE"]=="attachment"
            if name=="missing":
                assert all(t in log for t in (b"non-existent chapter",b"non-existent attachment",b"non-existent track"))
            results[f"{name}-{form}"]=[len(tags),len(report["streams"]),len(report["chapters"])]
    return {"comparisons":len(results),"global_keys_streams_chapters":results}


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for k in ("stock","checked","work","report"):
        p.add_argument("--"+k,type=Path,required=True)
    a=p.parse_args();r=grade(a.stock,a.checked,a.work)
    a.report.write_text(json.dumps(r,indent=2)+"\n");print(r["comparisons"],"paired tag reads")
