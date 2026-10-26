"""Record 576 signed coefficients per original AVPacket/granule using the stock fixed decoder."""
import argparse
from collections import Counter
import json
import os
from pathlib import Path
import shlex
import subprocess
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[3]))
from ports.ffmpeg.mpaudio.check import HERE, OUT, ROOT, SAN, corpus, link_flags
from ports.ffmpeg.upstream.build import PIN


def replace(text, before, after):
    assert text.count(before)==1, before
    return text.replace(before, after)


def instrument(source):
    text = replace(source, "static int huffman_decode(", '#include "registered_quantized.h"\n\nstatic int huffman_decode(')
    text = replace(text, "int16_t *exponents, int end_pos2)\n{",
        "int16_t *exponents, int end_pos2, int gr, int ch, int part_start)\n{\n"
        "    int16_t q[576]={0};\n"
        "    int n_pair=0, n_quad=0, physical_pairs=0, physical_quads=0, rewinds=0, expect;\n"
        "    int sf_bits=get_bits_count(&s->gb)-part_start;")
    text = replace(text, "            y = get_vlc2(&s->gb, vlctab, 7, 3);",
        "            expect=witness_pair(s,k,vlctab,linbits,end_pos2,q+s_index,&physical_pairs);\n"
        "            ++n_pair;\n            y = get_vlc2(&s->gb, vlctab, 7, 3);")
    text = replace(text, "                s_index += 2;\n                continue;\n            }\n\n            exponent=",
        "                av_assert0(get_bits_count(&s->gb)==expect);\n                s_index += 2;\n"
        "                continue;\n            }\n\n            exponent=")
    text = replace(text, "            s_index += 2;\n        }\n    }\n\n    /* high frequencies",
        "            av_assert0(get_bits_count(&s->gb)==expect);\n            s_index += 2;\n        }\n    }\n\n    /* high frequencies")
    text = replace(text, "                s_index -= 4;", "                ++rewinds;\n                s_index -= 4;")
    text = replace(text, "        code = get_vlc2(&s->gb, vlc->table, vlc->bits, 1);",
        "        expect=witness_quad(s,vlc,g->count1table_select,end_pos2,q+s_index,&physical_quads);\n"
        "        ++n_quad;\n        code = get_vlc2(&s->gb, vlc->table, vlc->bits, 1);")
    text = replace(text, "        s_index += 4;\n    }\n    /* skip extension bits */",
        "        av_assert0(get_bits_count(&s->gb)==expect);\n        s_index += 4;\n    }\n    /* skip extension bits */")
    text = replace(text, "    memset(&g->sb_hybrid[s_index], 0, sizeof(*g->sb_hybrid) * (576 - s_index));",
        "    memset(q+s_index,0,(576-s_index)*sizeof(*q));\n"
        "    mpa_coeff(gr,ch,g->block_type,g->switch_point,g->part2_3_length,sf_bits,n_pair,n_quad,rewinds,0,physical_pairs,physical_quads,q);\n"
        "    memset(&g->sb_hybrid[s_index], 0, sizeof(*g->sb_hybrid) * (576 - s_index));")
    text = replace(text, "            huffman_decode(s, g, exponents, bits_pos + g->part2_3_length);",
        "            huffman_decode(s, g, exponents, bits_pos + g->part2_3_length, gr, ch, bits_pos);")
    return replace(text, "                memset(g->sb_hybrid, 0, sizeof(g->sb_hybrid));",
        "                const int16_t silent[576]={0};\n"
        "                mpa_coeff(gr,ch,g->block_type,g->switch_point,g->part2_3_length,0,0,0,0,1,0,0,silent);\n"
        "                memset(g->sb_hybrid, 0, sizeof(g->sb_hybrid));")


def build_client(build, output, cc, mode, native):
    src=(build/"src/libavcodec").resolve()
    flags=SAN if mode=="sanitize" else []
    work=output/mode
    work.mkdir(exist_ok=True)
    objects=[]
    client=HERE/"registered_api.c"
    if mode!="stock":
        text=replace(client.read_text(),"void mpa_probe_begin(void);","void mpa_packet(int64_t,int);\nvoid mpa_probe_begin(void);")
        text=replace(text,"            uint8_t *copy=av_memdup(pkt->data,pkt->size);",
                     "            mpa_packet(pkt->pos,pkt->size);\n            uint8_t *copy=av_memdup(pkt->data,pkt->size);")
        client=work/"client.c"
        client.write_text(text)
        tmp=work/"template.c"
        tmp.write_text(instrument((src/"mpegaudiodec_template.c").read_text()))
        stem="mpegaudiodec_fixed"
        c,obj=work/(stem+".c"),work/(stem+".o")
        c.write_text(replace((src/(stem+".c")).read_text(),'"mpegaudiodec_template.c"',f'"{tmp}"'))
        original="src/libavcodec/"+stem+".c"
        target="libavcodec/"+stem+".o"
        dry=subprocess.check_output(["make","-sn","-W",original,"V=1",target],cwd=build,text=True)
        cmd=shlex.split(next(x for x in dry.splitlines() if x.endswith(original)))
        cmd=[str(obj) if x==target else str(c) if x==original else str(obj.with_suffix(".d")) if x.endswith(stem+".d") else x for x in cmd]
        assert cmd[cmd.index("-o")+1]==str(obj)
        signed=mode!="raw"
        subprocess.run([cmd[0],"-I"+str(src),"-I"+str(HERE),f"-DVIVE_SIGNED_WITNESS={int(signed)}",*cmd[1:],*flags],cwd=build,check=True)
        objects.append(obj)
        if signed:
            for name in ("mp3_huff_pair","mp3_huff_quad"):
                c,obj=work/(name+".c"),work/(name+".o")
                with c.open("w") as generated:
                    subprocess.run([native,"export",HERE/"huffman.vive",name,"vive_"+name],
                                   cwd=ROOT/"core",stdout=generated,check=True)
                subprocess.run([cc,"-std=c11","-O2",*flags,"-I",ROOT/"core/runtime","-c",c,"-o",obj],check=True)
                objects.append(obj)
    exe=work/"api"
    libs=[build/f"lib{lib}/lib{lib}.a" for lib in ("avformat","avcodec","avutil")]
    subprocess.run([cc,"-std=c11","-O2",*flags,f"-DVIVE_PROBE={int(mode!='stock')}","-I",build,"-I",(build/"src").resolve(),
                    client,*objects,*libs,*link_flags(build),"-o",exe],check=True)
    return exe


def summary(rows):
    nums=Counter()
    for row in rows:
        values=row["coeff"]
        assert len(values)==576
        nums["rows"]+=1
        for key in ("pairs","quads","physical_pairs","physical_quads","concealed","rewinds"):
            nums[key]+=row[key]
        nums["positive"]+=sum(x>0 for x in values)
        nums["negative"]+=sum(x<0 for x in values)
        nums["magnitude_15_or_more"]+=sum(abs(x)>=15 for x in values)
        nums["maximum_magnitude"]=max(nums["maximum_magnitude"], max(map(abs,values)))
    return dict(nums)


def capture(clients, sample, label, output, mutation):
    kwargs={"VIVE_MPA_MUTATE":"part-"+str(mutation),"VIVE_MPA_ONE":"1"} if mutation is not None else {}
    tag=sample.stem+(f"-part-{mutation}" if mutation is not None else "")
    stock=None
    raw=None
    for mode,client in clients.items():
        pcm=client.parent/(tag+".pcm")
        records=client.parent/(tag+".jsonl")
        proc=subprocess.run([client,"mp3","s16p",sample,pcm],capture_output=True,
              env=os.environ|kwargs|{"MPA_COEFFICIENTS":str(records),"MPA_JSON_INPUT":json.dumps(label),
                                      "UBSAN_OPTIONS":"halt_on_error=1"})
        assert proc.returncode==0,(tag,mode,proc.stderr[-1600:])
        actual=proc.stdout,pcm.read_bytes()
        if mode=="stock": stock=actual
        else:
            assert actual==stock,(tag,mode)
            if mode=="raw": raw=records.read_bytes()
            else: assert records.read_bytes()==raw,(tag,mode,"raw coefficients")
    (output/(tag+".jsonl")).write_bytes(raw)
    rows=[json.loads(s) for s in raw.splitlines()]
    print(tag, len(rows), flush=True)
    return rows


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock",type=Path,default=OUT/"stock")
    p.add_argument("--samples",type=Path,default=OUT.parent/"samples")
    p.add_argument("--out",type=Path,default=OUT.parent/"quantized")
    p.add_argument("--native-c",type=Path,default=ROOT/"core/.lake/build/bin/nativeC")
    p.add_argument("--sanitize",action="store_true")
    p.add_argument("--report",type=Path)
    p.add_argument("--cc",default=os.environ.get("CC","cc"))
    a=p.parse_args()
    out=a.out.resolve()
    out.mkdir(parents=True,exist_ok=True)
    clients={k:build_client(a.stock.resolve(),out,a.cc,k,a.native_c.resolve())
             for k in ["stock","raw","signed"]+(["sanitize"] if a.sanitize else [])}
    inputs=[]
    controls=[]
    samples=a.samples.resolve()
    for sample in corpus(samples):
        name=str(sample.relative_to(samples))
        rows=capture(clients,sample,name,out,None)
        inputs.append({"input":name,**summary(rows)})
        if sample.stem=="si_block":
            examples=[next(x for x in rows if (x["block"],x["mixed"])==shape and any(x["coeff"]))
                      for shape in [(0,0),(2,0),(2,1)]]
        if sample.stem=="mpeg1-joint-crc":
            for value in (0,614,3799):
                subset=capture(clients,sample,name,out,value)
                controls.append({"input":name,"part2_3_length_mutated_to":value,**summary(subset)})
                if value==614: assert sum(x["rewinds"] for x in subset)==2
    report={"ffmpeg_revision":PIN,"core_compiler":"e7c2ebc45bfce0c697e5b0c8776ea2830d7d6cf7",
            "sanitized_stock_fixed_and_checked_readers":a.sanitize,"cases":inputs,
            "mutated_first_packet":controls,"selected_stock_coefficients":examples}
    (a.report or out/"report.json").write_text(json.dumps(report,indent=2)+"\n")
