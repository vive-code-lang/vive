"""Record original float MP3 stage words, CPU dispatch controls and real FMA witnesses."""
import argparse
from collections import Counter
import ctypes as C
import ctypes.util
import json
import os
from pathlib import Path
import re
import shlex
import struct
import subprocess
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[3]))
from ports.ffmpeg.mpaudio.check import HERE, OUT, corpus, link_flags
from ports.ffmpeg.mpaudio.reference import MINIMP3, MINIMP3_REV
from ports.ffmpeg.mpaudio.registered_quantized import replace
from ports.ffmpeg.upstream.build import PIN

PROFILES = {"auto": (False,False), "scalar": (True,False), "auto-nofma": (False,True), "scalar-nofma":(True,True)}
WORDS = struct.Struct("<576I")


def instrument(source):
    text=replace(source,"/* main layer3 decoding function */",'#include "reference_float.h"\n\n/* main layer3 decoding function */')
    call="            huffman_decode(s, g, exponents, bits_pos + g->part2_3_length);"
    text=replace(text,call,call+'\n            record_spectrum("pre_stereo",s,g,gr,ch,exponents,g->sb_hybrid);')
    text=replace(text,"            reorder_block(s, g);\n            compute_antialias(s, g);",
        '            record_spectrum("post_stereo",s,g,gr,ch,NULL,g->sb_hybrid);\n            reorder_block(s, g);\n'
        '            record_spectrum("post_reorder",s,g,gr,ch,NULL,g->sb_hybrid);\n            compute_antialias(s, g);\n'
        '            record_spectrum("post_antialias",s,g,gr,ch,NULL,g->sb_hybrid);')
    clear="                memset(g->sb_hybrid, 0, sizeof(g->sb_hybrid));"
    text=replace(text,clear,clear+'\n                record_spectrum("concealed_bypass",s,g,gr,ch,NULL,g->sb_hybrid);')
    imdct="\n            compute_imdct(s, g, &s->sb_samples[ch][18 * gr][0], s->mdct_buf[ch]);\n"
    return replace(text,imdct,imdct+'            record_spectrum("post_imdct",s,g,gr,ch,NULL,&s->sb_samples[ch][18 * gr][0]);\n')


def decoder(build, work, no_contract, observe, observer=instrument):
    src=(build/"src/libavcodec").resolve()
    source=(src/"mpegaudiodec_template.c").read_text()
    template=work/"template.c"
    template.write_text(observer(source) if observe else source)
    name="mpegaudiodec_float"
    c,obj=work/(name+".c"),work/(name+".o")
    c.write_text(replace((src/(name+".c")).read_text(),'"mpegaudiodec_template.c"',f'"{template}"'))
    original="src/libavcodec/"+name+".c"
    target="libavcodec/"+name+".o"
    dry=subprocess.check_output(["make","-sn","-W",original,"V=1",target],cwd=build,text=True)
    cmd=shlex.split(next(line for line in dry.splitlines() if line.endswith(original)))
    cmd=[str(obj) if x==target else str(c) if x==original else str(obj.with_suffix(".d")) if x.endswith(name+".d") else x for x in cmd]
    assert cmd[cmd.index("-o")+1]==str(obj)
    flags=["-ffp-contract=off"] if no_contract else []
    subprocess.run([cmd[0],"-I"+str(src),"-I"+str(HERE),*cmd[1:],*flags],cwd=build,check=True)
    return obj


def client(build, work, cc, no_contract, observe, observer=instrument):
    work.mkdir(parents=True,exist_ok=True)
    text=(HERE/"registered_api.c").read_text()
    text=replace(text,"#include <libavutil/intreadwrite.h>","#include <libavutil/intreadwrite.h>\n#include <libavutil/cpu.h>")
    text=replace(text,"    assert(argc==5);",'    assert(argc==5);\n    if(getenv("MPA_FORCE_SCALAR")) av_force_cpu_flags(0);\n    fprintf(stderr,"CPU %d\\n",av_get_cpu_flags());')
    if observe:
        text=replace(text,"void mpa_probe_begin(void);","void mpa_packet(int64_t,int);\nvoid mpa_probe_begin(void);")
        line="            uint8_t *copy=av_memdup(pkt->data,pkt->size);"
        text=replace(text,line,"            mpa_packet(pkt->pos,pkt->size);\n"+line)
    main=work/"client.c"
    main.write_text(text)
    obj=[decoder(build,work,no_contract,observe,observer)] if observe or no_contract else []
    libs=[build/f"lib{lib}/lib{lib}.a" for lib in ("avformat","avcodec","avutil")]
    exe=work/"api"
    subprocess.run([cc,"-std=c11","-O2",f"-DVIVE_PROBE={int(observe)}","-I",build,"-I",(build/"src").resolve(),
                    main,*obj,*libs,"-L"+str(build.parent/"link"),*link_flags(build),"-o",exe],check=True)
    return exe


def collect(build, samples, out, cc):
    from ports.ffmpeg.mpaudio.scalefactors_check import intensity_fixture
    authored=out/"intensity-8khz.mp3"
    authored.write_bytes(intensity_fixture())
    inputs=corpus(samples)+[samples/"minimp3"/n for n in MINIMP3]+[authored]
    observed={}
    for name,(scalar,no_contract) in PROFILES.items():
        work=out/name
        exe=client(build,work,cc,no_contract,True)
        control=client(build,work/"control",cc,no_contract,False)
        for sample in inputs:
            stem=sample.stem
            label=str(sample.relative_to(samples)) if sample!=authored else "authored/"+sample.name
            meta=work/(stem+".jsonl")
            data=work/(stem+".f32le")
            exponents=work/(stem+".exp.s16le")
            pcm=work/(stem+".pcm")
            env=os.environ|{"SPECTRAL_DATA":str(data),"SPECTRAL_META":str(meta),"SPECTRAL_EXP":str(exponents),"SPECTRAL_INPUT":json.dumps(label)}
            if scalar: env["MPA_FORCE_SCALAR"]="1"
            tested=subprocess.run([exe,"mp3float","fltp",sample,pcm],env=env,capture_output=True,check=True)
            expected=subprocess.run([control,"mp3float","fltp",sample,work/"control/pcm"],env=env,capture_output=True,check=True)
            assert tested.stdout==expected.stdout and pcm.read_bytes()==(work/"control/pcm").read_bytes()
            flags=int(next(x.split()[1] for x in tested.stderr.splitlines() if x.startswith(b"CPU ")))
            assert observed.setdefault(name,flags)==flags
            rows=[json.loads(x) for x in meta.read_text().splitlines()]
            assert data.stat().st_size==len(rows)*WORDS.size
            assert exponents.stat().st_size==1152*sum(r["stage"]=="pre_stereo" for r in rows)
        print(name,"inputs",len(inputs),"CPU flags",observed[name],flush=True)
    return observed


def float32(word):
    return struct.unpack("<f",struct.pack("<I",word))[0]


def bits(value):
    return struct.unpack("<I",struct.pack("<f",value))[0]


def aa_witness(fma, coeff, before, bin_index):
    for band in range(1,32):
        for j in range(8):
            low,high=18*band-1-j,18*band+j
            if bin_index not in (low,high): continue
            left,right=float32(before[low]),float32(before[high])
            cosine,aa=[float32(bits(c)) for c in coeff[j][:2]]
            if bin_index==low:
                x,y,c1,c2=left,-right,cosine,aa
            else:
                x,y,c1,c2=left,right,aa,cosine
            return {"butterfly":band,"coefficient_index":j,"output":"left" if bin_index==low else "right",
                    "left_f32":f"{before[low]:08x}","right_f32":f"{before[high]:08x}",
                    "cos_f32":f"{bits(cosine):08x}","antialias_f32":f"{bits(aa):08x}",
                    "left_fused_f32":f"{bits(fma(x,c1,float32(bits(y*c2)))):08x}",
                    "right_fused_f32":f"{bits(fma(y,c2,float32(bits(x*c1)))):08x}",
                    "separate_f32":f"{bits(float32(bits(x*c1))+float32(bits(y*c2))):08x}"}
    raise AssertionError(bin_index)


def compare(build, out):
    src=((build/"src/libavcodec").resolve()/"mpegaudiodec_float.c").read_text()
    table=src.split("csa_table[8][4]",1)[1].split("};",1)[0]
    coeff=[list(map(float,m.split(","))) for m in re.findall(r"\{\s*([^{}]+?\d)\s*\}",table)]
    assert len(coeff)==8 and all(len(row)==4 for row in coeff)
    fma=C.CDLL(C.util.find_library("m")).fmaf
    fma.argtypes=[C.c_float]*3
    fma.restype=C.c_float
    result={}
    for first,second in [("auto","scalar"),("auto","auto-nofma"),("scalar","scalar-nofma"),("auto-nofma","scalar-nofma")]:
        count=Counter()
        changed=Counter()
        pcm_count=pcm_changed=0
        evidence=[]
        witness=None
        for meta in sorted((out/first).glob("*.jsonl")):
            peer=out/second/meta.name
            assert meta.read_bytes()==peer.read_bytes()
            rows=[json.loads(s) for s in meta.read_text().splitlines()]
            a=meta.with_suffix(".f32le").read_bytes()
            b=peer.with_suffix(".f32le").read_bytes()
            delta=Counter()
            for i,row in enumerate(rows):
                k=row["spectral_byte"];stage=row["stage"]
                assert k==i*WORDS.size
                count[stage]+=576
                if a[k:k+WORDS.size]==b[k:k+WORDS.size]:
                    delta[stage]+=0
                    continue
                x,y=WORDS.unpack_from(a,k),WORDS.unpack_from(b,k)
                diffs=[j for j in range(576) if x[j]!=y[j]]
                delta[stage]+=len(diffs)
                if stage=="post_antialias" and witness is None:
                    assert rows[i-1]["stage"]=="post_reorder"
                    before=WORDS.unpack_from(a,rows[i-1]["spectral_byte"])
                    for j in diffs:
                        seed=aa_witness(fma,coeff,before,j)
                        if seed["left_fused_f32"] not in (seed["right_fused_f32"],seed["separate_f32"]):
                            witness={**{f:row[f] for f in ("input","offset","gr","ch","block","mixed")},
                                     "bin":j,"first_bits":f"{x[j]:08x}","second_bits":f"{y[j]:08x}",**seed}
                            break
            changed.update(delta)
            x=meta.with_suffix(".pcm").read_bytes();y=peer.with_suffix(".pcm").read_bytes()
            assert len(x)==len(y) and not len(x)%4
            n=sum(a!=b for a,b in zip(struct.iter_unpack("<I",x),struct.iter_unpack("<I",y)))
            pcm_count+=len(x)//4;pcm_changed+=n
            evidence.append({"input":rows[0]["input"],"changed":dict(delta),"different_pcm_words":n})
        result[first+" vs "+second]={"word_count":dict(count),"different_words":dict(changed),"pcm_words":pcm_count,
                                     "different_pcm_words":pcm_changed,"aa_seed":witness,"files":evidence}
    return result


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock",type=Path,default=OUT/"stock")
    p.add_argument("--samples",type=Path,default=OUT.parent/"samples")
    p.add_argument("--out",type=Path,default=OUT.parent/"stock-float-reference")
    p.add_argument("--cc",default=os.environ.get("CC","cc"))
    p.add_argument("--report",type=Path)
    a=p.parse_args()
    out=a.out.resolve();out.mkdir(parents=True,exist_ok=True)
    build=a.stock.resolve()
    cpu=collect(build,a.samples.resolve(),out,a.cc)
    result={"ffmpeg_revision":PIN,"minimp3_fixture_revision":MINIMP3_REV,"cpu_flags":cpu,
            "profiles":{name:{"force_zero_cpu_features":scalar,"float_decoder_tu_contraction_off":off}
                        for name,(scalar,off) in PROFILES.items()},"comparisons":compare(build,out)}
    (a.report or out/"result.json").write_text(json.dumps(result,indent=2)+"\n")
