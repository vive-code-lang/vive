"""Compare checked spectral operations with each real MP3 decoder call."""
from collections import Counter
from pathlib import Path
import shlex
import subprocess

DECLARATIONS = """
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
bool vive_mp3_reorder(uint8_t*,size_t,uint8_t*,size_t,uint64_t,uint64_t,uint64_t,uint64_t*);
bool vive_mp3_antialias_fixed(uint8_t*,size_t,uint64_t,uint64_t,uint64_t,uint64_t*);
"""
CALLS = """            reorder_block(s, g);
            compute_antialias(s, g);"""
SHADOW = """
            {
                uint8_t shadow[sizeof(g->sb_hybrid)], scratch[792];
                uint64_t bands, boundaries = 0;
                memcpy(shadow, g->sb_hybrid, sizeof shadow);
                if (!vive_mp3_reorder(shadow, sizeof shadow, scratch, sizeof scratch, s->sample_rate_index,
                                      g->block_type, g->switch_point, &bands)) abort();
                reorder_block(s, g);
                if (memcmp(shadow, g->sb_hybrid, sizeof shadow)) abort();
#if !USE_FLOATS
                if (!vive_mp3_antialias_fixed(shadow, sizeof shadow, g->block_type, g->switch_point,
                                              HAVE_BIGENDIAN, &boundaries)) abort();
#endif
                compute_antialias(s, g);
#if !USE_FLOATS
                if (memcmp(shadow, g->sb_hybrid, sizeof shadow)) abort();
#endif
                fprintf(stderr, "VIVE_SPECTRAL %d %d %d %d %llu %llu\\n", USE_FLOATS, s->sample_rate_index,
                        g->block_type, g->switch_point, (unsigned long long)bands, (unsigned long long)boundaries);
            }
"""


def make_command(build, target, *opts):
    lines = subprocess.check_output(["make","-s","-n",*opts,"V=1",target],cwd=build,text=True).splitlines()
    cmd, = [shlex.split(line) for line in lines if f" -o {target} " in line]
    return cmd


def compile_command(build, source):
    config = (build / "ffbuild/config.mak").read_text().splitlines()
    prefix = next(line.removeprefix("SRC_PATH=") for line in config if line.startswith("SRC_PATH="))
    command = make_command(build, str(Path(source).with_suffix(".o")), "-W", str(Path(prefix) / source))
    # The recipe may spell the compiler input through the build's src symlink.
    actual = next(arg for arg in command if arg == source or arg.endswith("/" + source))
    return command, actual


def link_shadow(build, tmp, template, entries, cc, runtime):
    src = (build/"src/libavcodec").resolve()
    traced = tmp/"shadow-template.c"
    traced.write_text(template)
    objects = []
    for kind in ("fixed","float"):
        stem = "mpegaudiodec_"+kind
        c, obj = tmp/(stem+".c"), tmp/(stem+".o")
        text = (src/(stem+".c")).read_text().replace('"mpegaudiodec_template.c"', f'"{traced}"')
        c.write_text(text)
        target = "libavcodec/"+stem+".o"
        cmd, original = compile_command(build, "libavcodec/" + stem + ".c")
        cmd[cmd.index(original)] = str(c)
        cmd = [str(obj) if s == target else str(tmp/(stem+".d")) if s.endswith(stem+".d") else s for s in cmd]
        assert cmd[cmd.index("-o")+1] == str(obj)
        subprocess.run([cmd[0], "-I"+str(src), *cmd[1:]],cwd=build,check=True)
        objects.append(str(obj))

    for entry in entries:
        obj = tmp/(entry+".o")
        subprocess.run([cc,"-std=c11","-O2","-I",runtime,"-c",tmp/(entry+".c"),"-o",obj],check=True)
        objects.append(str(obj))
    exe = tmp/"ffmpeg-shadow"
    cmd = make_command(build,"ffmpeg_g","-W","libavcodec/libavcodec.a")
    cmd[cmd.index("-o")+1] = str(exe)
    pos = cmd.index("-lavcodec")
    cmd[pos:pos] = objects
    subprocess.run(cmd,cwd=build,check=True)
    return exe


def shadow_cases(build, samples, exe, marker):
    files = sorted(samples.rglob("*.mp3")) + sorted((samples/"mp3-conformance").glob("*.bit"))
    assert files
    for path in files:
        for codec, fmt in [("mp3","s16le"),("mp3float","f32le")]:
            args = ["-v","error","-c:a",codec,"-f","mp3","-i",path,"-f",fmt,"pipe:1"]
            actual = subprocess.run([exe,*args],capture_output=True,check=True)
            stock = subprocess.run([build/"ffmpeg",*args],capture_output=True,check=True)
            assert actual.stdout == stock.stdout and actual.stdout, (path,codec)
            hits = Counter(tuple(map(int,line.split()[1:])) for line in actual.stderr.splitlines()
                           if line.startswith(marker))
            assert hits, (path,codec)
            yield {"file":str(path.relative_to(samples)), "decoder":codec,
                   "pcm_bytes":len(actual.stdout), "calls":sum(hits.values())}, hits


def registered(a, tmp):
    build, samples = a.registered_build.resolve(), a.samples.resolve()
    src = (build/"src/libavcodec").resolve()
    template = (src/"mpegaudiodec_template.c").read_text()
    assert template.count(CALLS) == 1
    exe = link_shadow(build,tmp,DECLARATIONS + template.replace(CALLS, SHADOW),
                      ("mp3_reorder","mp3_antialias_fixed"),a.cc,a.runtime)
    cases = []
    for row, hits in shadow_cases(build,samples,exe,b"VIVE_SPECTRAL "):
        row.update(short=sum(n for (_,_,b,_,_,_),n in hits.items() if b==2),
                   mixed=sum(n for (_,_,b,m,_,_),n in hits.items() if b==2 and m),
                   fixed_antialias=sum(n for (*_,boundaries),n in hits.items() if boundaries))
        cases.append(row)
    return cases
