"""Run the active rounding and subnormal modes through both registered IMDCT call sites."""
from collections import Counter
import os
from pathlib import Path
import subprocess

from ports.ffmpeg.mpaudio.adu.check import packets
from ports.ffmpeg.mpaudio.float.imdct.registered import build_observer
from ports.ffmpeg.mpaudio.scalefactors_check import intensity_fixture

HERE = Path(__file__).resolve().parent


def run(build, work, strict, host, samples, fused, sanitizer, order_object=None):
    work.mkdir(parents=True, exist_ok=True)
    # Use the identical release dispatcher in the observed decoder. Record the
    # accepted worker at its successful return, then compare native private state.
    bindings = (HERE.parent/'adapter.h').read_text()
    facade = bindings[bindings.index('typedef bool ViveMpaHybrid'):bindings.index('static int vive_mp3_float_slot')]
    done = '            return true;'
    assert facade.count(done) == 1
    facade = facade.replace(done, '            { release_worker = (int)i; return true; }')
    comparator = '#include <stdbool.h>\n#define MP3_KNOWN_SCALAR_ORDER 1\n#define MP3_SCALAR_CONTRACTION VIVE_TEST_FUSED\n'
    objects = [strict, host]
    if order_object:
        comparator += '#define VIVE_TEST_IMDCT_ORDER 1\n'
        objects.append(order_object)
    else:
        comparator += '#include "' + str(HERE/'probe_order.h') + '"\n#define ff_vive_mpa_imdct36_order probe_order\n'
    comparator += 'static int release_worker;\n' + facade + '\n#include "' + str(HERE/'ambient_observe.h') + '"'
    exe = build_observer(build,work,objects,fused,sanitizer,comparator)
    short = work/'mixed-short.mp3'
    short.write_bytes(intensity_fixture())
    cut = work/'history.mp3'
    frames = packets(samples/'mpeg1-joint-crc.mp3')
    start = max(range(1,len(frames)-8), key=lambda n: int.from_bytes(frames[n][0][6:8],'big') >> 7)
    cut.write_bytes(b''.join(f for f,_ in frames[start:start+8]))
    inputs = [cut,short,samples/'mpeg1-stereo-vbr.mp3',samples/'mpeg2-mono-crc.mp3']
    counts = Counter()
    for controls in range(16):
        for path in inputs:
            for flags in ([], ['-cpuflags','0']):
                args = ['-v','error',*flags,'-threads','1','-c:a','mp3float',
                        '-f','mp3','-i',path,'-f','f32le','pipe:1']
                env = os.environ | {'VIVE_IMDCT_MODE':str(controls)}
                ref = subprocess.run([exe,*args],capture_output=True,check=True,env=env)
                result = subprocess.run([exe,*args],capture_output=True,env=env | {'VIVE_IMDCT_COMPARE':'1'})
                if result.returncode or result.stdout != ref.stdout or not result.stdout:
                    raise RuntimeError((controls,path.name,flags,result.returncode,result.stderr[-600:]))
                calls = [tuple(map(int,line.split()[1:])) for line in result.stderr.splitlines()
                         if line.startswith(b'VIVE_AMBIENT_IMDCT ')]
                assert calls, path
                counts['decodes'] += 1
                counts['pcm_bytes'] += len(ref.stdout)
                counts['granules'] += len(calls)
                counts['concealed'] += sum(conceal for block,mixed,conceal,worker in calls)
                counts['mixed_short'] += sum(block==2 and mixed for block,mixed,conceal,worker in calls)
                counts['strict_granules'] += sum(worker == 0 for block,mixed,conceal,worker in calls)
                counts['ambient_granules'] += sum(worker == 1 for block,mixed,conceal,worker in calls)
                if controls >> 2:
                    assert all(worker == 1 for block,mixed,conceal,worker in calls)
    return dict(counts)
