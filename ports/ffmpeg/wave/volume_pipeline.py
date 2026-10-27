"""Compare and time a freestanding stereo G.711 / fixed volume / WAVE pipeline."""
import argparse
import json
import os
from pathlib import Path
import selectors
import statistics
import struct
import subprocess as sp
import threading
import time


RATE = 8000
SIZES = (65536, 16777216)
PATTERN = bytes((i * 73 ^ i >> 4) & 255 for i in range(65536))


def chunk(tag, data):
    return tag + struct.pack('<I', len(data)) + data + bytes(len(data) & 1)


def wave(frames, before=b'', after=b''):
    size = frames * 2
    raw = (PATTERN * (size // len(PATTERN) + 1))[:size]
    fmt = struct.pack('<HHIIHHH', 7, 2, RATE, 2 * RATE, 2, 8, 0)
    body = b'WAVE' + chunk(b'fmt ', fmt) + chunk(b'fact', struct.pack('<I', frames)) + before + chunk(b'data', raw) + after
    return b'RIFF' + struct.pack('<I', len(body)) + body


def args(source, dest, gain='0.5', bitexact=True):
    return ['-v', 'error', '-f', 'wav', '-i', source, '-af', f'volume={gain}:precision=fixed', '-c:a', 'pcm_mulaw',
            *(['-bitexact'] if bitexact else []), '-f', 'wav', dest]


def inspect(data):
    result = {'physical_bytes':len(data), 'riff_size':struct.unpack_from('<I', data, 4)[0]}
    pos = 12
    while pos < len(data):
        tag, size = struct.unpack_from('<4sI', data, pos)
        pos += 8
        if tag == b'fmt ':
            result['format_tag'], result['channels'], result['rate_hz'], _, result['block_align'], result['bits'], _ = struct.unpack_from('<HHIIHHH', data, pos)
        elif tag == b'fact': result['fact_frames'] = struct.unpack_from('<I', data, pos)[0]
        elif tag == b'LIST' and data[pos:pos+4] == b'INFO':
            at = pos + 4
            tags = {}
            while at < pos + size:
                key, length = struct.unpack_from('<4sI', data, at)
                tags[key.decode()] = data[at+8:at+8+length].split(b'\0', 1)[0].decode()
                at += 8 + length + (length & 1)
            result['INFO'] = tags
        elif tag == b'data':
            result['declared_data_bytes'] = size
            result['payload_bytes'] = len(data) - pos if size == 0xffffffff else size
            break
        pos += size + (size & 1)
    return result


def checked(a):
    tags = chunk(b'LIST', b'INFO' + chunk(b'INAM', b'stereo title\0') + chunk(b'ICMT', b'one\0') +
                 chunk(b'IART', b'artist\0') + chunk(b'ICMT', b'updated\0') + chunk(b'ITRK', b'7\0') +
                 chunk(b'ISFT', b'input encoder\0') + chunk(b'ZZZZ', b'unknown\0'))
    other = chunk(b'LIST', b'INFO' + chunk(b'ICRD', b'2026\0'))
    cases = [('gain-'+gain, wave(8193), gain, True) for gain in
             ('0','0.0019','0.001953125','0.25','0.5','1','1.5','2','255.99609375','256','8192')]
    cases += [('single', wave(1), '0.5', True), ('empty', wave(0), '0.5', True),
              ('info-before', wave(1031, tags+other), '0.5', True), ('info-after',wave(1031, after=tags), '2', True),
              ('default-muxer-ident', wave(257, tags), '0.5', False)]
    rows = []
    for label, data, gain, exact in cases:
        src = a.out / 'sample.wav'
        src.write_bytes(data)
        for stdin in (False, True):
            for stdout in (False, True):
                outputs = []
                for name, exe in [('stock',a.stock), ('vive',a.app)]:
                    dest = a.out / (name + '.wav')
                    dest.unlink(missing_ok=True)
                    cmd = args('pipe:0' if stdin else src, 'pipe:1' if stdout else dest, gain, exact)
                    proc = sp.run([exe, *cmd], input=data if stdin else None, capture_output=True, check=True)
                    outputs.append(proc.stdout if stdout else dest.read_bytes())
                original, vive = outputs
                assert original == vive, (label, stdin, stdout, inspect(original), inspect(vive))
                rows.append({'case':label, 'input':'stdin' if stdin else 'file', 'output':'stdout' if stdout else 'file',
                             'format':inspect(vive)})
    return rows


def held_pipe(exe):
    # Open WAVE sizes keep both commands reading. The writer leaves stdin open
    # until we have observed both the mux header and the first audio bytes.
    data = bytearray(wave(65536))
    struct.pack_into('<I', data, 4, 0xffffffff)
    struct.pack_into('<I', data, 54, 0xffffffff)
    close = threading.Event()
    with sp.Popen([exe, *args('pipe:0', 'pipe:1')], stdin=sp.PIPE, stdout=sp.PIPE, stderr=sp.PIPE, bufsize=0) as proc:
        def feed():
            try:
                for pos in range(0,len(data),4096): proc.stdin.write(data[pos:pos+4096])
                close.wait(8)
            finally: proc.stdin.close()
        writer = threading.Thread(target=feed)
        writer.start()
        first = bytearray()
        try:
            with selectors.DefaultSelector() as selector:
                selector.register(proc.stdout, selectors.EVENT_READ)
                deadline = time.monotonic()+5
                while len(first)<48 and time.monotonic()<deadline and selector.select(deadline-time.monotonic()):
                    block = os.read(proc.stdout.fileno(),8192)
                    if not block: break
                    first.extend(block)
            assert len(first)>=48 and proc.poll() is None, (exe, len(first))
        finally: close.set()
        final = first + proc.stdout.read()
        writer.join(); assert proc.wait(timeout=8)==0, proc.stderr.read()
    return bytes(final), {'observed_bytes_before_input_close':len(first), 'payload_before_input_close':len(first)-46,
                          'complete_bytes':len(final)}


def bench(a):
    rows = []
    tools = [('stock',a.stock),('vive',a.app)]
    for size in SIZES:
        work = a.out/f'bytes-{size}'
        work.mkdir(exist_ok=True)
        source, dest = work/'in.wav', work/'out.wav'
        data = wave((size-58)//2)
        assert len(data) == size
        source.write_bytes(data)
        expected = None
        cli = args('in.wav','out.wav')
        for i in range(-a.warmups,a.trials):
            for order,(name,exe) in enumerate(tools if i%2==0 else reversed(tools)):
                dest.unlink(missing_ok=True)
                start = time.perf_counter_ns()
                result=sp.run([exe, *cli], cwd=work, capture_output=True)
                wall = time.perf_counter_ns()-start
                result.check_returncode()
                output = dest.read_bytes()
                if expected is None: expected = output
                assert output==expected and not result.stdout and not result.stderr, (size,name,i)
                if i>=0: rows.append({'physical_input_bytes':size,'output_bytes':len(output),'run':i,
                                      'order':order,'program':name,'wall_ns':wall})
    summary = []
    for size in SIZES:
        values = {name:[r['wall_ns'] for r in rows if r['physical_input_bytes']==size and r['program']==name] for name,_ in tools}
        med = {name:statistics.median(v)/1e6 for name,v in values.items()}
        span = {name:[min(v)/1e6,max(v)/1e6] for name,v in values.items()}
        summary.append({'input_bytes':size,'median_ms':med,'min_max_ms':span,'vive_over_stock_wall':med['vive']/med['stock']})
    return {'argv':args('in.wav','out.wav'),'input_cache':'generated on the measured filesystem, followed by alternating warmups',
            'output_filesystem':'same ordinary output path; unlinked before each process, closed by that process, no explicit fsync',
            'warmups_per_program_size':a.warmups,'trials_per_program_size':a.trials,
            'cpu_affinity':sorted(os.sched_getaffinity(0)),'measure':'parent perf_counter_ns spanning public subprocess start through exit',
            'summary':summary,'rows':rows}


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--stock',type=Path,required=True);p.add_argument('--app',type=Path,required=True)
    p.add_argument('--out',type=Path,required=True);p.add_argument('--trials',type=int,default=0);p.add_argument('--warmups',type=int,default=3)
    a=p.parse_args();a.stock=a.stock.resolve();a.app=a.app.resolve();a.out.mkdir(parents=True,exist_ok=True)
    rows=checked(a); original,stock_pipe=held_pipe(a.stock); actual,vive_pipe=held_pipe(a.app); assert actual==original
    report={'correctness_rows':rows,'held_pipe':{'stock':stock_pipe,'vive':vive_pipe}}
    if a.trials: report['timings']=bench(a)
    (a.out/'volume-pipeline.json').write_text(json.dumps(report,indent=2)+'\n')
    print('matched',len(rows),'complete WAVE comparisons and held-open stdin')
    if a.trials: print(json.dumps(report['timings']['summary']))


if __name__=='__main__': main()
