"""Replay P1–P6 packet framing against FFmpeg's registered parsers and decoders."""
import argparse
import ctypes as ct
import json
import os
from pathlib import Path
import platform
import select
import struct
import subprocess
import sys
import tempfile
import zlib

HERE = Path(__file__).resolve().parent
PORT = HERE.parent
sys.path.insert(0, str(PORT))
from pnm.check import GUARD, SENTINEL, U64, VIEW, Stock, require, run as capture
from pnm.fixtures import make, pictures, refusals
from reference import REVISION

WORD = ct.POINTER(U64)
NEED = (0,) * 8


def clean_stderr(data):
    for marker in (b'AddressSanitizer:', b'UndefinedBehaviorSanitizer:', b'LeakSanitizer:', b'runtime error:'):
        if marker in data:
            raise AssertionError(data.decode(errors="replace"))


def run(argv, data=None):
    p = capture(argv,data)
    clean_stderr(p.stderr)
    return p


def pairs():
    for kind in range(1, 7):
        width, height = (10, 2) if kind in (1, 4) else (3, 2)
        maximum = 1 if kind in (1, 4) else (258 if kind in (3, 6) else 255)
        samples = width * height * (3 if kind in (3, 6) else 1)
        pair = []
        for j in range(2):
            values = [(i * 17 + j * 79 + i // 3) % (maximum + 1) for i in range(samples)]
            if kind == 4:
                # First byte 'P' and the nonzero unused right-edge bits belong to the raster.
                values[:8] = [(0x50 >> (7 - i)) & 1 for i in range(8)]
            if kind == 5:
                values[:4] = [80, 35, 10, 32]
            p = make(f'p{kind}-{j}',kind,width,height,maximum,values,tails=(0x3f,0x15))
            if kind < 4:
                p = make(p.name,kind,width,height,maximum,values,body=p.body+b'# ignore P6 here\n')
            pair.append(p)
        yield tuple(pair)


def packets(probe, family, data, size=4096):
    result = run([probe,'-v','quiet','-f',family+'_pipe','-blocksize',str(size),'-show_packets','-show_data',
                  '-show_entries','packet=size,data','-of','json','pipe:0'],data)
    rows = json.loads(result.stdout).get('packets', [])
    out = []
    for row in rows:
        packet = b''.join(bytes.fromhex(line[10:49]) for line in row['data'].splitlines() if line)
        require('ffprobe packet size',len(packet),int(row['size']))
        out.append(packet)
    return out


class Native:
    def __init__(self, library, journal):
        lib = ct.CDLL(str(library.resolve()))
        self.packet, self.decode = lib.vive_pnm_packet, lib.vive_pnm_packet_decode
        self.tail, self.recover = lib.vive_pnm_packet_tail, lib.vive_pnm_packet_recover
        self.packet.argtypes = [*VIEW,U64,*([WORD]*8)]
        self.decode.argtypes = [*VIEW,*VIEW,U64,WORD,WORD]
        self.tail.argtypes = [*VIEW,U64,U64,WORD]
        self.recover.argtypes = [*VIEW,U64,U64,WORD,WORD]
        self.cadence=lib.vive_pnm_packet_cadence
        self.cadence.argtypes=[*([U64]*6),WORD,WORD]
        self.cadence.restype=ct.c_bool
        self.packet.restype = self.decode.restype = self.tail.restype = self.recover.restype = ct.c_bool
        self.journal, self.attempts = journal, [[0,0] for _ in range(5)]

    def record(self, op, ok, eof, data, capacity, expected):
        self.attempts[op][int(ok)] += 1
        if self.journal:
            self.journal.write(struct.pack('<BBQQQQ',op,ok,eof,len(data),capacity,len(expected)))
            self.journal.write(data + expected)

    def probe(self, data, eof):
        results = [U64(SENTINEL+i) for i in range(8)]
        ok = self.packet(data,len(data),eof,*(ct.byref(w) for w in results))
        words = tuple(w.value for w in results)
        if not ok:
            require('refused probe scalar preservation',words,tuple(SENTINEL+i for i in range(8)))
        elif not words[0]:
            require('incomplete probe metadata',words,NEED)
        self.record(0,ok,eof,data,0,struct.pack('<8Q',*words) if ok else b'')
        return words if ok else None

    def discard(self, data, eof, continuing):
        discarded = U64(SENTINEL)
        ok = self.tail(data,len(data),eof,continuing,ct.byref(discarded))
        if not ok:
            require('refused tail cursor',discarded.value,SENTINEL)
        self.record(2,ok,eof,data,continuing,struct.pack('<Q',discarded.value) if ok else b'')
        return discarded.value if ok else None

    def recovery(self, data, eof, state):
        next_state, consumed = U64(SENTINEL), U64(SENTINEL+1)
        ok = self.recover(data,len(data),eof,state,ct.byref(next_state),ct.byref(consumed))
        result = next_state.value, consumed.value
        if not ok:
            require('refused recovery scalars',result,(SENTINEL,SENTINEL+1))
        self.record(3,ok,eof,data,state,struct.pack('<2Q',*result) if ok else b'')
        return result if ok else None

    def timing(self, values):
        previous,current=U64(SENTINEL),U64(SENTINEL+1)
        ok=self.cadence(*values,ct.byref(previous),ct.byref(current))
        result=previous.value,current.value
        if not ok: require('refused schedule scalars',result,(SENTINEL,SENTINEL+1))
        self.record(4,ok,0,struct.pack('<6Q',*values),0,struct.pack('<2Q',*result) if ok else b'')
        return result if ok else None

    def transform(self, data, eof, capacity):
        buf = (ct.c_uint8 * (capacity+2*GUARD))(*([0xa5]*(capacity+2*GUARD)))
        written, consumed = U64(SENTINEL), U64(SENTINEL+1)
        ok = self.decode(data,len(data),ct.byref(buf,GUARD),capacity,eof,ct.byref(written),ct.byref(consumed))
        require('decode guards',bytes(buf[:GUARD])+bytes(buf[-GUARD:]),b'\xa5'*(2*GUARD))
        if ok:
            assert written.value <= capacity and 0 < consumed.value <= len(data)
            require('unused output suffix',bytes(buf[GUARD+written.value:-GUARD]),b'\xa5'*(capacity-written.value))
            pixels = bytes(buf[GUARD:GUARD+written.value])
            result = (consumed.value, pixels)
            expected = struct.pack('<Q',consumed.value)+pixels
        else:
            require('refused decode scalars',(written.value,consumed.value),(SENTINEL,SENTINEL+1))
            result, expected = None, b''
        self.record(1,ok,eof,data,capacity,expected)
        return result


def check_pairs(native, stock, probe):
    rows, live_prefixes = [], 0
    for a,b in pairs():
        joined = a.wire+b.wire
        for block in (1,7,4096):
            require(a.name+' stock packet contents',packets(probe,a.family,joined,block),[a.wire,b.wire])
        for limit,raw in ((1,a.pixels),(2,a.pixels+b.pixels)):
            p = stock.decode(a.name,a.family,a.fmt,joined,'pipe',limit)
            require(a.name+' stock decode',(p.returncode,p.stdout),(0,raw))
        for pic,wire in ((a,joined),(b,b.wire)):
            frame = native.probe(wire,1)
            require(pic.name+' metadata',frame,(1,pic.kind,pic.width,pic.height,pic.maximum,len(pic.header),
                    len(pic.pixels),len(pic.wire)))
            require(pic.name+' decode',native.transform(wire,1,len(pic.pixels)+2),(len(pic.wire),pic.pixels))
            require(pic.name+' short output',native.transform(wire,1,len(pic.pixels)-1),None)
        # The first byte of the next magic closes plain packets. Raw packets are
        # ready once their complete raster is present, even with the writer open.
        release = len(a.wire)+(a.kind < 4)
        for n in range(release):
            require((a.name,'open prefix',n),native.probe(joined[:n],0),NEED)
            live_prefixes += 1
        frame = native.probe(joined[:release],0)
        require(a.name+' first live release',frame[-1],len(a.wire))
        require(a.name+' live pixels',native.transform(joined[:release],0,len(a.pixels)),(len(a.wire),a.pixels))
        rows.append(dict(kind=a.kind,packet_sizes=[len(a.wire),len(b.wire)],pixel_sizes=[len(a.pixels),len(b.pixels)],
                         first_ready_after_bytes=release,block_sizes=[1,7,4096]))
    return rows,live_prefixes


def compatibility(native, stock, probe):
    differences, tolerated, strict, excluded = {}, {}, [], {}
    # Existing independently authored images plus the four labeled stock differences.
    for pic in pictures():
        p = stock.decode(pic.name,pic.family,pic.fmt,pic.wire,'pipe')
        expected = pic.stock_alternate if pic.stock_difference else pic.pixels
        frame = native.probe(pic.wire,1)
        if expected is None:
            require(pic.name+' invalid',frame,None)
            assert not p.stdout
        else:
            require(pic.name+' independent vs stock pixels',p.stdout,expected)
            require(pic.name+' stock vs checked',native.transform(pic.wire,1,len(expected)),(frame[-1],expected))
        if pic.stock_difference:
            differences[pic.name] = dict(meaning=pic.stock_difference,stock_status=p.returncode,
                    stock_pixel_hex=p.stdout.hex(), checked_consumed=frame[-1] if frame else None)
    # The strict profile rejected all of these. Compare stream recoveries with the real pin.
    for v in refusals():
        r=stock.decode(v.name,v.family,v.fmt,v.wire,'pipe')
        frame=native.probe(v.wire,1)
        if v.family == 'pam':
            require(v.name,frame,None)
            excluded[v.name]='P7 is handled by the separate PAM codec'
        elif r.stdout:
            require(v.name+' interoperability',native.transform(v.wire,1,len(r.stdout)),(frame[-1],r.stdout))
            tolerated[v.name]=r.stdout.hex()
        else:
            require(v.name+' registered region refuses',frame,None)
            require(v.name+' decoder refuses',native.transform(v.wire,1,7),None)
            strict.append(v.name)
    # Header and plain raster length limits are the pin's signed packet-size bound.
    # Cross the earlier proposed 64KiB/1MiB thresholds using valid comments.
    large_header=b'P5\n#'+b'h'*70000+b'\n2 1\n255\nP#'
    large_plain=b'P2\n2 1\n255\n1 #'+b'x'*1100000+b' P not magic\n2\n'
    for name,wire,expected in (('long-header',large_header,b'P#'),('long-plain',large_plain,b'\x01\x02')):
        p=stock.decode(name,'pgm','gray',wire,'pipe')
        require(name+' long stock',(p.returncode,p.stdout),(0,expected))
        require(name+' long checked',native.transform(wire,1,len(expected)),(len(wire),expected))
    return dict(single_images=len(pictures()),four_labeled_cases=differences,stock_permissive=tolerated,
                refused_by_both=strict,outside_this_parser=excluded,long_valid_wire_sizes=[len(large_header),len(large_plain)])


def mixed(native, stock, probe):
    a,b,c,d,e,f = [p[0] for p in pairs()]
    # Same normalized format can mix plain/raw. Vary geometry and family at the
    # packet API too, without implicitly testing FFmpeg's separate scaler.
    sequences=((a,d),(b,e),(c,f),(f,a,e))
    rows=[]
    for seq in sequences:
        wire=b''.join(p.wire for p in seq)
        require('mixed packet data',packets(probe,seq[0].family,wire,1),[p.wire for p in seq])
        pos=0
        for p in seq:
            actual=native.probe(wire[pos:],1)
            require('mixed native output',native.transform(wire[pos:],1,len(p.pixels)),(len(p.wire),p.pixels))
            require('mixed geometry and extent',(actual[1],actual[2],actual[3],actual[-1]),(p.kind,p.width,p.height,len(p.wire)))
            pos+=actual[-1]
        if len({(p.width,p.height,p.fmt) for p in seq})==1:
            p=stock.decode('mixed-'+str(seq[0].kind),seq[0].family,seq[0].fmt,wire,'pipe',len(seq))
            require('mixed stock pixels',(p.returncode,p.stdout),(0,b''.join(p.pixels for p in seq)))
        rows.append(dict(kinds=[p.kind for p in seq],packet_bytes=[len(p.wire) for p in seq]))
    return rows


def prefix_errors(native,stock,probe):
    immediate=(b'X',b'P0',b'P7',b'P5\n-',b'P5\na',b'P5\n0 ',b'P5\n99999999',b'P5\n40000 40000',
               b'P2\n1 1\n14\n15',b'P3\n1 1\n3\n1 2 4',b'P2\n3 1\n255\n1 P')
    prefixes=(b'',b'P',b'P5',b'P5\n#',b'P2\n+',b'P2\n000',b'P5\n1 1\n255',b'P4\n9 1\n\x80',
              b'P2\n2 1\n255\n1 ',b'P3\n1 1\n255\n1 2')
    for wire in immediate:
        require(('irrevocable',wire),native.probe(wire,0),None)
        require(('irrevocable EOF',wire),native.probe(wire,1),None)
    for wire in prefixes:
        require(('incomplete',wire),native.probe(wire,0),NEED)
        require(('incomplete EOF',wire),native.probe(wire,1),None)
    require('unknown EOF flag',native.probe(b'P5\n1 1\n255\nA',2),None)
    for tail,eof,continuing,expected in (
        (b'X',0,0,0),(b'XX',1,0,None),(b'XXX',0,0,3),(b'X',0,1,1),
        (b'junkP',0,0,4),(b'junkP',1,0,5),(b'junkP6',0,0,4),(b'P6bad',1,0,None),
        (b'PFbad',1,0,None),(b'Pz?',1,0,3)):
        require(('discarded suffix',tail,eof,continuing),native.discard(tail,eof,continuing),expected)
    damaged=b'P2\n1 1\n14\n15 # comment P'
    for wire,eof,state,expected in (
        (damaged,0,0,(2,len(damaged))),(b'P6 still comment',0,2,(2,16)),
        (b'P6 still comment\n P2',0,2,(0,18)),(b'P6',0,1,(0,0)),
        (b'other',1,1,(0,5)),(b'',1,2,(0,0)),
        (b'P5\n3 1\n255\nX',1,0,(0,12)),(b'P5\n-',0,0,None)):
        require(('rejected packet recovery',wire,eof,state),native.recovery(wire,eof,state),expected)
    for clock,expected in (
            ((0,0,7,0,0,0),(0,1)),((0,1,0,0,0,0),(0,1)),((0,1,1,0,0,0),(0,2)),
            ((0,1,2,0,0,0),(1,2)),((1,1,3,6,3,4),(4,0)),((1,1,0,4,4,1),(4,0)),
            ((0,1,3239999,0,0,0),(3239998,2)),((0,1,3240000,0,0,0),(0,0)),((2,0,0,0,0,0),None)):
        require('rawvideo CFR repetition',native.timing(clock),expected)
    result={}
    for name,first,bad in (('short-binary',b'P5\n2 1\n255\nP#',b'P5\n3 1\n255\nX'),
                           ('plain-over-max',b'P2\n2 1\n255\n3 4\n',b'P2\n1 1\n3\n8\n'),
                           ('unrecognized-second',b'P2\n2 1\n255\n3 4\n',b'Pm-not-valid\n')):
        rows=packets(probe,'pgm',first+bad)
        stock_results={}
        for cutoff in (1,2):
            p=stock.decode(name,'pgm','gray',first+bad,'pipe',cutoff)
            expected=b'P#' if name=='short-binary' else b'\x03\x04'
            require('first published before later stock failure',p.stdout,expected)
            ordinary=run([stock.exe,'-v','error','-f','image2pipe','-c:v','pgm','-i','pipe:0',
                          '-frames:v',str(cutoff),'-c:v','rawvideo','-threads:v','1','-pix_fmt','gray',
                          '-f','rawvideo','pipe:1'],first+bad)
            require('stock ordinary first output',ordinary.stdout,expected)
            stock_results[str(cutoff)]=dict(xerror_status=p.returncode,ordinary_status=ordinary.returncode,
                                            pixels=p.stdout.hex())
        require(name+' checked first',native.transform(first+bad,1,len(expected)),(len(first),expected))
        require(name+' checked second',native.probe(bad,1),None)
        result[name]=dict(stock_packet_sizes=list(map(len,rows)),stock_xerror_cutoffs=stock_results)
    return dict(immediate_invalid=len(immediate),need_more_then_invalid_at_eof=len(prefixes),bad_second=result)


def cli_argv(cli,family,fmt,limit=None):
    argv=[cli,'-f','image2pipe','-c:v',family,'-i','pipe:0']
    if limit is not None:
        argv+=['-frames:v',str(limit)]
    return [*argv,'-c:v','rawvideo','-pix_fmt',fmt,'-f','rawvideo','pipe:1']


def check_cli(cli,work,stock):
    result={}
    for a,b in pairs():
        wire=a.wire+b.wire
        checks={}
        for limit,expected in ((1,a.pixels),(2,a.pixels+b.pixels),(None,a.pixels+b.pixels)):
            p=run(cli_argv(cli,a.family,a.fmt,limit),wire)
            require((a.name,'CLI cap',limit,p.stderr),(p.returncode,p.stdout),(0,expected))
            checks[str(limit)]=len(p.stdout)
        # stdin remains open until stdout yields the first decoded image.
        live=subprocess.Popen(list(map(str,cli_argv(cli,a.family,a.fmt,1))),stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
        try:
            live.stdin.write(a.wire+(b'P' if a.kind<4 else b''))
            live.stdin.flush()
            assert select.select([live.stdout],[],[],5)[0], f'{a.name} held first packet until EOF'
            require(a.name+' first frame before EOF',os.read(live.stdout.fileno(),len(a.pixels)),a.pixels)
            require(a.name+' cap exits with writer open',live.wait(timeout=5),0)
        finally:
            if live.poll() is None: live.kill(); live.wait()
            live.stdin.close(); live.stdout.close(); clean_stderr(live.stderr.read()); live.stderr.close()
        # Also use an uncapped process, so flushing isn't an artifact of process exit.
        live=subprocess.Popen(list(map(str,cli_argv(cli,a.family,a.fmt))),stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
        boundary=(a.kind<4)
        try:
            for chunk in (a.wire[:2],a.wire[2:]+b.wire[:boundary]):
                live.stdin.write(chunk); live.stdin.flush()
            assert select.select([live.stdout],[],[],5)[0], f'{a.name} unbounded process held its first frame'
            require(a.name+' uncapped before EOF',os.read(live.stdout.fileno(),len(a.pixels)),a.pixels)
            assert live.poll() is None
            live.stdin.write(b.wire[boundary:]); live.stdin.close()
            require(a.name+' uncapped second',live.stdout.read(),b.pixels)
            require(a.name+' uncapped status',live.wait(timeout=5),0)
        finally:
            if live.poll() is None: live.kill(); live.wait()
            if not live.stdin.closed: live.stdin.close()
            live.stdout.close(); clean_stderr(live.stderr.read()); live.stderr.close()
        result[f'P{a.kind}']=dict(cutoff_output_bytes=checks,cap1_exits_with_writer_open=True,
                uncapped_first_before_writer_close=True,uncapped_second_after_writer_close=True)
    first=b'P5\n2 1\n255\nP#'; bad=b'P5\n3 1\n255\nX'
    p=run(cli_argv(cli,'pgm','gray',1),first+bad)
    require('one requested packet publishes immediately',(p.returncode,p.stdout),(0,b'P#'))
    p=run(cli_argv(cli,'pgm','gray',2),first+bad)
    require('default skips bad second',(p.returncode,p.stdout),(0,b'P#'))
    strict=cli_argv(cli,'pgm','gray',2);strict.insert(1,'-xerror')
    p=run(strict,first+bad)
    require('xerror stops on bad second',(p.returncode,p.stdout),(183,b'P#'))
    bad_status=p.returncode
    for pic in (p for p in pictures() if p.stock_difference):
        r=run(cli_argv(cli,pic.family,pic.fmt),pic.wire)
        require(pic.name+' uncapped CLI pixels',r.stdout,pic.stock_alternate or b'')
        assert (r.returncode==0)==(pic.stock_alternate is not None), (pic.name,r.returncode)
    original=b'old destination'
    dest=work/'protected-output'
    dest.write_bytes(original)
    args=[str(v) for v in cli_argv(cli,'pgm','gray')]
    args[1:1]=['-y'];args[-1]=str(dest)
    live=subprocess.Popen(args,stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
    try:
        live.stdin.write(b'P5\n-'); live.stdin.flush()
        assert live.wait(timeout=5)!=0
        require('malformed live pipe preserves destination',dest.read_bytes(),original)
    finally:
        if live.poll() is None: live.kill(); live.wait()
        live.stdin.close(); live.stdout.close(); clean_stderr(live.stderr.read()); live.stderr.close()
    live=subprocess.Popen(args,stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
    try:
        # The explicitly selected PGM decoder knows a P7 prefix is a mismatch.
        live.stdin.write(b'P7'); live.stdin.flush()
        assert live.wait(timeout=5)!=0
        require('mismatched live family preserves destination',dest.read_bytes(),original)
    finally:
        if live.poll() is None: live.kill(); live.wait()
        live.stdin.close(); live.stdout.close(); clean_stderr(live.stderr.read()); live.stderr.close()
    # Stock's default denominator includes rejected packets and decoded frames;
    # a bad packet can be followed by a valid one without losing the raw cursor.
    good=b'P2\n2 1\n255\n3 4\n'; broken=b'P2\n2 1\n3\n8 1 # P6 in comment\n'
    later=b'P2\n2 1\n255\n7 8\n'; last=b'P2\n2 1\n255\n11 12\n'
    aa,bb,cc=bytes((3,4)),bytes((7,8)),bytes((11,12))
    thresholds={}
    for name,wire,pixels,default_status,strict_pixels in (
            ('bad-good',broken+good,b'\x03\x04',0,b''),
            ('good-bad-good',good+broken+later,aa+bb*2,0,aa),
            ('two-missing-between',good+broken*2+later,aa*2+bb*2,0,aa),
            ('median-eof',good+broken*2+later+broken*2+last,aa*2+bb*3+cc*3,0,aa),
            ('two-thirds',good+broken*2,b'\x03\x04',0,b'\x03\x04'),
            ('three-quarters',good+broken*3,b'\x03\x04',69,b'\x03\x04'),
            ('only-rejected',broken,b'',69,b'')):
        statuses={}
        for hard in (False,True):
            aa=cli_argv(cli,'pgm','gray'); bb=[stock.exe,'-v','error','-f','image2pipe','-c:v','pgm','-i','pipe:0',
                 '-c:v','rawvideo','-threads:v','1','-pix_fmt','gray','-f','rawvideo','pipe:1']
            if hard: aa.insert(1,'-xerror'); bb.insert(1,'-xerror')
            want=(183,strict_pixels) if hard else (default_status,pixels)
            for label,cmd in (('stock',bb),('vive',aa)):
                r=run(cmd,wire);require((name,label,hard),(r.returncode,r.stdout),want)
            statuses['xerror' if hard else 'default']=dict(status=want[0],raw_hex=want[1].hex())
        thresholds[name]=statuses
    converted={}
    for a,b in pairs():
        cmd=cli_argv(cli,a.family,'rgba')
        r=run(cmd,a.wire+b.wire)
        ref=stock.decode('rgba-'+a.name,a.family,'rgba',a.wire+b.wire,'pipe',2)
        require(a.name+' RGBA stock',(ref.returncode,len(ref.stdout)),(0,a.width*a.height*8))
        require(a.name+' checked RGBA',(r.returncode,r.stdout),(0,ref.stdout))
        converted[f'P{a.kind}']=len(r.stdout)
    # Same-size differing families can also converge on one requested RGBA layout.
    a=list(pairs())[1][0]; b=list(pairs())[5][0]
    mixed_wire=a.wire+b.wire
    r=run(cli_argv(cli,a.family,'rgba'),mixed_wire)
    ref=stock.decode('mixed-rgba',a.family,'rgba',mixed_wire,'pipe',2)
    require('mixed RGBA stock',(ref.returncode,len(ref.stdout)),
            (0,4*(a.width*a.height+b.width*b.height)))
    require('mixed pixel families to same-size RGBA',(r.returncode,r.stdout),(0,ref.stdout))
    mixed_rgba_bytes = len(r.stdout)
    small=b'P5\n1 1\n255\n\x7f'
    rr=run(cli_argv(cli,'pgm','gray'),a.wire+small)
    ref=stock.decode('dimension-change','pgm','gray',a.wire+small,'pipe',2)
    require('auto-scale later image',(rr.returncode,rr.stdout),(ref.returncode,ref.stdout))
    require('stock auto-scales later image',(ref.returncode,ref.stdout),(0,a.pixels+b'\x7f'*(a.width*a.height)))
    # A single named image2 input has one demuxed packet. image2pipe parses
    # concatenated images, whether its descriptor is a pipe or a regular file.
    source=work/'two.pgm'; source.write_bytes(first+first)
    for mode,expected in (('image2',b'P#'),('image2pipe',b'P#P#')):
        args=cli_argv(cli,'pgm','gray');args[2]=mode;args[6]=str(source)
        app=run(args)
        refcmd=[stock.exe,'-v','error','-f',mode,'-c:v','pgm','-i',source,'-threads:v','1',
                '-c:v','rawvideo','-pix_fmt','gray','-f','rawvideo','pipe:1']
        baseline=run(refcmd)
        require(('file demux',mode),(app.returncode,app.stdout,baseline.returncode,baseline.stdout),
                (0,expected,0,expected))
    zero=run(cli_argv(cli,'pgm','gray',0),first)
    require('zero requested pictures',(zero.returncode,zero.stdout),(0,b''))
    def chunk(tag,payload):
        return struct.pack('>I',len(payload))+tag+payload+struct.pack('>I',zlib.crc32(tag+payload))
    png=b'\x89PNG\r\n\x1a\n'+chunk(b'IHDR',struct.pack('>IIBBBBB',1,1,8,2,0,0,0))+chunk(
        b'IDAT',zlib.compress(b'\x00\x0a\x14\x1e'))+chunk(b'IEND',b'')
    qoi=b'qoif'+struct.pack('>IIBB',1,1,3,0)+bytes((254,10,20,30))+b'\0'*7+b'\1'
    pam=b'P7\nWIDTH 1\nHEIGHT 1\nDEPTH 1\nMAXVAL 255\nTUPLTYPE GRAYSCALE\nENDHDR\nZ'
    fallback={}
    for codec,mode,wire,expected in (('png','rgba',png,bytes((10,20,30,255))),
            ('qoi','rgba',qoi,bytes((10,20,30,255))),('pam','gray',pam,b'Z')):
        aa=[cli,'-f','image2pipe','-i','pipe:0','-pix_fmt',mode,'-f','rawvideo','pipe:1']
        r=run(aa,wire); oracle=stock.decode('auto-'+codec,codec,mode,wire,'pipe')
        require('automatic '+codec,(r.returncode,r.stdout,oracle.returncode,oracle.stdout),(0,expected,0,expected))
        fallback[codec]=r.stdout.hex()
    many=8192;raw=run(cli_argv(cli,'pgm','gray'),first*many)
    require('many short packets',(raw.returncode,raw.stdout),(0,b'P#'*many))
    return dict(six_families=result,four_stock_specific_frames=True,error_policy=thresholds,
                rgba_bytes=converted,mixed_gray_rgb_to_rgba_bytes=mixed_rgba_bytes,shape_change=dict(
                    checked_status=rr.returncode,checked_output_bytes=len(rr.stdout),stock_output_bytes=len(ref.stdout)),
                auto_image_decoders=fallback,many_short_frames=dict(frames=many,input_bytes=len(first)*many,output_bytes=len(raw.stdout)),
                named_file_demux_output_bytes=dict(image2=2,image2pipe=4),zero_cap_output_bytes=0,
                malformed_live_input_rejected_before_close=True,bad_second={'cap1_status':0,'default_cap2_status':0,'xerror_cap2_status':bad_status,'first_image_hex':b'P#'.hex()})


def workspace(cc, units, work):
    # Count only the production stream's explicit storage on these native
    # paths. The libc/stdio, child process and independent codec are excluded.
    stream, io, binary = (work/name for name in ('stream.o','io.o','workspace'))
    flags=[cc,'-std=c11','-O2','-ffunction-sections','-fdata-sections','-I',PORT]
    subprocess.run([*flags,'-Dmalloc=pnm_measured_malloc','-Drealloc=pnm_measured_realloc',
                    '-Dfree=pnm_measured_free','-c',HERE/'stream.c','-o',stream],check=True)
    subprocess.run([*flags,'-Dmain=embedded_media_cli','-c',PORT/'main.c','-o',io],check=True)
    names=['pnm_packet','pnm_packet_decode','pnm_packet_tail','pnm_packet_recover','pnm_packet_cadence',
           'pam_info','pam_decode','sws_image_lanes','sws_row_bytes','sws_resize']
    strip='-Wl,-dead_strip' if sys.platform=='darwin' else '-Wl,--gc-sections'
    subprocess.run([*flags,strip,HERE/'packet_workspace.c',stream,io,PORT/'swscale/image_buffer.c',PORT/'swscale/image_dispatch.c',
                    *(units/(n+'.o') for n in names),'-o',binary],check=True)
    raw=b'P5\n2 1\n255\nP#'
    a=b'P2\n2 1\n255\n3 4\n';bad=b'P2\n2 1\n3\n8 #'+b'x'*2100000+b'\n'
    second=b'P5\n2 1\n255\n\x07\x08'
    rows=[]
    for kind,wire,pixels in (('one',raw,b'P#'),('8192',raw*8192,b'P#'*8192),
            ('131072',raw*131072,b'P#'*131072),
            ('long-valid-comment',b'P2\n2 1\n255\n1 #'+b'x'*1100000+b' P ignored\n2\n',b'\x01\x02'),
            ('discarded-comment-between-good',a+bad+second,b'\x03\x04\x07\x08\x07\x08')):
        r=run([binary],wire)
        require(kind+' measured stream',(r.returncode,r.stdout),(0,pixels))
        prefix,peak,largest,events,live=r.stderr.decode().split()
        require('workspace balanced',(prefix,live),('workspace','0'))
        rows.append(dict(profile=kind,input_bytes=len(wire),output_bytes=len(pixels),
                         peak_stream_bytes=int(peak),largest_request=int(largest),allocation_events=int(events)))
    require('bounded independent of total stream length',len({row['peak_stream_bytes'] for row in rows[:3]}),1)
    assert rows[4]['peak_stream_bytes'] < len(bad)//8
    return rows


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--reference',type=Path,required=True)
    ap.add_argument('--library',type=Path,required=True)
    ap.add_argument('--cli',type=Path)
    ap.add_argument('--sanitized-cli',type=Path,help='separately instrumented complete product')
    ap.add_argument('--stock-producer',type=Path,help='retained FFmpeg producer JSON')
    ap.add_argument('--compiler-revision',help='nativeC producer used by the supplied builds')
    ap.add_argument('--journal',type=Path)
    ap.add_argument('--report',type=Path)
    ap.add_argument('--sanitize-c',type=Path,nargs=5,metavar=('PROBE_C','DECODE_C','TAIL_C','RECOVER_C','CADENCE_C'))
    ap.add_argument('--runtime',type=Path)
    ap.add_argument('--cc',default='clang')
    ap.add_argument('--workspace-dir',type=Path,help='production native-object directory for allocation census')
    a=ap.parse_args()
    with tempfile.TemporaryDirectory(prefix='vive-pnm-packets-') as tmp:
        work=Path(tmp);stock=Stock(a.reference.resolve(),work)
        probe=stock.exe.with_name('ffprobe')
        if a.sanitize_c and not a.runtime: ap.error('--sanitize-c requires --runtime')
        journal_path=a.journal or (work/'calls.bin' if a.sanitize_c else None)
        journal=journal_path.open('wb') if journal_path else None
        native=Native(a.library,journal)
        try:
            cases,prefixes=check_pairs(native,stock,probe)
            report=dict(ffmpeg_revision=REVISION,ffmpeg_banner=stock.version[:1],host=platform.machine(),
                        pairs=cases,proper_live_prefixes=prefixes,compatibility=compatibility(native,stock,probe),
                        mixed=mixed(native,stock,probe),errors=prefix_errors(native,stock,probe))
            report['native_calls']={op:dict(refused=counts[0],accepted=counts[1]) for op,counts in zip(('probe','decode','discard_suffix','recover_packet','output_cadence'),native.attempts)}
            if a.cli: report['cli']=check_cli(a.cli.resolve(),work,stock)
            if a.sanitized_cli:
                if not a.cli: ap.error('--sanitized-cli requires --cli')
                instrumented=check_cli(a.sanitized_cli.resolve(),work,stock)
                require('complete sanitized vs normal streams',instrumented,report['cli'])
                report['whole_program_sanitizers']=dict(same_cases_and_outputs=True,detected_diagnostics=0,
                    release_bytes=a.cli.stat().st_size,sanitized_bytes=a.sanitized_cli.stat().st_size)
            if a.compiler_revision: report['nativeC_revision']=a.compiler_revision
            if a.stock_producer:
                receipt=json.loads(a.stock_producer.read_text())
                require('FFmpeg producer revision',receipt['ffmpeg_revision'],REVISION)
                sizes=receipt['builds']['stock']
                require('FFmpeg producer binary sizes',(stock.exe.stat().st_size,probe.stat().st_size),
                        (sizes['ffmpeg_bytes'],sizes['ffprobe_bytes']))
                report['stock_producer']=dict(revision=receipt['ffmpeg_revision'],cc=receipt['cc'],
                    ffmpeg_bytes=sizes['ffmpeg_bytes'],ffprobe_bytes=sizes['ffprobe_bytes'])
        finally:
            if journal: journal.close()
        if a.workspace_dir: report['stream_allocations']=workspace(a.cc,a.workspace_dir,work)
        if a.sanitize_c:
            binary=work/'packet-sanitize'
            opts=['-O1','-g','-fsanitize=address,undefined','-fno-sanitize-recover=all','-fno-omit-frame-pointer']
            subprocess.run([a.cc,*opts,'-I',a.runtime,HERE/'packet_sanitize.c',*a.sanitize_c,'-o',binary],check=True)
            replay=run([binary,journal_path])
            require('ASan/UBSan runtime',(replay.returncode,replay.stderr),(0,b''))
            report['sanitizer']=dict(flags=opts,exact_malloc_views=True,empty_view_poisoned=True,
                    returncode=0,diagnostic_bytes=0,replay=replay.stdout.decode().strip())
    out=json.dumps(report,indent=2)+'\n'
    if a.report: a.report.write_text(out)
    else: print(out,end='')


if __name__=='__main__':
    main()
