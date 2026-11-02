#!/usr/bin/env python3
"""Replay the checked N64 callback, selected literal call sites and original packet/fault histories."""
import argparse
import gzip
import json
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[6]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.core.literal_calls import sources
from benchmarks.studies.core.resources.issuer import elf
from reservation_products.issued_sdk import link_client


def histories(wire, book):
    first = wire[:9]
    books = [(None,'absent'),(b'\0\2'+book[2:],'wrong version'),(book[:2]+b'\0\3'+book[4:],'wrong order'),
             (book[:4]+b'\0\0','zero rows'),(book[:4]+b'\0\x09'+book[6:],'nine rows'),(book[:5],'short header'),(book[:-1],'short rows')]
    for form in ('direct','public'):
        for blocks in (1,16,803):
            size = 9 * blocks
            packets = [wire[i:i+size] for i in range(0,len(wire),size)]
            yield f'entire publisher recording/{blocks}', form, 1, book, None, [*packets,None,packets[0]]
        for channels in (0,1,2):
            yield 'registered mono acceptance', form, channels, book, None, []
        for n in (1,8,9,10,17,18,19):
            yield f'complete 9-byte blocks/{n}', form, 1, book, None, [wire[:n]]
        for table,label in books:
            yield 'coefficient table/'+label, form, 1, table, None, [first]
        bad = bytes([(first[0] & 0xf0) | 4]) + first[1:]
        yield 'unpopulated predictor and failed-state rollback', form, 1, book, None, [first+bad,first]
        yield 'complete smaller codebook', form, 1, book[:4]+b'\0\x01'+book[6:38], None, [bytes([first[0]&0xf0])+first[1:]]
    for fault in ('before','after','shortin','shortout','aliasio'):
        yield 'actual allocator/AVBufferRef failure', 'direct', 1, book, fault, [wire[:18],wire[:9]]


def execute(app, form, channels, book, fault, packets, profile=None, marker='vive_adpcm_decode_frame'):
    command = [app, 'adpcm_n64', str(channels), '0', form]
    if profile:
        command = ['valgrind','--tool=callgrind','--collect-atstart=no','--toggle-collect='+marker,
                   '--callgrind-out-file='+str(profile),*command]
    stdin = b''.join(struct.pack('>I',0xffffffff if p is None else len(p)) + (p or b'') for p in packets)
    env = {**os.environ,'N64_CODEBOOK':'-' if book is None else book.hex(), 'ADPCM_FAULT':fault or ''}
    r = subprocess.run(command, input=stdin, env=env, capture_output=True)
    if r.returncode:
        return [], {'process_status': r.returncode}
    frames, events, off = [], {key: [] for key in ('OPEN','CALL','FLUSH','CLOSE','RELEASE')}, 0
    while off < len(r.stdout):
        size, = struct.unpack_from('>I',r.stdout,off)
        frames.append(r.stdout[off+4:off+4+size]); off += 4+size
    for line in r.stderr.decode(errors='replace').splitlines():
        key, *values = line.split()
        if key in ('OPEN','CALL','FLUSH','CLOSE','RELEASE'):
            events.setdefault(key,[]).append(list(map(int,values)))
    return frames, events


def site_control(source, lanes):
    sites = list(re.finditer(r'(?m)^(L\d+: )if \(vv_p_5\(',source))
    if len(sites) != 8:
        raise ValueError('the original unrolled parent must expose eight N64 lane calls')
    for lane in reversed(lanes):
        at = sites[lane].end(1)
        source = source[:at] + '[[clang::always_inline]] ' + source[at:]
    return source


def build(issuers, base, origin, out, cc, full):
    sdk = base.parent / 'codec-sdk-game' / origin / 'build'
    upstream = (sdk/'src').resolve()
    registered = base/origin/'cached'/'libavcodec-adpcm.o'
    provider = base/'providers/cached'
    archive = 'libvive_adpcm_decode.a'
    member = sources.PROCEDURE
    products = {}
    emitted = {role: subprocess.check_output(sources.invocation(issuer,'unrolled'), env={**os.environ,'VIVE_STDLIB':str(issuer['std'])}).decode()
               for role,issuer in issuers.items()}
    if full:
        for role,lanes in [('lanes-0-3',range(4)),('lanes-4-7',range(4,8)),('lanes-0-7',range(8))]:
            emitted[role] = site_control(emitted['parent'],lanes)
    for role, text in emitted.items():
        issuer = issuers.get(role,issuers['parent'])
        folder = out / role; folder.mkdir(exist_ok=True)
        unit = folder / (member+'.c'); obj = unit.with_suffix('.o'); unit.write_text(text)
        subprocess.run([cc,'-std=c11','-O2','-fPIC','-I',issuer['core']/'runtime','-include',provider/'adpcm_exports.h','-c',unit,'-o',obj],check=True)
        lib = folder / archive; shutil.copyfile(provider/archive,lib)
        subprocess.run(['ar','rcs',lib,obj],check=True)
        for app,flags in [('counter',['-DN64_DEFAULT_BUFFER']),('faults',[])]:
            link_client(sdk,upstream,HERE/'client.c',folder/app,cc,[registered,lib],flags=flags)
        products[role] = {'root':folder,'object':elf(obj),'selected_sites':text.count('[[clang::always_inline]]'),
                          'linked_client_bytes':(folder/'counter').stat().st_size}
    native = out/'upstream'; native.mkdir(exist_ok=True)
    link_client(sdk,upstream,HERE/'client.c',native/'faults',cc,[])
    corrected=out/'corrected-C';corrected.mkdir(exist_ok=True)
    link_client(sdk,upstream,HERE/'client.c',corrected/'counter',cc,[base/origin/'corrected/libavcodec-adpcm.o'],flags=['-DN64_DEFAULT_BUFFER'])
    return products,native/'faults',corrected/'counter'


def checked_histories(products, stock, media, full):
    wire = (media/'whole.raw').read_bytes(); book=(media/'codebook.bin').read_bytes()
    gold = (media/'whole.pcm').read_bytes(); upstream=(media/'whole-upstream.pcm').read_bytes()
    expected=json.loads(gzip.decompress((HERE/'original-histories.json.gz').read_bytes()))
    actors={'upstream':stock,**{k:v['root']/'faults' for k,v in products.items()}}
    checked=[]
    for index,((label,form,ch,table,fault,packets),original) in enumerate(zip(histories(wire,book),expected,strict=True)):
        if not full and index not in (2,3,8,13,20,44,48):
            continue
        images={}
        for role,app in actors.items():
            frames,events=execute(app,form,ch,table,fault,packets)
            key='stock' if role=='upstream' else 'selected'
            if events!=original['events'][key] or list(map(len,frames))!=original['frames'][key]:
                raise ValueError(f'{role} changed original {index} {label} events or frame sizes: {events!s:.450}')
            if frames and frames[-1]!=frames[0]:
                raise ValueError(f'{role} changed the first retained frame after close')
            if label.startswith('entire publisher recording'):
                target=upstream if role=='upstream' else gold
                if b''.join(frames[:len(packets)-2])!=target:
                    raise ValueError(f'{role} changed the independent complete recording')
            images[role]=frames
            if role not in ('upstream','parent') and frames!=images['parent']:
                raise ValueError(f'{role} changed checked PCM for {index} {label}')
        checked.append({'index':index,'label':label,'form':form,'channels':ch,'fault':fault,
                        'frames':original['frames'],'events':original['events']})
    return checked


def measure(args,out):
    issuers=sources.selections(args)
    base=(args.sdk_cache or args.cache).resolve()/'historical/reservation-products/n64-vadpcm'
    if not (base/args.origin/'cached/libavcodec-adpcm.o').is_file():
        raise SystemExit('prepare ffmpeg-port-n64-vadpcm in --sdk-cache first; see the literal-call README')
    products,stock,corrected=build(issuers,base,args.origin,out,args.cc,args.full)
    media=base/'media'; histories_checked=checked_histories(products,stock,media,args.full)
    raw=(media/'whole.raw').read_bytes(); book=(media/'codebook.bin').read_bytes(); gold=(media/'whole.pcm').read_bytes()
    counts=[]
    counters={role:(data['root']/'counter','vive_adpcm_decode_frame') for role,data in products.items()}
    counters['corrected-C']=(corrected,'adpcm_decode_frame')
    if args.check_only:
        frames,_=execute(corrected,'direct',1,book,None,[raw[:4095],raw[4095:]])
        if frames[-1]!=frames[0] or b''.join(frames[:-1])!=gold:
            raise ValueError('corrected FFmpeg C changed the author PCM or retained first frame')
    else:
        for shape,packets,expected in [('one',[raw[:9]],gold[:32]),('whole',[raw[:4095],raw[4095:]],gold)]:
            if shape=='whole' and not (args.full or args.shape=='whole') or shape=='one' and args.shape=='whole' and not args.full:
                continue
            for role,(app,marker) in counters.items():
                for rep in range(2 if args.full else 1):
                    profile=app.parent/f'{shape}-{rep}.callgrind'
                    frames,_=execute(app,'direct',1,book,None,packets,profile,marker)
                    if len(frames)!=len(packets)+1 or frames[0]!=frames[-1] or b''.join(frames[:-1])!=expected:
                        raise ValueError(f'{role}/{shape} changed marked PCM or the retained first frame')
                    ir=int(re.search(r'(?m)^totals: (\d+)$',profile.read_text())[1])
                    counts.append(dict(role=role,shape=shape,repetition=rep,marker=marker,callback_Ir=ir,pcm_bytes=len(expected)))
    return dict(study='ffmpeg-n64-literal-calls',scope='Callgrind Ir inside each registered decode callback',origin=args.origin,
                issuers={k:v['revision'] for k,v in issuers.items()}, objects={k:{n:m for n,m in v.items() if n!='root'} for k,v in products.items()},
                histories=histories_checked, counts=counts)


def main():
    ap=argparse.ArgumentParser(description=__doc__);sources.arguments(ap)
    ap.add_argument('--sdk-cache',type=Path,help='prepared ffmpeg-port-n64-vadpcm cache')
    ap.add_argument('--origin',choices=('official','git'),default='official')
    ap.add_argument('--shape',choices=('one','whole'),default='one');args=ap.parse_args()
    with tempfile.TemporaryDirectory(prefix='vive-n64-literal-') as scratch:
        out=(args.artifacts or Path(scratch)).resolve();out.mkdir(parents=True,exist_ok=True)
        report=json.dumps(measure(args,out),indent=2)+'\n'
        if args.report:args.report.write_text(report)
        else:print(report,end='')

if __name__=='__main__':main()
