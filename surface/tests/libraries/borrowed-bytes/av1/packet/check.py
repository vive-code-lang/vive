#!/usr/bin/env python3
"""Compare actual original FFmpeg packet callers, complete records and leaf counters."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[5]


def inspect_records(data):
    at=count=payload=digest=0
    while at<len(data):
        if len(data)-at<72:raise ValueError('truncated packet metadata')
        fields=struct.unpack_from('=9q',data,at);at+=72
        size=fields[0]
        if size<0 or size>len(data)-at:raise ValueError('invalid packet extent')
        body=data[at:at+size];at+=size
        count+=1;payload+=size;digest+=size+(body[0]+body[-1] if body else 0)
    return dict(packets=count,packet_bytes=payload,recorded_bytes=len(data),digest=digest)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--ffmpeg-builds',type=Path,required=True)
    p.add_argument('--libraries',type=Path,required=True)
    p.add_argument('--receiver',type=Path,required=True)
    p.add_argument('--artifacts',type=Path,required=True)
    args=p.parse_args()
    ffmpeg=args.ffmpeg_builds.resolve();libraries=args.libraries.resolve();receiver=args.receiver.resolve()
    out=args.artifacts.resolve();out.mkdir(parents=True,exist_ok=False)
    pin=subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip()
    assert not subprocess.check_output(['git','status','--porcelain','--','core','surface/compiler',str(HERE.relative_to(ROOT)),
        'ports/ffmpeg/av1_obu'],cwd=ROOT,text=True).strip()
    library=json.loads((libraries/'report.json').read_text())
    assert library['status']=='passed' and library['packet_execution'] is False
    assert not subprocess.check_output(['git','diff',library['source_revision'],pin,'--','core','surface/compiler',
        'ports/ffmpeg/av1_obu',str((HERE/'bridge.c').relative_to(ROOT)),str((HERE/'driver.c').relative_to(ROOT))],cwd=ROOT,text=True).strip()
    sources=json.loads((ffmpeg/'work-manifest.json').read_text())
    assert (receiver/'packets.c').read_bytes()==(HERE/'original.c').read_bytes()
    assert (receiver/'packet-media/cases.json').read_bytes()==(HERE/'media.json').read_bytes()
    media=json.loads((HERE/'media.json').read_text())
    assert len(media)==18 and len({c['case'] for c in media})==18
    for case in media:
        path=receiver/'packet-media'/case['input']
        assert path.stat().st_size==case['bytes']
    records={}
    for name in ('official','git'):
        assert (receiver/(name+'-packet-results.json')).read_bytes()==(HERE/'expected.json').read_bytes()
        records[name]=json.loads((HERE/'expected.json').read_text())
    for rows in records.values():assert len(rows)==72
    data=dict(status='running',route='actual-source-av1-packet-receiver-v1',source_revision=pin,
        core_tools_built_from=library['core_tools_built_from'],source_dirty=False,normal_admission=False,
        library_source=library['source_revision'],sources=[],builds=[],commands=[],runs=[],histories=0,
        exact_packet_records=0,source_header_calls=0,
        scope='Real FFmpeg registered OBU packet loop through internal Source/Core header.18 original inputs and72 histories per distribution/profile; complete local stock/Core/Source packet/metadata equality. Original aggregate tables are additional controls, not original raw packet records. No timing/size, native-proof, normal byte or general database claim.')
    def norm(s):return str(s).replace(str(libraries),'$LIBRARIES').replace(str(receiver),'$RECEIVER').replace(str(ffmpeg),'$FFMPEG').replace(str(out),'$RUNS').replace(str(ROOT),'$VIVE_ROOT')
    def normalize(value):
        if isinstance(value,str):return norm(value)
        if isinstance(value,list):return [normalize(v) for v in value]
        if isinstance(value,dict):return {k:normalize(v) for k,v in value.items()}
        return value
    def save():
        temp=out/'report.tmp';temp.write_text(json.dumps(data,indent=2)+'\n');temp.replace(out/'report.json')
    def run(label,argv):
        actual=subprocess.run(list(map(str,argv)),cwd=ROOT,text=True,capture_output=True,timeout=180)
        data['commands'].append(dict(label=label,argv=[norm(s) for s in argv],exit_code=actual.returncode,
            stdout=norm(actual.stdout),stderr=norm(actual.stderr)));save()
        assert actual.returncode==0 and not actual.stderr,(label,actual.stdout,actual.stderr)
        return actual.stdout
    save()
    try:
        for source in sources:
            distribution=source['distribution']
            data['sources'].append(normalize({**source,'root':str(Path(source['root']).resolve())}))
            expected={(r['case'],r['chunk'],r['seekable']):r for r in records[distribution]}
            assert len(expected)==72
            for profile in ('stock','core','surface'):
                build=ffmpeg/('build-'+distribution+'-'+profile)
                receipt=json.loads((build/'build-receipt.json').read_text())
                assert [r['label'] for r in receipt['commands']]==['configure','make']
                assert all(r['exit_code']==0 for r in receipt['commands'])
                data['builds'].append(normalize(receipt))
                directory=out/(distribution+'-'+profile);directory.mkdir()
                src=(Path(source['root']) if profile=='stock' else Path(source['patched'])).resolve()
                cflags=['clang-18','-std=c11','-O2','-D_POSIX_C_SOURCE=200809L','-I',src,'-I',build,'-I',HERE]
                obj=directory/'caller.o'
                run(distribution+'-'+profile+'-caller',[*cflags,'-Dmain=packet_original_main','-c',HERE/'original.c','-o',obj])
                binary=directory/'packets'
                flags=['-DVIVE_STOCK_PACKET'] if profile=='stock' else []
                archives=[build/'libavformat/libavformat.a',build/'libavcodec/libavcodec.a',build/'libavutil/libavutil.a']
                if profile!='stock':archives.append(libraries/profile/'libvive_av1_obu.a')
                run(distribution+'-'+profile+'-link',[*cflags,*flags,obj,HERE/'driver.c','-Wl,--start-group',*archives,
                    '-Wl,--end-group','-lm','-pthread','-latomic','-o',binary])
                for case in media:
                    for chunk in (7,32768):
                        for seekable in (0,1):
                            label=distribution+'-'+profile+'-'+case['case']+'-'+str(chunk)+'-'+str(seekable)
                            output=directory/(case['case']+'-'+str(chunk)+'-'+str(seekable)+'.records')
                            lines=run(label,[binary,receiver/'packet-media'/case['input'],chunk,seekable,1,output]).splitlines()
                            status,packets,payload,digest,wall,cpu=map(int,lines[0].split())
                            stats=json.loads(lines[1]);assert stats['traps']==0 and stats['violations']==0
                            actual=dict(status=status,packets=packets,packet_bytes=payload,digest=digest)
                            raw=output.read_bytes();observed=inspect_records(raw)
                            assert observed==dict(packets=packets,packet_bytes=payload,recorded_bytes=len(raw),digest=digest)
                            target=expected[case['case'],chunk,seekable]
                            assert all(actual[k]==target[k] for k in actual),(label,actual,target)
                            assert len(raw)==target['recorded_bytes']
                            if profile=='stock':assert stats==dict(calls=0,accepted=0,traps=0,violations=0)
                            else:assert stats==dict(calls=target['header_calls'],accepted=target['accepted'],traps=0,violations=0),(label,stats,target)
                            exact=None
                            if profile!='stock':
                                stock=out/(distribution+'-stock')/output.name
                                assert raw==stock.read_bytes(),label
                                exact=True;data['exact_packet_records']+=1
                            if profile=='surface':data['source_header_calls']+=stats['calls']
                            data['runs'].append(dict(distribution=distribution,profile=profile,case=case['case'],chunk=chunk,
                                seekable=seekable,observed={**actual,'recorded_bytes':len(raw)},stats=stats,
                                exact_stock_record=exact,record=norm(output),record_sha256=hashlib.sha256(raw).hexdigest()))
                            data['histories']+=1;save()
        assert data['histories']==432 and data['exact_packet_records']==288 and data['source_header_calls']>0
        data['status']='passed';save();print('PASS:432 actual packet histories;288 complete Core/Source records match stock; Source leaf use verified')
    except BaseException:
        data['status']='failed';save();raise


if __name__=='__main__':main()
