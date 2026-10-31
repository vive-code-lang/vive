"""Actual packet records, original aggregates and checked leaf use are separate facts."""
import hashlib
import json
from pathlib import Path
import re

HERE=Path(__file__).resolve().parent
PREFIX='$VIVE_ROOT/surface/tests/libraries/borrowed-bytes/av1/packet'
RESULTS=HERE.parents[5]/'docs/research/results/borrowed-byte-calls'


def validate_library(data):
    assert data['status']=='passed' and data['source_dirty'] is False
    assert data['normal_admission'] is False and data['packet_execution'] is False
    assert data['route']=='surface-core-packet-library-preflight-v1'
    for key in ('source_revision','core_tools_built_from'):assert re.fullmatch('[0-9a-f]{40}',data[key])
    commands={row['label']:row for row in data['commands']}
    assert len(commands)==len(data['commands'])==17
    for row in commands.values():assert row['exit_code']==0 and not row['stderr'] and 'outcome' not in row
    assert '--no-local-exports' in commands['build-baseline']['argv']
    assert '-Dvive_av1_sized_obu_header=vive_av1_sized_obu_header_core' in commands['core-header']['argv']
    assert commands['export-source']['argv'][-2:]==['surface_export','vive_surface_header']
    assert data['surface']['normal_admission'] is False and data['surface']['api']['profile']=='scalar-0-internal-byte-views'
    assert data['surface']['source']==(HERE.parent/'program.vive').read_text() and data['surface']['mappings']
    assert json.loads(commands['emit-source']['stdout'])==data['surface']
    assert len(data['headers'])==2
    for profile in ('core','surface'):
        row=next(r for r in data['headers'] if r['profile']==profile)
        stats=dict(calls=4381,accepted=1574,traps=0,violations=0)
        assert row==dict(profile=profile,cases=4381,accepted=1574,refused=2807,stats=stats)
        lines=commands[profile+'-headers']['stdout'].splitlines()
        assert lines[0]=='4381 1574 2807' and json.loads(lines[1])==stats
        assert commands[profile+'-headers']['argv']==['$RUNS/'+profile+'/headers',
            '$VIVE_ROOT/surface/tests/libraries/borrowed-bytes/av1/headers.bin']
        flags=commands[profile+'-bridge']['argv']
        assert ('-DVIVE_SURFACE_PACKET' in flags)==(profile=='surface')
        assert flags[-4:]==['-c',PREFIX+'/bridge.c','-o','$RUNS/'+profile+'/packet_bridge.o']


def validate(data):
    assert data['status']=='passed' and data['source_dirty'] is False and data['normal_admission'] is False
    assert data['route']=='actual-source-av1-packet-receiver-v1'
    for key in ('source_revision','core_tools_built_from','library_source'):assert re.fullmatch('[0-9a-f]{40}',data[key])
    library=json.loads((RESULTS/'packet-library.json').read_text());validate_library(library)
    assert data['core_tools_built_from']==library['core_tools_built_from'] and data['library_source']==library['source_revision']
    sources={row['distribution']:row for row in data['sources']}
    assert len(sources)==len(data['sources'])==2 and set(sources)=={'official','git'}
    assert sources['official']['url']=='https://ffmpeg.org/releases/ffmpeg-8.1.1.tar.xz'
    assert sources['git']['git_commit']=='239f2c733de417201d7ad3b3b8b0d9b63285b2b1'
    assert sources['git']['url']=='https://codeload.github.com/FFmpeg/FFmpeg/tar.gz/'+sources['git']['git_commit']
    builds={(r['distribution'],r['profile']):r for r in data['builds']}
    assert len(builds)==len(data['builds'])==6
    commands={row['label']:row for row in data['commands']}
    assert len(commands)==len(data['commands'])
    for row in commands.values():assert row['exit_code']==0 and not row['stderr'] and 'outcome' not in row
    media=json.loads((HERE/'media.json').read_text())
    assert len(media)==18
    references=json.loads((HERE/'expected.json').read_text())
    expected={(r['case'],r['chunk'],r['seekable']):r for r in references}
    assert len(expected)==len(references)==72
    runs={(r['distribution'],r['profile'],r['case'],r['chunk'],r['seekable']):r for r in data['runs']}
    assert len(runs)==len(data['runs'])
    wanted_runs,wanted_commands=set(),set()
    source_calls=0
    for distribution in ('official','git'):
        for profile in ('stock','core','surface'):
            source=sources[distribution]['root' if profile=='stock' else 'patched']
            build='$FFMPEG/build-'+distribution+'-'+profile
            configuration=builds[distribution,profile]
            assert configuration['source']==source
            configure,make=configuration['commands']
            assert configure['label']=='configure' and make['label']=='make'
            assert configure['exit_code']==make['exit_code']==0
            flags=[source+'/configure','--disable-everything','--disable-autodetect','--disable-doc','--disable-programs',
                '--disable-network','--disable-debug','--disable-x86asm','--enable-demuxer=obu','--enable-parser=av1',
                '--cc=clang-18','--host-cc=clang-18','--enable-version3','--optflags=-O2']
            if profile!='stock':flags+=['--enable-libvive-av1-obu','--extra-cflags=-I$LIBRARIES/'+profile,'--extra-ldflags=-L$LIBRARIES/'+profile]
            assert configure['argv']==flags
            assert make['argv']==['make','-j8','libavformat/libavformat.a','libavcodec/libavcodec.a','libavutil/libavutil.a']
            label=distribution+'-'+profile;directory='$RUNS/'+label
            cflags=['clang-18','-std=c11','-O2','-D_POSIX_C_SOURCE=200809L','-I',source,'-I',build,'-I',PREFIX]
            wanted_commands.update((label+'-caller',label+'-link'))
            assert commands[label+'-caller']['argv']==[*cflags,'-Dmain=packet_original_main','-c',PREFIX+'/original.c','-o',directory+'/caller.o']
            archives=[build+'/libavformat/libavformat.a',build+'/libavcodec/libavcodec.a',build+'/libavutil/libavutil.a']
            if profile!='stock':archives.append('$LIBRARIES/'+profile+'/libvive_av1_obu.a')
            assert commands[label+'-link']['argv']==[*cflags,*(['-DVIVE_STOCK_PACKET'] if profile=='stock' else []),
                directory+'/caller.o',PREFIX+'/driver.c','-Wl,--start-group',*archives,'-Wl,--end-group','-lm','-pthread','-latomic','-o',directory+'/packets']
            for case in media:
                for chunk in (7,32768):
                    for seekable in (0,1):
                        key=(distribution,profile,case['case'],chunk,seekable);wanted_runs.add(key)
                        row=runs[key];target=expected[case['case'],chunk,seekable]
                        command=label+'-'+case['case']+'-'+str(chunk)+'-'+str(seekable);wanted_commands.add(command)
                        record=directory+'/'+case['case']+'-'+str(chunk)+'-'+str(seekable)+'.records'
                        assert row['record']==record
                        assert commands[command]['argv']==[directory+'/packets','$RECEIVER/packet-media/'+case['input'],str(chunk),str(seekable),'1',record]
                        first,second=commands[command]['stdout'].splitlines()
                        status,packets,payload,digest,wall,cpu=map(int,first.split())
                        assert wall>=0 and cpu>=0
                        wanted={k:target[k] for k in ('status','packets','packet_bytes','digest','recorded_bytes')}
                        assert row['observed']==wanted
                        assert (status,packets,payload,digest)==tuple(wanted[k] for k in ('status','packets','packet_bytes','digest'))
                        stats=dict(calls=0,accepted=0,traps=0,violations=0) if profile=='stock' else dict(
                            calls=target['header_calls'],accepted=target['accepted'],traps=0,violations=0)
                        assert row['stats']==json.loads(second)==stats
                        assert row['exact_stock_record'] is (None if profile=='stock' else True)
                        assert re.fullmatch('[0-9a-f]{64}',row['record_sha256'])
                        if not wanted['recorded_bytes']:assert row['record_sha256']==hashlib.sha256(b'').hexdigest()
                        if profile!='stock':assert row['record_sha256']==runs[distribution,'stock',case['case'],chunk,seekable]['record_sha256']
                        if profile=='surface':source_calls+=stats['calls']
    assert set(commands)==wanted_commands and set(runs)==wanted_runs
    assert data['histories']==432 and data['exact_packet_records']==288 and data['source_header_calls']==source_calls==7600
