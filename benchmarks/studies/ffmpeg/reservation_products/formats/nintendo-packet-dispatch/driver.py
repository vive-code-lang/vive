# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Count the registered Nintendo seek/read/unref interval on file and resident AVIO."""
import json
from pathlib import Path
import shutil
import sys
import urllib.request

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from sdk import ORIGINS, apply, archives, counter_result, issuer, link, observation, provider, sdk

FATE = 'https://raw.githubusercontent.com/luke-cha/fate-suite/2ce757f11e2c5fbf74ff470bb3db71212f2dc7fa/'
FILMS = {'brstm':('audio/adpcm_thp/lozswd_partial.wav',3),
         'bcstm':('audio/adpcm_thp_le/loz-mm-mikau.wav',5),
         'bfstm':('audio/adpcm_thp/spl-forest-day.wav',16)}
MODULES = {'nintendo_directory':'NINTENDO_DIRECTORY', 'nintendo_geometry':'NINTENDO_GEOMETRY',
           'nintendo_history':'NINTENDO_HISTORY', 'nintendo_packet_io':'NINTENDO_IO',
           'nintendo_pcm':'NINTENDO_PCM_PACKET', 'nintendo_stream':'NINTENDO_STREAM',
           'nintendo_packets':'NINTENDO_PACKETS'}


def build(study,args):
    root, port = study.output(args.cache), study.source(args.sources,'port')
    core = issuer(study,args)
    for name,(url,_) in FILMS.items():
        output = root/(name+'.bin')
        if not output.exists():
            output.write_bytes(args.inputs[name].read_bytes() if name in args.inputs else urllib.request.urlopen(FATE+url).read())
    prior = root/'prior-port'
    if not (prior/'prepared').exists():
        shutil.copytree(port,prior,dirs_exist_ok=True)
        apply(prior,HERE/'prior-packet.patch')
        (prior/'prepared').touch()
    packages = {}
    for module in MODULES:
        editions = ('prior','selected') if module == 'nintendo_packets' else ('shared',)
        for edition in editions:
            directory = root/'providers'/edition/module
            if not list(directory.glob('libvive_*.a')):
                provider(prior if edition=='prior' else port,core,args.cc,directory,module)
            archive, = directory.glob('libvive_*.a')
            packages[module,edition]=directory,archive
    receipts=[]
    for origin in ORIGINS:
        stock=sdk(args,origin)
        for arm in ('stock','prior','selected'):
            dest=root/origin/arm
            dest.mkdir(parents=True,exist_ok=True)
            if not (dest/'client').is_file():
                libs,providers={},[]
                if arm!='stock':
                    flags=[]
                    for module,flag in MODULES.items():
                        directory,archive=packages[module,arm if module=='nintendo_packets' else 'shared']
                        flags+=['-DCONFIG_LIBVIVE_'+flag+'=1','-I'+str(directory)]
                        providers.append(archive)
                    patches=[HERE/'prior-format.patch']
                    if arm=='selected':
                        patches.append(HERE/'selected-format.patch')
                    libs=archives(stock,dest,patches,flags)
                link(stock,dest/'client',libs,providers,HERE/'client.c')
            receipts.append(dict(origin=origin,arm=arm,sdk=str(stock),registered_demuxers=['brstm','bfstm']))
    (root/'build.json').write_text(json.dumps(receipts,indent=2)+'\n')


def jobs(study,products,work):
    from model import Job
    root=study.output(products.cache)
    result=[]
    for origin in ORIGINS:
        for film,(_,blocks) in FILMS.items():
            for route in ('file','resident'):
                for quantity in (1,32):
                    direct,counted={},{}
                    for arm in ('stock','prior','selected'):
                        args=[root/origin/arm/'client',root/(film+'.bin'),'brstm' if film=='brstm' else 'bfstm',
                              route,blocks,14336,quantity]
                        wire=work/f'{origin}-{film}-{route}-{quantity}-{arm}.packets'
                        direct[arm]=[sys.executable,HERE.parent/'witness.py',wire,'--',*args,wire]
                        counted[arm]=[sys.executable,HERE.parent/'count.py','start',*args,'-']
                    result.append(Job(f'{origin}-{film}-{route}-{quantity}',counted,observation,quantity,'registered packet',
                                      inner_timer=counter_result,qualification=direct))
    return result
