"""Grade the complete original ATI film and retain each original child clock boundary."""
from functools import partial
import json
from pathlib import Path
import sys

from model import Job
from registered import exact
from reservation_products import studies
from reservation_products.images.avi_codecs.receiver import movie
from reservation_products.images.registered_avi.receiver import measured,whole_decode


HERE = Path(__file__).resolve().parent


def guest(name,symbol,actors,packets,gold,work,sites='-',passes=1):
    commands,outputs = {},{}
    for arm,exe in actors.items():
        output = work/(name+'-'+arm+'.yuv410p')
        outputs[arm] = output
        commands[arm] = [sys.executable,HERE/'profile.py',symbol,arm,sites,gold,output,work/(name+'-'+arm+'.callgrind'),
                         exe.with_name('pc-resident' if sites!='-' else 'profile-resident'),passes,packets]
    return Job(name,commands,partial(exact,gold.read_bytes()),128*passes,'registered frame',output_files=outputs,
               qualification=commands,inner_timer=lambda path:json.loads(path.read_text()))


def resident(name,actors,passes,packets,gold,work,carry):
    frames = 128*passes
    if not carry:
        return measured(name,'cljr-resident',actors,lambda exe:[exe.with_name('resident'),passes,packets],
                        gold,work,frames,1)
    label = name.removeprefix('film-').removesuffix('-resident')
    outputs = {arm:work/(label+'-'+arm+'.yuv410p') for arm in actors}
    commands = {arm:[sys.executable,HERE/'marked_child.py',gold,outputs[arm],exe.with_name('resident'),packets,passes]
                for arm,exe in actors.items()}
    return Job(name,commands,partial(exact,gold.read_bytes()),frames,'registered frame',
               qualification=commands,output_files=outputs,inner_timer=lambda path:json.loads(path.read_text()))


def jobs(study,products,work):
    representative = 'film-one-pass-resident'
    quick_only = products.requested_jobs=={representative}
    arms = study.manifest['default_arms'] if quick_only else study.manifest['arms']
    actors = {arm:study.exe(products,arm) for arm in arms}
    original = studies()['vcr1-decode']
    film,packets,gold,_ = movie(original,products,work,actors,'film',original.manifest['cases']['film'])
    carry = study.id=='vcr1-compiler-carry'
    result = []
    if representative in products.requested_jobs:
        picked = {arm:actors[arm] for arm in study.manifest['default_arms']}
        result.append(resident(representative,picked,1,packets,gold,work,carry))
        if quick_only:
            return result
    if carry:
        result.append(resident('film-five-pass-resident',actors,5,packets,gold,work,carry))
        checked = {a:p for a,p in actors.items() if a.split('-',1)[1] not in ('stock','null')}
        for label,symbol in (('decoder','vcr1_decode_frame'),('pairs','vive_vcr1_pairs'),('row','vive_vcr1_row')):
            result.append(guest('film-'+label+'-guest',symbol,checked,packets,gold,work))
        return result
    fixed = {k:v for k,v in actors.items()if k.split('-',1)[1] in ('native','release-issued','release-short')}
    result.append(resident('film-resident',fixed,12,packets,gold,work,carry))
    for mode in ('file','pipe'):
        subject = film if mode=='file' else 'pipe:0'
        result.append(measured('film-'+mode,'program',fixed,lambda exe:whole_decode(exe,subject,'yuv410p'),gold,work,128,2,
                               film if mode=='pipe' else None))
    crossed = {a:p for a,p in actors.items() if '-core-' in a}
    for label,symbol in (('decoder','vcr1_decode_frame'),('row','vive_vcr1_row')):
        result.append(guest('core-issuer-'+label+'-guest',symbol,crossed,packets,gold,work))
    native = {a:p for a,p in actors.items() if a.endswith('-native')}
    result.append(guest('native-decoder-guest','vcr1_decode_frame',native,packets,gold,work))
    pc_roles = json.loads((study.directory/'pc-sites.json').read_text())
    profiled = {a:p for a,p in actors.items() if a.split('-',1)[1] in pc_roles[a.split('-',1)[0]]}
    result.append(guest('row-bounds-pcs','vive_vcr1_row',profiled,packets,gold,work,study.directory/'pc-sites.json'))
    return result
