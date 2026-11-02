"""Count only the registered raw_encode callback while transcoding three original film frames."""
from functools import partial
from pathlib import Path
import json
import importlib.util
import subprocess
import sys

from model import Job
from registered import exact
from reservation_products.images.download import fetch
from reservation_products.images.rawvideo.build import build
from reservation_products.images.rawvideo.receiver import packets


def qualify_allocators(study,products,actors,work):
    source = study.source(products.sources,'qualification')/'ports/ffmpeg/results/rawcodec/grade.py'
    spec = importlib.util.spec_from_file_location('rawvideo_allocator_grade',source)
    grade = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(grade)
    reports = {}
    for origin in ('release','git'):
        rows = []
        for fmt,tag in (grade.FORMATS[0],grade.FORMATS[2],grade.FORMATS[7],grade.FORMATS[9]):
            for mode in grade.FAULTS:
                for route in ('direct','public'):
                    case = (fmt,tag,5,3,mode,route)
                    native = grade.call(actors[origin+'-stock'].with_name('refusal'),case,work)
                    checked = grade.call(actors[origin+'-initial'].with_name('refusal'),case,work)
                    fields = checked[1]
                    if checked[0]!=0 or (fields['got']=='1' and checked!=native):
                        raise ValueError(f'{origin} failed the registered allocator case {case}')
                    if fields['got']!='1' and (int(fields['ret'])>=0 or fields['changed']!='0' or checked[2]):
                        raise ValueError(f'{origin} changed a refused packet in {case}')
                    rows.append(dict(format=fmt,tag=tag,mode=mode,route=route,stock_return=native[0],
                                     stock_fields=native[1],checked_fields=fields))
        refused = sum(r['checked_fields']['got']!='1' for r in rows)
        faults = sum(r['stock_return']<0 for r in rows)
        if (len(rows),refused,faults)!=(104,72,8):
            raise ValueError(f'{origin} changed the original allocator/refusal disposition')
        reports[origin] = dict(cases=rows,checked_refused=refused,stock_signals=faults)
    (work/'allocator-qualification.json').write_text(json.dumps(reports,indent=2)+'\n')


def jobs(study, products, work):
    actors = {name:study.exe(products,name) for name in study.manifest['arms']}
    qualify_allocators(study,products,actors,work)
    stock = next(exe for name,exe in actors.items() if name.endswith('-stock'))
    media = products.inputs.get('media', products.cache/'historical/samples')
    film = products.inputs.get('r210', media/'r210/r210.avi')
    if not film.is_file():
        fetch(film,'https://fate-suite.ffmpeg.org/r210/r210.avi')
    result = []
    for case in study.manifest['cases']:
        key,fmt,tag = case['name'],case['format'],case['tag']
        args = ['-nostdin','-v','error','-threads','1','-filter_threads','1','-i',film,'-vf','scale='+case['size'],
                '-map','0:v:0','-frames:v','3','-c:v','rawvideo','-threads','1','-pix_fmt',fmt]
        raw = subprocess.check_output([stock,*args,'-f','rawvideo','-'])
        width,height = map(int,case['size'].split(':'))
        expected = packets(raw,tag,width,height)
        if len(expected)!=case['bytes']:
            raise ValueError(f'{key} has an unexpected original packet extent')
        golden = work/(key+'.golden')
        golden.write_bytes(expected)
        if tag!='auto':
            args += ['-tag:v',tag]
        args += ['-f','rawvideo','-']
        outputs = {arm:work/(key+'-'+arm+'.raw') for arm in actors}
        commands = {arm:[sys.executable,study.directory/'guest.py',outputs[arm],golden,exe.with_name('profile-ffmpeg'),*args]
                    for arm,exe in actors.items()}
        proof = {arm:[exe,*args] for arm,exe in actors.items()}
        result.append(Job(key,commands,partial(exact,expected),3,'encoded frame',qualification=proof,
                          inner_timer=lambda path:json.loads(path.read_text())))
    return result
