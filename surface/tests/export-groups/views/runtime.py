"""Normal readonly group CLI, admitted named roots and one-TU native consumers."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from surface.tests.compiler_sources import compiler_paths

CORE = ROOT / 'core'
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('out', type=Path)
parser.add_argument('--head', required=True)
args = parser.parse_args()
OUT = args.out.resolve()
OUT.mkdir(parents=True, exist_ok=False)
TOOLS = {name: CORE / '.lake/build/bin' / name for name in ('surfaceCompiler', 'vive','nativeC')}
TOOLS.update(lake=ROOT / '.local/spec-tools/lean-4.19.0-linux/bin/lake',
             cc=Path(shutil.which('cc')).resolve())
crc = ROOT / 'surface/tests/algorithms/crc32'
paths = [*HERE.glob('*'), *crc.joinpath('direct').glob('*'), crc/'CASES.json',
         *compiler_paths(ROOT), *(ROOT/'surface/tools').glob('*.py')]


def require(value, message):
    if not value: raise ValueError(message)


def digest(path): return hashlib.sha256(path.read_bytes()).hexdigest()


frozen = {str(path.relative_to(ROOT)):digest(path) for path in paths if path.is_file()}
report = dict(status='running',head=args.head,inputs=frozen,
    tools={name:dict(path=str(path),sha256=digest(path)) for name,path in TOOLS.items()},
    commands=[],reference=[],native=[],cleanup=[],
    limits='Manual readonly group cases and reused CRC histories. One-TU consumers, no assumed data sharing, '
           'Core source/ABI change, native theorem, performance or whole-agent gate.')


def save(): (OUT/'report.json').write_text(json.dumps(report,indent=2)+'\n')


def guard():
    head = subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip()
    require(head==args.head,'HEAD changed')
    require(all(digest(ROOT/name)==value for name,value in frozen.items()),'input/tooling source changed')
    require(all(digest(TOOLS[name])==value['sha256'] for name,value in report['tools'].items()),'tool changed')


def run(label, command, *, cwd=ROOT, expected=0):
    require(type(expected) is int,'expected exit must be an integer')
    guard()
    result = subprocess.run(list(map(str,command)),cwd=cwd,text=True,capture_output=True,timeout=180)
    report['commands'].append(dict(label=label,argv=list(map(str,command)),cwd=str(cwd),
        returncode=result.returncode,stdout=result.stdout,stderr=result.stderr))
    save()
    require(result.returncode==expected,label+': '+result.stderr[-2000:])
    guard()
    return result.stdout if expected==0 else result.stderr


def signature(kind, scalar_count, width, *, names=False):
    fields = ([] if kind=='none' else
        [('const uint8_t *' if kind=='bytes' else 'const uint64_t *')+(' data' if names else ''),
         'size_t'+(' count' if names else '')])
    fields += ['uint64_t'+(' a'+str(i) if names else '') for i in range(scalar_count)]
    fields += ['uint64_t *'+(' r'+str(i) if names else '') for i in range(width)]
    return ','.join(fields)


def observer(rows, width):
    lines=['#include "expected.h"','#include <inttypes.h>','#include <stdio.h>','int main(void) {']
    for row in rows:
        data=[165,*row['data'],90]
        storage='uint8_t' if row['kind']=='bytes' else 'uint64_t'
        values=','.join('UINT64_C('+str(v)+')' for v in data)
        actual=[] if row['kind']=='none' else ['data+1',str(len(row['data']))]
        actual += ['UINT64_C('+str(v)+')' for v in row['inputs']]+['&r'+str(i) for i in range(width)]
        lines += ['{',storage+' data['+str(len(data))+']={'+values+'};',
            *['uint64_t r'+str(i)+'=UINT64_C('+str(987654321-i)+');' for i in range(width)],
            'bool ok=vive_'+row['entry']+'('+','.join(actual)+');',
            'printf("{\\"id\\":\\"'+row['id']+'\\",\\"ok\\":%s,\\"words\\":[",ok?"true":"false");']
        for i in range(width):lines.append('if(ok) printf("'+(',' if i else '')+'%" PRIu64,r'+str(i)+');')
        lines.append('printf("],\\"raw_outputs\\":[");')
        for i in range(width):lines.append('printf("'+(',' if i else '')+'%" PRIu64,r'+str(i)+');')
        lines.append('printf("],\\"data\\":[");')
        for i in range(len(row['data'])):
            lines.append('printf("'+(',' if i else '')+'%" PRIu64,(uint64_t)data['+str(i+1)+']);')
        lines += ['printf("],\\"canaries\\":%s}\\n",data[0]==165&&data['+str(len(data)-1)+']==90?"true":"false");','}']
    return '\n'.join([*lines,'return 0;','}'])+'\n'


def execute(label, products, rows, width):
    manifest=json.loads((products/'manifest.json').read_text())
    require(manifest['core_admission']=='not-run','emission must not claim Core admission')
    module=products/manifest['core_module']
    run(label+'-admit',[TOOLS['vive'],'check',module])
    entries={item['entry']:item for item in manifest['entries']}
    for entry,item in entries.items():
        cohort=[row for row in rows if row['entry']==entry]
        tape=products/(entry+'-input.json');tape.write_text(json.dumps(cohort)+'\n')
        actual=json.loads(run(label+'-'+entry+'-reference',[TOOLS['lake'],'env','lean','--run',
            OUT/'Reference.lean',module,item['core_entry'],tape],cwd=CORE))
        expected=[dict(id=row['id'],ok=row['ok'],words=row['words'],fault=None,
            byte_regions=[row['data']] if row['kind']=='bytes' else [],allocations=0,
            owners_created=0,owners_released=[],elements_held=0) for row in cohort]
        require(actual==expected,label+' Reference mismatch: '+repr(actual))
        report['reference'].extend(dict(group=label,**row) for row in actual)
    command=[TOOLS['nativeC'],'export-local',module]
    wrappers=[];header=['#include <stdbool.h>','#include <stdint.h>','#include <stddef.h>']
    for entry,item in entries.items():
        row=next(row for row in rows if row['entry']==entry)
        command += [item['core_entry'],'vive_worker_'+entry]
        header.append('bool vive_'+entry+'('+signature(row['kind'],len(row['inputs']),width)+');')
        actual=[] if row['kind']=='none' else ['data','count']
        actual += ['a'+str(i) for i in range(len(row['inputs']))]+['r'+str(i) for i in range(width)]
        wrappers.append('bool vive_'+entry+'('+signature(row['kind'],len(row['inputs']),width,names=True)+')'
            '{return vive_worker_'+entry+'('+','.join(actual)+');}')
    (products/'expected.h').write_text('\n'.join(header)+'\n')
    (products/'combined.c').write_text(run(label+'-local-export',command)+'\n'+'\n'.join(wrappers)+'\n')
    (products/'observer.c').write_text(observer(rows,width))
    for optimization in ('O0','O3'):
        binary=products/('observe-'+optimization)
        run(label+'-'+optimization+'-compile',[TOOLS['cc'],'-'+optimization,'-std=c11','-Wall','-Wextra',
            '-I',CORE/'runtime','-I',products,'-include',products/'expected.h',
            products/'combined.c',products/'observer.c','-o',binary])
        actual=[json.loads(line) for line in run(label+'-'+optimization,[binary]).splitlines()]
        expected=[dict(id=row['id'],ok=row['ok'],words=row['words'],data=row['data'],canaries=True,
            raw_outputs=row['words'] if row['ok'] else [987654321-i for i in range(width)]) for row in rows]
        require(actual==expected,label+' native mismatch: '+repr(actual))
        report['native'].extend(dict(group=label,optimization=optimization,**row) for row in actual)
        processes=subprocess.check_output(['ps','-eo','args'],text=True)
        require(not any(str(binary) in line for line in processes.splitlines()),'owned binary active')
        stat=binary.stat();binary.unlink()
        report['cleanup'].append(dict(path=str(binary),logical_bytes=stat.st_size,allocated_bytes=stat.st_blocks*512))
        save()


try:
    guard()
    for name in frozen:
        target=OUT/'captured'/name;target.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(ROOT/name,target)
    shutil.copy2(HERE/'Reference.lean',OUT/'Reference.lean')
    fixture=OUT/'captured'/HERE.relative_to(ROOT)
    packet=json.loads((fixture/'CASES.json').read_text())
    cli=[sys.executable,ROOT/'surface/vive','emit-core-exports']
    for calls in ('inline','shared'):
        for kind,filename in [('bytes','bytes.vive'),('span','words.vive')]:
            for bundled in (False,True):
                label=kind+'-'+calls+('-bundle' if bundled else '-separate')
                products=OUT/label
                command=[*cli,fixture/filename,'--calls',calls,'--output-dir',products]
                for entry in packet['entries']:command += ['--entry',entry]
                if bundled:command += ['--bundle']
                run(label+'-emit',command)
                manifest=json.loads((products/'manifest.json').read_text())
                if bundled:
                    rows=[row for row in packet['normal'] if row['kind'] in (kind,'none')]
                    execute(label,products,rows,1)
                else:
                    for item in manifest['entries']:
                        run(label+'-'+item['entry']+'-admit',[TOOLS['vive'],'check',products/item['core']])
    corpus=json.loads((OUT/'captured/surface/tests/algorithms/crc32/CASES.json').read_text())
    crc_rows=[dict(id=row['id'],entry=row['entry'],kind='bytes',data=list(bytes.fromhex(row['hex'])),
        inputs=row['inputs'],ok=row['expected']['status']=='ok',words=row['expected_words'])
        for row in corpus['lawful_window_cases']]
    for calls in ('inline','shared'):
        label='crc-'+calls;products=OUT/label
        run(label+'-emit',[*cli,OUT/'captured/surface/tests/algorithms/crc32/direct/candidate.vive',
            '--entry','whole','--entry','window','--calls',calls,'--bundle','--output-dir',products])
        execute(label,products,crc_rows,2)
    require(len(report['reference'])==60 and len(report['native'])==120 and len(report['cleanup'])==12,
            'complete manual and reused group comparisons')
    guard();report['status']='passed';save()
    print(json.dumps(dict(status='passed',Reference=60,native=120,retired=12)))
except Exception as error:
    report.update(status='failed',error=str(error));save();raise
