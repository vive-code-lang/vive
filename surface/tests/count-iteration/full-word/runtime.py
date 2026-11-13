"""Execute finite full-word count histories and separate last-word latch probes."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
CORE = ROOT / 'core'
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('out', type=Path)
parser.add_argument('--head', required=True)
args = parser.parse_args()
OUT = args.out.resolve(); OUT.mkdir(parents=True, exist_ok=False)
TOOLS = {name: CORE / '.lake/build/bin' / name for name in ['vive', 'nativeC', 'declarations']}
TOOLS.update(lake=ROOT / '.local/spec-tools/lean-4.19.0-linux/bin/lake', cc=Path(shutil.which('cc')).resolve())


def require(value, message):
    if not value: raise ValueError(message)


def digest(path): return hashlib.sha256(path.read_bytes()).hexdigest()
def head(): return subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()


files = [*sorted((ROOT / 'surface/compiler').glob('*.py')), *sorted(p for p in HERE.iterdir() if p.is_file()), HERE.parent/'latch/Bounds.lean', ROOT/'surface/tests/export-groups/views/Reference.lean']
identities = {str(p.relative_to(ROOT)): digest(p) for p in files}
report = dict(status='running', head=args.head, inputs=identities,
              tools={name: dict(path=str(p), sha256=digest(p)) for name,p in TOOLS.items()},
              commands=[], reference=[], native=[], latch_reference=[], latch_native=[], cleanup=[],
              limits='25 original finite full-word count histories; seven Core latch probes separate, two requested routes. Captured prebuilt Core tools; '
                     'normal profile only, unchanged carriers/ABI; no new Core baseline, rollback, performance or native theorem.')


def save(): (OUT / 'report.json').write_text(json.dumps(report, indent=2) + '\n')


def guard():
    require(head() == args.head, 'HEAD changed')
    require(all(digest(ROOT / name) == value for name,value in identities.items()), 'compiler or input changed')
    require(all(digest(TOOLS[name]) == value['sha256'] for name,value in report['tools'].items()), 'captured tool changed')


def run(label, command, cwd=ROOT):
    guard(); result = subprocess.run(list(map(str, command)), cwd=cwd, text=True, capture_output=True, timeout=180)
    report['commands'].append(dict(label=label, argv=list(map(str, command)), cwd=str(cwd),
                                   returncode=result.returncode, stdout=result.stdout, stderr=result.stderr)); save()
    require(result.returncode == 0, label + ': ' + result.stderr[-3000:]); guard(); return result.stdout


def observer(rows, width):
    lines = ['#include "expected.h"', '#include <inttypes.h>', '#include <stdio.h>', 'int main(void) {']
    for row in rows:
        data = [165, *row['bytes'], 90]; scalars = ['UINT64_C('+str(v)+')' for v in row['inputs']]
        results = ['r'+str(i) for i in range(width)]
        actuals = ['data+1', str(len(row['bytes'])), *scalars, *['&'+v for v in results]]
        lines += ['{', 'uint8_t data['+str(len(data))+']={'+','.join(map(str,data))+'};',
                  *['uint64_t '+v+'=UINT64_C('+str(987654321+i)+');' for i,v in enumerate(results)],
                  'bool ok=vive_byte_values('+','.join(actuals)+');',
                  'printf("{\\"id\\":\\"'+row['id']+'\\",\\"ok\\":%s,\\"words\\":[",ok?"true":"false");']
        for i,v in enumerate(results): lines.append('if(ok) printf("'+(',' if i else '')+'%" PRIu64,'+v+');')
        lines.append('printf("],\\"raw_outputs\\":[");')
        for i,v in enumerate(results): lines.append('printf("'+(',' if i else '')+'%" PRIu64,'+v+');')
        lines.append('printf("],\\"bytes\\":[");')
        for i in range(len(row['bytes'])): lines.append('printf("'+(',' if i else '')+'%u",(unsigned)data['+str(i+1)+']);')
        lines += ['printf("],\\"canaries\\":%s}\\n",data[0]==165&&data['+str(len(data)-1)+']==90?"true":"false");', '}']
    return '\n'.join([*lines, 'return 0;', '}'])+'\n'


try:
    guard(); captured = OUT / 'captured'
    for name in identities:
        target = captured / name; target.parent.mkdir(parents=True, exist_ok=True); shutil.copy2(ROOT / name, target)
    report['working_diff'] = subprocess.check_output(['git', 'diff', '--', 'surface/compiler'], cwd=ROOT, text=True)
    fixture = captured / HERE.relative_to(ROOT)
    rows = json.loads((fixture / 'CASES.json').read_text())['normal']
    require(len(rows)==25,'frozen manual case inventory')
    sys.path.insert(0, str(ROOT))
    from surface.compiler.modules import load
    from surface.compiler.frontend import Emitter
    from surface.compiler.shared import emit_shared
    source = fixture / 'source.vive'
    checked = load(source)
    for label,command in [
        ('normal-check',[sys.executable,ROOT/'surface/vive','check',source]),
        ('normal-api',[sys.executable,ROOT/'surface/vive','api',source,'--entry','first']),
        ('normal-context',[sys.executable,ROOT/'surface/vive','edit','inspect',source,'--entry','capture']),
    ]:
        run(label,command)
    for route in ['inline', 'shared']:
        for entry in dict.fromkeys(row['entry'] for row in rows):
            cohort = [row for row in rows if row['entry'] == entry]
            width = 1
            label = route+'-'+entry; folder = OUT / label; folder.mkdir()
            api = checked.api(entry)
            text,mapping = Emitter(checked).program_export(entry) if route == 'inline' else emit_shared(checked, entry)
            program = folder / 'program.vive'
            run(label+'-normal-emit',[sys.executable,ROOT/'surface/vive','emit-core-export',source,
                '--entry',entry,'--calls',route,'--output',program])
            require(program.read_text()==text,'normal CLI/product mismatch')
            (folder/'api.json').write_text(json.dumps(api,indent=2)+'\n')
            (folder/'map.json').write_text(json.dumps(mapping,indent=2)+'\n')
            run(label+'-check',[TOOLS['vive'],'check',program])
            tape=folder/'inputs.json';tape.write_text(json.dumps([dict(mutable=True,**row) for row in cohort])+'\n')
            observed=json.loads(run(label+'-reference',[TOOLS['lake'],'env','lean','--run',fixture/'Reference.lean',
                program,'surface_export',tape],CORE))
            expected=[dict(id=row['id'],**row['expected'],bytes=row['final_bytes'],memory_count=1,
                allocations=0,owners_created=0,owners_released=[],elements_held=0) for row in cohort]
            require(observed==expected,label+' Reference mismatch '+repr(observed))
            report['reference'].extend(dict(route=route,**row) for row in observed);save()
            (folder/'generated.c').write_text(run(label+'-export',[TOOLS['nativeC'],'export',program,
                'surface_export','vive_byte_values']))
            formals=['uint8_t *','size_t',*['uint64_t']*len(cohort[0]['inputs']),'uint64_t *']
            (folder/'expected.h').write_text('#include <stdbool.h>\n#include <stdint.h>\n#include <stddef.h>\nbool vive_byte_values('
                +','.join(formals)+');\n')
            (folder/'observer.c').write_text(observer(cohort,width))
            for optimization in ['O0','O3']:
                binary=folder/('observe-'+optimization)
                run(label+'-'+optimization+'-compile',[TOOLS['cc'],'-'+optimization,'-std=c11','-Wall','-Wextra',
                    '-I',CORE/'runtime','-I',folder,'-include',folder/'expected.h',folder/'generated.c',folder/'observer.c','-o',binary])
                observed=[json.loads(line) for line in run(label+'-'+optimization,[binary]).splitlines()]
                expected=[dict(id=row['id'],ok=row['expected']['ok'],words=row['expected']['words'],
                    raw_outputs=row['expected']['words'] if row['expected']['ok'] else [987654321],
                    bytes=row['final_bytes'],canaries=True) for row in cohort]
                require(observed==expected,label+' native mismatch '+repr(observed))
                report['native'].extend(dict(route=route,optimization=optimization,**row) for row in observed)
                processes=subprocess.check_output(['ps','-eo','args'],text=True)
                require(not any(str(binary) in line for line in processes.splitlines()),'owned executable active')
                stat=binary.stat();binary.unlink()
                report['cleanup'].append(dict(path=str(binary),logical_bytes=stat.st_size,allocated_bytes=stat.st_blocks*512));save()
            print('passed '+label,flush=True)
    # This is an independent Core arithmetic probe, not Source iterations.
    latch=OUT/'latch';latch.mkdir()
    program=fixture/'latch.vive'
    run('latch-admit',[TOOLS['vive'],'check',program])
    proof=run('existing-latch-proof',[TOOLS['lake'],'env','lean',
        captured/'surface/tests/count-iteration/latch/Bounds.lean'],CORE)
    require(proof.count('does not depend on any axioms')==2,'existing proof axiom report')
    points=json.loads((fixture/'LATCH.json').read_text())['cases']
    tape=latch/'inputs.json';tape.write_text(json.dumps([
        dict(id=row['id'],kind='none',data=[],inputs=row['inputs']) for row in points])+'\n')
    observed=json.loads(run('latch-reference',[TOOLS['lake'],'env','lean','--run',
        captured/'surface/tests/export-groups/views/Reference.lean',program,'latch',tape],CORE))
    expected=[dict(id=row['id'],ok=True,words=[row['expected']],fault=None,byte_regions=[],
        allocations=0,owners_created=0,owners_released=[],elements_held=0) for row in points]
    require(observed==expected,'Core latch Reference mismatch')
    report['latch_reference']=observed;save()
    (latch/'generated.c').write_text(run('latch-export',[TOOLS['nativeC'],'export',program,'latch','vive_latch']))
    (latch/'expected.h').write_text('#include <stdbool.h>\n#include <stdint.h>\nbool vive_latch(uint64_t,uint64_t,uint64_t *);\n')
    lines=['#include "expected.h"','#include <inttypes.h>','#include <stdio.h>','int main(void){']
    for row in points:
        first,last=row['inputs']
        lines += ['{uint64_t value=UINT64_C(987654321);',
            'bool ok=vive_latch(UINT64_C('+str(first)+'),UINT64_C('+str(last)+'),&value);',
            'printf("{\\"id\\":\\"'+row['id']+'\\",\\"ok\\":%s,\\"word\\":%" PRIu64 "}\\n",ok?"true":"false",value);','}']
    (latch/'observer.c').write_text('\n'.join([*lines,'return 0;}'])+'\n')
    for optimization in ['O0','O3']:
        binary=latch/('observe-'+optimization)
        run('latch-'+optimization+'-compile',[TOOLS['cc'],'-'+optimization,'-std=c11','-Wall','-Wextra',
            '-I',CORE/'runtime','-I',latch,'-include',latch/'expected.h',latch/'generated.c',latch/'observer.c','-o',binary])
        observed=[json.loads(line) for line in run('latch-'+optimization,[binary]).splitlines()]
        require(observed==[dict(id=row['id'],ok=True,word=row['expected']) for row in points],
                'Core latch native mismatch')
        report['latch_native'].extend(dict(optimization=optimization,**row) for row in observed)
        processes=subprocess.check_output(['ps','-eo','args'],text=True)
        require(not any(str(binary) in line for line in processes.splitlines()),'owned latch executable active')
        stat=binary.stat();binary.unlink()
        report['cleanup'].append(dict(path=str(binary),logical_bytes=stat.st_size,allocated_bytes=stat.st_blocks*512));save()
    require(len(report['reference'])==50 and len(report['native'])==100 and len(report['cleanup'])==38
            and len(report['latch_reference'])==7 and len(report['latch_native'])==14,'complete separate cohorts')
    guard();report['status']='passed';save();print(json.dumps(dict(status='passed',Reference=50,native=100,latch_Reference=7,latch_native=14,retired_ELF=38)),flush=True)
except Exception as error:
    report.update(status='failed',error=str(error));save();raise
