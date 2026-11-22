"""Execute Source byte sibling and shared-diamond module graphs against frozen answers."""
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
OUT = args.out.resolve(); OUT.mkdir(parents=True, exist_ok=False)
TOOLS = {name: CORE / '.lake/build/bin' / name for name in ['surfaceCompiler', 'vive', 'nativeC', 'declarations']}
pinned_lake = ROOT / '.local/spec-tools/lean-4.19.0-linux/bin/lake'
TOOLS.update(lake=pinned_lake if pinned_lake.exists() else Path(shutil.which('lake')).resolve(),
             cc=Path(shutil.which('cc')).resolve())


def require(value, message):
    if not value: raise ValueError(message)


def digest(path): return hashlib.sha256(path.read_bytes()).hexdigest()
def head(): return subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()


files = [*compiler_paths(ROOT), *sorted(p for p in HERE.rglob('*') if p.is_file()), ROOT/'surface/std/bytes.vive', ROOT/'surface/std/be.vive']
identities = {str(p.relative_to(ROOT)): digest(p) for p in files}
report = dict(status='running', head=args.head, inputs=identities,
              tools={name: dict(path=str(p), sha256=digest(p)) for name,p in TOOLS.items()},
              commands=[], reference=[], native=[], cleanup=[],
              limits='19 original manual sibling/diamond byte histories, two requested routes. Captured prebuilt Core tools; '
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
    report['working_diff'] = subprocess.check_output(['git', 'diff', '--', *compiler_paths(ROOT)], cwd=ROOT, text=True)
    fixture = captured / HERE.relative_to(ROOT)
    rows = json.loads((fixture / 'CASES.json').read_text())['normal']
    require(len(rows)==19,'frozen manual case inventory')
    from surface.tests.native import export, load
    vendor=json.loads((fixture/'VENDOR.json').read_text())
    superseded={}
    for name in vendor['files']:
        expected=subprocess.check_output(['git','show',vendor['revision']+':'+name],cwd=ROOT)
        if (ROOT/name).read_bytes()!=expected:
            # The adoption of provider-backed comparison changed the shared
            # bytes facade (BREAKING supply change). The historical replay
            # runs against the pinned frozen sources rather than the current
            # maintained file; current-provider qualification lives in the
            # bytes-comparison packet.
            superseded[name]=vendor['revision']
    report['vendor_superseded']=superseded
    for family in ['sibling','diamond']:
        project=OUT/'projects'/family;project.mkdir(parents=True)
        if family=='sibling':
            (project/'std').mkdir()
            for name in ['bytes','be']:
                pinned = [key for key in superseded if key.endswith('/'+name+'.vive')]
                if pinned:
                    (project/'std'/(name+'.vive')).write_text(
                        subprocess.check_output(['git','show',superseded[pinned[0]]+':surface/std/'+name+'.vive'],cwd=ROOT,text=True))
                else:
                    shutil.copy2(captured/'surface/std'/(name+'.vive'),project/'std'/(name+'.vive'))
            source=project/'sibling.vive';shutil.copy2(fixture/'sibling.vive',source)
        else:
            for path in (fixture/'diamond').glob('*.vive'):shutil.copy2(path,project/path.name)
            source=project/'source.vive'
        checked = load(source)
        for label,command in [
            ('normal-check',[sys.executable,ROOT/'surface/vive','check',source]),
            ('normal-api',[sys.executable,ROOT/'surface/vive','api',source,'--entry','paint_put' if family=='sibling' else 'twice']),
            ('normal-context',[sys.executable,ROOT/'surface/vive','edit','inspect',source,'--entry','paint_put' if family=='sibling' else 'twice']),
        ]:
            run(label,command)
        for route in ['inline', 'shared']:
            for entry in dict.fromkeys(row['entry'] for row in rows if row['family']==family):
                cohort = [row for row in rows if row['entry'] == entry and row['family']==family]
                width=cohort[0]['width'];mutable=cohort[0]['mutable']
                label = family+'-'+route+'-'+entry; folder = OUT / label; folder.mkdir()
                api = checked.api(entry)
                text,mapping = export(checked, entry) if route == 'inline' else export(checked, entry, calls="shared")
                program = folder / 'program.vive'
                run(label+'-normal-emit',[sys.executable,ROOT/'surface/vive','emit-core-export',source,
                    '--entry',entry,'--calls',route,'--output',program])
                require(program.read_text()==text,'normal CLI/product mismatch')
                (folder/'api.json').write_text(json.dumps(api,indent=2)+'\n')
                (folder/'map.json').write_text(json.dumps(mapping,indent=2)+'\n')
                run(label+'-check',[TOOLS['vive'],'check',program])
                tape=folder/'inputs.json';tape.write_text(json.dumps([row for row in cohort])+'\n')
                observed=json.loads(run(label+'-reference',[TOOLS['lake'],'env','lean','--run',fixture/'Reference.lean',
                    program,'surface_export',tape],CORE))
                expected=[dict(id=row['id'],**row['expected'],bytes=row['final_bytes'],memory_count=1,
                    allocations=0,owners_created=0,owners_released=[],elements_held=0) for row in cohort]
                require(observed==expected,label+' Reference mismatch '+repr(observed))
                report['reference'].extend(dict(route=route,**row) for row in observed);save()
                (folder/'generated.c').write_text(run(label+'-export',[TOOLS['nativeC'],'export',program,
                    'surface_export','vive_byte_values']))
                formals=['uint8_t *' if mutable else 'const uint8_t *','size_t',*['uint64_t']*len(cohort[0]['inputs']),*['uint64_t *']*width]
                (folder/'expected.h').write_text('#include <stdbool.h>\n#include <stdint.h>\n#include <stddef.h>\nbool vive_byte_values('
                    +','.join(formals)+');\n')
                (folder/'observer.c').write_text(observer(cohort,width))
                for optimization in ['O0','O3']:
                    binary=folder/('observe-'+optimization)
                    run(label+'-'+optimization+'-compile',[TOOLS['cc'],'-'+optimization,'-std=c11','-Wall','-Wextra',
                        '-I',CORE/'runtime','-I',folder,'-include',folder/'expected.h',folder/'generated.c',folder/'observer.c','-o',binary])
                    observed=[json.loads(line) for line in run(label+'-'+optimization,[binary]).splitlines()]
                    expected=[dict(id=row['id'],ok=row['expected']['ok'],words=row['expected']['words'],
                        raw_outputs=row['expected']['words'] if row['expected']['ok'] else [987654321+i for i in range(width)],
                        bytes=row['final_bytes'],canaries=True) for row in cohort]
                    require(observed==expected,label+' native mismatch '+repr(observed))
                    report['native'].extend(dict(route=route,optimization=optimization,**row) for row in observed)
                    processes=subprocess.check_output(['ps','-eo','args'],text=True)
                    require(not any(str(binary) in line for line in processes.splitlines()),'owned executable active')
                    stat=binary.stat();binary.unlink()
                    report['cleanup'].append(dict(path=str(binary),logical_bytes=stat.st_size,allocated_bytes=stat.st_blocks*512));save()
                print('passed '+label,flush=True)
    require(len(report['reference'])==38 and len(report['native'])==76 and len(report['cleanup'])==24,'complete frozen comparisons')
    guard();report['status']='passed';save();print(json.dumps(dict(status='passed',Reference=38,native=76,retired_ELF=24)),flush=True)
except Exception as error:
    report.update(status='failed',error=str(error));save();raise
