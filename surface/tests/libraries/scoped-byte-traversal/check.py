"""Eight Source-owned serial byte traversal histories; callback counts unobserved."""
import argparse
import importlib.util
import json
import os
import re
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
CORE = ROOT / 'core'


def require(value, message):
    if not value: raise ValueError(message)


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec); spec.loader.exec_module(module)
    return module


def exact(value): return json.dumps(value, sort_keys=True, separators=(',', ':'))


def value_binding(header, symbol):
    text = header.read_text()
    prototype = re.search(r'struct\s+(\w+)\s+'+re.escape(symbol)+r'\s*\(([^;]*)\)\s*;', text)
    require(prototype is not None, 'actual value-root prototype missing')
    tag, arguments = prototype.groups(); args = [a.strip() for a in arguments.split(',')]
    require(len(args)==8 and re.fullmatch(r'uint8_t\s*\*\s*\w+',args[0]) and re.fullmatch(r'size_t\s+\w+',args[1]) and all(re.fullmatch(r'uint64_t\s+\w+',a) for a in args[2:]), 'actual mutable-root/six-word input ABI changed')
    body = re.search(r'struct\s+'+re.escape(tag)+r'\s*\{([^}]*)\}\s*;',text,re.S)
    require(body is not None and re.search(r'\bbool\s+ok\s*;',body[1]), 'actual value-root status missing')
    fields = re.findall(r'\buint64_t\s+(\w+)\s*;',body[1])
    require(fields==['out_v0','out_v1'], 'actual payload fields differ from two independent output positions')
    return dict(struct=tag,fields=fields,header=header.name)


def consumer(cases, symbol, binding, canaries):
    prefix,suffix = canaries['prefix'],canaries['suffix']; require(len(prefix)==len(suffix)==2,'canary contract changed')
    lines = ['#include <stdbool.h>','#include <stddef.h>','#include <stdint.h>','#include <stdio.h>','#include <string.h>',
             '#include "'+(binding['header'] if binding else 'pointer-contract.h')+'"','int main(void) { int failed=0;']
    for case in cases:
        before=case['bytes_before']; after=case['expected']['bytes_after']; n=len(before)
        data=prefix+before+suffix; args=['data+2',str(n),*['UINT64_C('+str(v)+')' for v in case['inputs']]]
        lines += ['{','uint8_t data[]={'+','.join(map(str,data))+'};', 'uint8_t want[]={'+','.join(map(str,after or [0]))+'};', 'uint64_t words[2]={987654321,987654322};']
        if binding:
            lines += ['struct '+binding['struct']+' result='+symbol+'('+','.join(args)+');','bool ok=result.ok;',*['words['+str(i)+']=result.'+field+';' for i,field in enumerate(binding['fields'])]]
        else:
            lines += ['bool ok='+symbol+'('+','.join([*args,'&words[0]','&words[1]'])+');']
        lines += ['bool intact=data[0]=='+str(prefix[0])+'&&data[1]=='+str(prefix[1])+'&&data['+str(n+2)+']=='+str(suffix[0])+'&&data['+str(n+3)+']=='+str(suffix[1])+';']
        fmt='{"id":'+json.dumps(case['id'])+',"ok":%s,"raw_words":[%llu,%llu],"bytes":['+','.join(['%u']*n)+'],"canaries":%s}\n'
        values=['ok?"true":"false"','(unsigned long long)words[0]','(unsigned long long)words[1]',*['(unsigned)data['+str(i+2)+']' for i in range(n)],'intact?"true":"false"']
        lines += ['printf('+json.dumps(fmt)+','+','.join(values)+');']
        expected=case['expected']; words=expected['value_root_words' if binding else 'pointer_words']
        lines += ['failed |= ok!='+str(int(expected['native_ok']))+'||words[0]!=UINT64_C('+str(words[0])+')||words[1]!=UINT64_C('+str(words[1])+')||!intact||memcmp(data+2,want,'+str(n)+');','}']
    return '\n'.join([*lines,'return failed;','}'])+'\n'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path); parser.add_argument('--revision', required=True)
    parser.add_argument('--lake', type=Path, required=True); parser.add_argument('--cc', default='cc')
    args = parser.parse_args(); out = args.output.resolve(); out.mkdir(parents=True, exist_ok=False)
    report = dict(status='running', commands=[], reference=[], pointer=[], value=[], faults=[], controls=[], products=[], retired=[], limits='Eight Source-owned serial traversal composition histories reuse existing mutable provider policy. Observed status/publication/bytes/native canaries only; callback counts/traces remain unobserved forecasts, Core generic visitor evidence separate. No new grammar, generic callback binding, parallel Plan, wider capabilities, native theorem or performance claim. Informed wrong-index fault uses a manual pre-execution table and unchanged normal oracle.')
    owned = []; exit_code = 1
    def git(*args): return subprocess.check_output(['git', *map(str, args)], cwd=ROOT, text=True).strip()
    def save(): (out / 'report.json').write_text(json.dumps(report, indent=2) + '\n')
    try:
        head = git('rev-parse', 'HEAD'); require(head == git('rev-parse', args.revision), 'HEAD differs from revision')
        cc = shutil.which(args.cc); require(cc and args.lake.is_absolute() and args.lake.is_file(), 'require cc and absolute Lake')
        helper_path = ROOT / 'surface/tests/resources/stack-four/check.py'; reference_path = ROOT / 'surface/tests/libraries/byte-stores/Reference.lean'
        pins = [('e3bf545e5', HERE / name) for name in ('source.vive', 'CASES.json')]
        pins += [('ea5b0d87a', helper_path), ('5266a965c', reference_path), ('58854777f', ROOT / 'surface/tests/libraries/mutable-bytes/provider.vive')]
        for revision, path in pins:
            require(path.read_bytes() == subprocess.check_output(['git', 'show', f'{revision}:{path.relative_to(ROOT)}'], cwd=ROOT), 'frozen input differs: ' + str(path))
        helper = load('traversal_guard', helper_path)
        identity, guarded, stat = helper.identity, helper.guarded_identity, helper.stat_identity
        packet = json.loads((HERE / 'CASES.json').read_text()); cases = packet['cases']; fault = packet['prospective_fault']
        require(len(cases)==8 and len(packet['static_controls'])==3 and packet['physical']['scalar_input_words']==6, 'frozen counts/arity changed')
        # Literal forecasts reasoned from logical=0 before any mutation execution.
        fault_table = [(True,[0,3],[10,20,31,41,51,60]), (True,[0,0],[]),
            (True,[1,7],[10,20,31,41]), (True,[0,3],[10,21,31,41,50]),
            (True,[0,3],[10,21,31,41,50]), (False,[],[10,21,30,40]),
            (True,[1,7],[10,20,30]), (True,[1,7],[255,20])]
        reader = out / 'Reference.lean'; reader.write_bytes(reference_path.read_bytes())
        tape = out / 'inputs.json'; tape.write_text(json.dumps([dict(id=c['id'], bytes=c['bytes_before'], inputs=c['inputs'], mutable=True) for c in cases])+'\n')
        roots, modules, sdk = helper.lean_project_closure(reader=reader, core=CORE)
        native_dependencies = helper.lean_native_dependencies(modules, core=CORE)
        paths = [ROOT / p for p in git('ls-files', 'surface/compiler', 'surface/tools').splitlines() if Path(p).suffix in ('.py', '.lean')]
        paths += [p for _, p in pins] + [HERE / 'check.py', CORE / 'lean-toolchain', ROOT / 'surface/vive']
        paths += [v['source'] for v in modules.values()] + list((CORE / 'runtime').glob('*.h')) + native_dependencies
        require(not git('status', '--porcelain', '--untracked-files=no', '--', 'core', *paths), 'guarded sources must be clean')
        inputs = {str(p): guarded(p) for p in sorted(set(paths))}; inputs[str(reader)] = guarded(reader); inputs[str(tape)] = guarded(tape)
        artifacts = {n: guarded(v['artifact']) for n, v in modules.items()}
        tools = {n: CORE / '.lake/build/bin' / n for n in ('surfaceCompiler', 'vive', 'nativeC', 'declarations')}
        tools.update(lake=args.lake, lean=args.lake.parent / 'lean', cc=Path(cc), python=Path(sys.executable).resolve())
        before = {n: dict(path=str(p), **guarded(p)) for n, p in tools.items()}; snapshot = None
        report.update(revision=head, core_tree=git('rev-parse', 'HEAD:core'), inputs=inputs, tools_before=before, packet=packet, fault_contract=dict(selector=fault, table=fault_table, classification='Informed manual pre-execution whole-cohort forecasts; unchanged original oracle'), callback_counts='UNOBSERVED', freezes=[dict(revision=r, path=str(p.relative_to(ROOT))) for r, p in pins], build_provenance='UNKNOWN prebuilt executable association; no receiver build/repair', lean_closure=dict(roots=roots, modules={n: dict(source=str(v['source']), imports=v['imports']) for n, v in modules.items()}, artifacts_before=artifacts, sdk_boundaries=sdk))
        def guard():
            require(git('rev-parse', 'HEAD') == head, 'HEAD changed')
            require(not git('status', '--porcelain', '--untracked-files=no', '--', 'core'), 'Core sources changed')
            require(all(stat(Path(n)) == v['stat'] for n, v in inputs.items()), 'input changed')
            require(all(stat(tools[n]) == v['stat'] for n, v in before.items()), 'tool changed')
            require(all(stat(modules[n]['artifact']) == v['stat'] for n, v in artifacts.items()), 'Lean artifact changed')
            if snapshot is not None: snapshot.check_bytes()
        env = dict(os.environ, LC_ALL='C', PATH=str(args.lake.parent) + os.pathsep + os.environ.get('PATH', ''))
        def run(label, argv, expected=0):
            guard(); result = subprocess.run(list(map(str, argv)), cwd=CORE, env=env, text=True, capture_output=True, timeout=600)
            report['commands'].append(dict(label=label, argv=list(map(str, argv)), exit=result.returncode, stdout=result.stdout, stderr=result.stderr)); save()
            require(result.returncode == expected, f'{label}: unexpected exit {result.returncode}'); guard()
            return result
        provider = ROOT / packet['provider']; options = ['--core-library', provider, '--core-query', 'compiled', '--lake', args.lake]
        snapshot = helper.decode(provider, json.loads(run('provider-before', [tools['declarations'], '--snapshot', provider]).stdout))
        report['provider'] = dict(entry=snapshot.entry, revision=snapshot.revision, sources=snapshot.sources, interface=snapshot.interface)
        for name, _ in snapshot.sources: inputs[name] = guarded(Path(name))
        source = HERE / 'source.vive'; original = source.read_text()
        run('source-admission', [ROOT / 'surface/vive', 'check', source, *options])
        api = json.loads(run('source-api', [ROOT / 'surface/vive', 'api', source, '--entry', 'run', *options]).stdout)
        expected_fn = dict(parameters=[p[:2] for p in packet['parameters']], result=packet['result'], access={'input':'edit'})
        require(api['profile']=='scalar-0-mutable-bytes' and api['module']=='scoped_byte_traversal' and api['functions']=={'run':expected_fn} and api['domains']=={'Code':[0,31], 'Count':[0,63], 'Index':[0,63], 'Flow':[0,2], 'Guard':[0,15], 'Word':[0,65535]}, 'mutable public API changed')
        report['api'] = api

        def observe_static(name, text, code, *, frozen_forecast=None):
            path = out / (name + '.vive')
            path.write_text(text)
            inputs[str(path)] = guarded(path)
            result = run('static-' + name, [ROOT / 'surface/vive', 'check', path, *options], 2)
            diagnostic = json.loads(result.stderr)['diagnostic']
            require(diagnostic['code'] == code and not result.stdout, name + ': static diagnostic differs')
            report['controls'].append(dict(id=name, expected_code=code, frozen_forecast=frozen_forecast,
                                           diagnostic=diagnostic, source=identity(path)))

        for actor in packet['static_controls']:
            text = original
            if 'old' in actor:
                require(original.count(actor['old']) == 1, 'static selector changed')
                text = original.replace(actor['old'], actor['new'], 1)
            text += actor.get('append', '')
            name, forecast = actor['id'], actor['expected_code_forecast']
            if name == 'callback-cannot-declare-two-edit-roots':
                # The declaration gains a formal while its existing call keeps four actuals.
                observe_static(name, text, 'S_ARITY', frozen_forecast=forecast)
                actuals = 'input[logical..logical+1],logical,stop,refuse'
                require(text.count(actuals) == 1, 'same-arity control selector changed')
                duplicate = text.replace(actuals, 'input[logical..logical+1],' + actuals, 1)
                observe_static('same-arity-overlapping-roots', duplicate, 'S_VIEW')
            else:
                observe_static(name, text, forecast, frozen_forecast=forecast)

        def wanted(informed=False):
            rows = []
            for i,c in enumerate(cases):
                ok,words,octets = fault_table[i] if informed else (c['expected']['native_ok'],c['expected']['words'],c['expected']['bytes_after'])
                rows.append(dict(id=c['id'],ok=ok,words=words,bytes=octets,fault=None,elements_held=c['expected']['reference_elements_held']))
            return rows
        def reference(label, core):
            observed = json.loads(run(label, [args.lake,'env','lean','--run',reader,core,'traversal_run',tape]).stdout)
            require(len(observed)==8, 'Reference omitted a case')
            return [{k:r[k] for k in ('id','ok','words','bytes','fault','elements_held')} for r in observed]
        def native(calls, form, core, directory, informed=False):
            symbol = 'vive_traversal_' + form
            run(directory.name+'-export', [tools['nativeC'],'export-many',core,directory,'traversal_run',symbol,*(['--value-root',symbol] if form=='value' else [])])
            binding = value_binding(directory/(symbol+'.h'),symbol) if form=='value' else None
            header = directory/'pointer-contract.h'
            if form=='pointer': header.write_text('#include <stdbool.h>\n#include <stddef.h>\n#include <stdint.h>\nbool '+symbol+'(uint8_t *,size_t,'+','.join(['uint64_t']*6+['uint64_t *']*2)+');\n')
            caller = directory/'consumer.c'; caller.write_text(consumer(cases,symbol,binding,packet['native_backing_canaries']))
            for path in directory.iterdir():
                if path.is_file(): inputs[str(path)] = guarded(path)
            report['products'].append(dict(calls=calls,form=form,informed_fault=informed,binding=binding,files={str(p.relative_to(out)):identity(p) for p in directory.iterdir() if p.is_file()}))
            observations = []
            for opt in (('2',) if informed else ('0','2')):
                binary = out/(directory.name+'-O'+opt+'.bin'); owned.append(binary)
                run(directory.name+'-cc-O'+opt,[tools['cc'],'-std=c11','-O'+opt,'-Werror=incompatible-pointer-types','-Werror=implicit-function-declaration','-I',CORE/'runtime','-I',directory,*(['-include',header] if form=='pointer' else []),directory/(symbol+'.c'),caller,'-o',binary])
                actual = [json.loads(line) for line in run(directory.name+'-consumer-O'+opt,[binary],1 if informed else 0).stdout.splitlines()]
                expected = [dict(id=r['id'],ok=r['ok'],raw_words=r['words'] if r['ok'] else packet['failure_publication']['pointer_words' if form=='pointer' else 'value_root_words'],bytes=r['bytes'],canaries=True) for r in wanted(informed)]
                require(actual==expected, 'native status/publication/bytes/canary oracle failed')
                observations.append(dict(calls=calls,opt=opt,rows=actual,binary=identity(binary)))
            return observations
        for calls in ('inline', 'shared'):
            directory = out / calls; directory.mkdir(); core = directory / 'source.vive'
            run(calls + '-emit', [ROOT / 'surface/vive', 'emit-core-export', source, '--entry', 'run', '--export-name', 'traversal_run', '--calls', calls, *options, '--output', core])
            run(calls + '-core', [tools['vive'], 'check', core]); inputs[str(core)] = guarded(core)
            core_api = json.loads(run(calls + '-core-api', [tools['declarations'], core]).stdout)
            observed = reference(calls + '-reference', core)
            require(observed == wanted(), 'Reference status/bytes/heap oracle failed'); report['reference'].extend(dict(calls=calls,observed=r) for r in observed)
            for form in ('pointer', 'value'):
                report[form].extend(native(calls, form, core, directory / (calls + '-' + form)))
            require(original.count(fault['old']) == 1, 'frozen Source fault selector changed')
            mutant_source = directory / 'wrong-route-source.vive'
            mutant_source.write_text(original.replace(fault['old'], fault['new'], 1))
            inputs[str(mutant_source)] = guarded(mutant_source)
            run(calls + '-fault-source-admission', [ROOT / 'surface/vive', 'check', mutant_source, *options])
            mutant_api = json.loads(run(calls + '-fault-source-api', [ROOT / 'surface/vive', 'api', mutant_source, '--entry', 'run', *options]).stdout)
            require(mutant_api == api, 'Source fault changed public API')
            mutant = directory / 'wrong-route-core.vive'
            run(calls + '-fault-emit', [ROOT / 'surface/vive', 'emit-core-export', mutant_source, '--entry', 'run', '--export-name', 'traversal_run', '--calls', calls, *options, '--output', mutant])
            inputs[str(mutant)] = guarded(mutant)
            run(calls + '-fault-admission', [tools['vive'], 'check', mutant])
            require(json.loads(run(calls + '-fault-api', [tools['declarations'], mutant]).stdout) == core_api, 'Core fault changed public API')
            actual = reference(calls + '-fault-reference', mutant)
            require(actual == wanted(True) and actual != wanted(), 'Reference fault differs from manual wrong-index table')
            report['faults'].append(dict(calls=calls,chronology='Informed wrong-index Source fault; manually forecast before target execution',reference=actual,source=identity(mutant_source),native=native(calls,'pointer',mutant,directory/(calls+'-fault'),True)))
        after = helper.decode(provider, json.loads(run('provider-after', [tools['declarations'], '--snapshot', provider]).stdout))
        require(after.revision == snapshot.revision and after.sources == snapshot.sources and after.interface == snapshot.interface, 'provider changed')
        guard(); report.update(inputs_after={n:identity(Path(n)) for n in inputs}, tools_after={n:identity(p) for n,p in tools.items()}, lean_artifacts_after={n:identity(v['artifact']) for n,v in modules.items()})
        require(all(report['inputs_after'][n]['sha256'] == v['sha256'] for n,v in inputs.items()), 'input bytes changed')
        require(all(report['tools_after'][n]['sha256'] == v['sha256'] for n,v in before.items()), 'tool bytes changed')
        require(all(report['lean_artifacts_after'][n]['sha256'] == v['sha256'] for n,v in artifacts.items()), 'Lean bytes changed')
        report.update(status='passed', counts=dict(new_traversal_composition_contexts=len(cases), reused_provider_policy=True, callback_counts_observed=False, reference=len(report['reference']), pointer=sum(len(g['rows']) for g in report['pointer']), value_root=sum(len(g['rows']) for g in report['value']), static_actors=len(report['controls']), informed_fault_reference=sum(len(g['reference']) for g in report['faults']), informed_fault_pointer=sum(len(n['rows']) for g in report['faults'] for n in g['native'])), command_exits={str(code):sum(c['exit']==code for c in report['commands']) for code in sorted({c['exit'] for c in report['commands']})}); exit_code = 0
    except Exception as error:
        report.update(status='failed', failure=str(error))
    finally:
        for path in owned:
            if not path.is_file(): continue
            with path.open('rb') as stream: elf = stream.read(4) == b'\x7fELF'
            if elf:
                row = dict(path=str(path), **identity(path)); path.unlink(); report['retired'].append(row)
        save(); (out / 'actual.exit').write_text(str(exit_code) + '\n')
    print('Eight serial byte traversal contexts (callback counts unobserved): ' + report['status']); return exit_code


if __name__ == '__main__':
    raise SystemExit(main())
