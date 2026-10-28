#!/usr/bin/env python3
"""Replay Core's independent scalar-73/allocation observer, optionally with Surface."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
CORE = ROOT/'core'
FIXTURE = HERE/'peer'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifacts', type=Path, required=True)
    parser.add_argument('--core-tools-built-from', required=True)
    parser.add_argument('--lake', type=Path, required=True)
    parser.add_argument('--surface', action='store_true')
    args = parser.parse_args()
    out = args.artifacts.resolve(); out.mkdir(parents=True, exist_ok=False)
    lake = args.lake.resolve()
    revision = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()
    tools = subprocess.check_output(['git', 'rev-parse', args.core_tools_built_from], cwd=ROOT, text=True).strip()
    subprocess.run(['git', 'diff', '--exit-code', tools, '--', 'core'], cwd=ROOT, check=True,
                   capture_output=True, text=True)
    report = dict(status='running', source_revision=revision, core_tools_built_from=tools,
        original_peer_tools='1548b8f5cce3add66d98e947f28b45600d8f798e',
        client='generated Surface plus explicit Result observer adapter' if args.surface else 'original peer hand-Core',
        working_changes=subprocess.check_output(['git', 'status', '--porcelain', '--',
            'surface/compiler', str(HERE.relative_to(ROOT))], cwd=ROOT, text=True).splitlines(),
        commands=[])
    def save():
        temp = out/'report.tmp'; temp.write_text(json.dumps(report, indent=2)+'\n')
        os.replace(temp, out/'report.json')
    def run(name, command, expected=0, diagnostic=None):
        command = list(map(str, command))
        proc = subprocess.run(command, cwd=CORE, capture_output=True, text=True, timeout=180)
        (out/(name+'.stdout')).write_text(proc.stdout)
        (out/(name+'.stderr')).write_text(proc.stderr)
        norm = lambda s: s.replace(str(out), '$RUNS').replace(str(lake), '$LAKE').replace(str(ROOT), '$VIVE_ROOT')
        receipt = dict(name=name, argv=[norm(x) for x in command], exit_code=proc.returncode,
                       stdout=norm(proc.stdout), stderr=norm(proc.stderr))
        if name.endswith('-export') and expected == 0:
            receipt['stdout_bytes'] = len(proc.stdout.encode())
            receipt['stdout'] = 'Generated C remains outside Git.'
        report['commands'].append(receipt); save()
        assert proc.returncode == expected, (name, proc.returncode, proc.stderr)
        assert diagnostic is None or diagnostic in proc.stderr, (name, proc.stderr)
        return proc.stdout
    save()
    try:
        source = (CORE/'bench/resource/owned-read/protocol.vive').read_text()
        body = source.split('proc close_ready in ', 1)[1].split('\nend', 1)[0]
        assert body.count('return ok') == 1 and source.count(body) == 1
        refusal = source.replace(body, body.replace('return ok', 'return err'), 1)
        driver = (FIXTURE/'provider-driver.vive.inc').read_text()
        binary = CORE/'.lake/build/bin'
        for name, provider in (('stock', source), ('refusal', refusal)):
            directory = out/name; directory.mkdir()
            path = directory/'protocol.vive'; path.write_text(provider)
            if args.surface:
                run(name+'-surface', [ROOT/'surface/vive', 'emit-core-unit', HERE/'candidate.vive',
                    '--entry', 'retire', '--core-library', path, '--core-query', 'compiled',
                    '--lake', lake, '--output', directory/'client.vive'])
                client = (directory/'client.vive').read_text()+'\n'+(FIXTURE/'adapter.vive.inc').read_text()
            else:
                client = (FIXTURE/'client.vive').read_text()
            (directory/'client.vive').write_text(client)
            path.write_text(provider+driver)
            shutil.copyfile(FIXTURE/'root.vive', directory/'root.vive')
            run(name+'-check', [binary/'vive', 'check', directory/'root.vive'])
            for generation in (0, 7, 2**64-1):
                observed = json.loads(run(name+'-reference-'+str(generation),
                    [binary/'nativeC', 'reference', directory/'root.vive', 'scripted_run', generation]))
                assert observed == ({'status': 'ok', 'result': 73} if name == 'stock'
                                    else {'status': 'err', 'result': None}), observed
            c = run(name+'-export', [binary/'nativeC', 'export', directory/'root.vive',
                'scripted_run', 'vive_scripted_'+name])
            (directory/'program.c').write_text(c)
        original_client = (out/'stock/client.vive').read_text()
        private_mint = original_client+'''
proc make_ready in slot:slice<word> gen:word ready?:Ready@slot ok = ready err =
  call fixture_ready slot gen ready -> yes no
yes: return ok
no: return err
end
'''
        calls = re.findall(r'call close_ready [^\n]+ -> (\w+) (\w+)', original_client)
        assert len(calls) == 1
        skipped = re.sub(r'call close_ready [^\n]+ -> \w+ \w+', 'jump '+calls[0][0], original_client)
        for name, protocol, client, diagnostic in (
            ('private-sink', source+driver.replace('call sink_gate', 'call surface_sink'), original_client, 'private to its module'),
            ('private-issuer', source+driver, private_mint, 'private to its module'),
            ('dropped-duty', source+driver, skipped, 'must be vacant')):
            directory = out/name; directory.mkdir()
            (directory/'protocol.vive').write_text(protocol)
            (directory/'client.vive').write_text(client)
            shutil.copyfile(FIXTURE/'root.vive', directory/'root.vive')
            run(name, [binary/'vive', 'check', directory/'root.vive'], 1, diagnostic)
        run('raw-trampoline-export', [binary/'nativeC', 'export', out/'stock/root.vive',
            'sink_gate', 'vive_external_sink'], 1, 'value entry needs')
        for compiler, extra in (('gcc', []), ('clang', ['-fsanitize=address,undefined', '-fno-sanitize-recover=all'])):
            cc = shutil.which(compiler); assert cc, compiler+' is required'
            run(compiler+'-version', [cc, '--version'])
            flags = ['-O2', '-std=c11', '-I', CORE/'runtime', *extra]
            objects = []
            for name in ('stock', 'refusal'):
                obj = out/name/(compiler+'.o')
                run(compiler+'-'+name, [cc, *flags, '-include', FIXTURE/'hooks.h',
                    '-c', out/name/'program.c', '-o', obj]); objects.append(obj)
            exe = out/(compiler+'-host')
            run(compiler+'-link', [cc, *flags, FIXTURE/'host.c', *objects, '-lm', '-o', exe])
            observed = run(compiler+'-physical', [exe])
            assert observed.strip() == '12 native calls, including six actual allocator refusals'
            assert not report['commands'][-1]['stderr']
        report.update(status='passed', reference_observations=6, native_observations=24,
            rejected_boundaries=['private-sink', 'private-issuer', 'dropped-duty', 'raw-trampoline-export'],
            limits='Scripted Ready terminal; allocator denial precedes minting. No OS operation, async cleanup or host owning ABI.')
        save(); print('PASS: 6 Reference, 24 native, four boundary refusals; '+report['client'])
    except Exception as error:
        report.update(status='failed', error=repr(error)); save(); raise


if __name__ == '__main__':
    main()
