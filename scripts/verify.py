#!/usr/bin/env python3
"""Independent structural and arithmetic checks; no network or model calls."""
import json
import os
import re
import resource
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'experiments'))
from compiler import compile_source, build, Diagnostic
from resources import check as resource_check, fixtures


def main():
    docs = ROOT / 'docs/vive'
    inventory = json.loads((docs / 'data/inventory.json').read_text())['entries']
    coverage = json.loads((docs / 'data/coverage.json').read_text())
    findings = json.loads((docs / 'data/findings.json').read_text())
    matrix = json.loads((docs / 'data/design-coverage.json').read_text())
    requirements = json.loads((docs / 'data/requirements.json').read_text())
    assert [r['number'] for r in inventory] == list(range(1,101))
    assert [(r['number'],r['name']) for r in inventory] == [(r['number'],r['name']) for r in coverage]
    assert len(list((docs / 'languages').glob('*.md'))) == 100
    ids = {f['id'] for f in findings}; reqs = {r['id'] for r in requirements}
    assert len(ids) == 91 and len(matrix) == 91
    assert ids == {row['finding'] for row in matrix}
    for row in matrix: assert row['requirement'] in reqs
    for req in requirements:
        assert set(req['findings']) <= ids
        assert set(req['dependencies']) <= reqs
    for row in coverage:
        assert (docs / row['dossier']).exists()
        assert row['positive'] in ids and row['negative'] in ids
        assert set(row.get('findings', [])) <= ids
    for finding in findings:
        assert set(finding['related']) <= ids
        assert all(1 <= n <= 100 for n in finding['contributors'])
    assert len(list(docs.glob('MASTER_*.md'))) == 2
    # Verify all local Markdown references, including result downloads.
    for source in docs.rglob('*.md'):
        for link in re.findall(r'\]\(([^)]+)\)', source.read_text()):
            if re.match(r'^[a-zA-Z]+:', link) or link.startswith('#'): continue
            target = (source.parent / link.split('#')[0]).resolve()
            assert target.exists(), (source, link)
    compiler_cases = [
        ('pub fn kernel(n:i64)->i64{return true;}', 'E0102'),
        ('pub fn kernel(n:i64)->i64{return missing;}', 'E0101'),
        ('pub fn kernel(n:i64)->i64{let x=1;x=2;return x;}', 'E0103'),
        ('pub fn kernel(n:i64)->i64{let x=1;let x=2;return x;}', 'E0104'),
        ('pub fn kernel(n:i64)->i64{if n>0{return 1;}}', 'E0105'),
        ('pub fn kernel(n:i64)->i64{return kernel();}', 'E0106'),
        ('pub fn kernel(n:i64)->i64{return 9223372036854775808;}', 'E0107'),
        ('pub fn kernel(n:i64)->i64{return 1;return 2;}', 'E0108'),
        ('pub fn kernel(n:i64)->i64{return @;}', 'E0001'),
        ('pub fn kernel(n:i64)->i64{while n{return 1;}return 0;}', 'E0102'),
        ('pub fn kernel(n:i64)->i64{if true{let inner=1;}return inner;}', 'E0101'),
        ('pub fn kernel(n:i64,n:i64)->i64{return n;}', 'E0104'),
    ]
    for source, expected in compiler_cases:
        try: compile_source(source)
        except Diagnostic as error: assert error.code == expected, (expected,error.code)
        else: raise AssertionError((expected,source))
    for name, program, expected in fixtures():
        result = resource_check(program); codes={d['code'] for d in result['diagnostics']}
        assert not codes if expected is None else expected in codes, (name,result)
    cases = [
        ('overflow-add', 'return 9223372036854775807 + 1;'),
        ('overflow-multiply', 'return 9223372036854775807 * 2;'),
        ('divide-zero', 'return n / 0;'),
        ('signed-min-div', 'return (-9223372036854775807 - 1) / -1;'),
    ]
    successful = []
    out = ROOT / 'experiments/out/verification';out.mkdir(parents=True,exist_ok=True)
    for profile in ('dev','size','speed'):
        for name, body in cases:
            file=out/(name+'.vive');file.write_text('pub fn kernel(n:i64)->i64 {'+body+'}')
            def no_core(): resource.setrlimit(resource.RLIMIT_CORE,(0,0))
            result=subprocess.run([str(ROOT/'vive'),'numeric','run',str(file),'--input','1','--profile',profile],capture_output=True,text=True,timeout=10,preexec_fn=no_core)
            assert result.returncode < 0, (profile,name,result.returncode,result.stderr)
            successful.append(profile+':'+name)
            artifact=out/(name+'-'+profile+'.wasm')
            build(file,'wasm',profile,artifact)
            js="const fs=require('fs');WebAssembly.instantiate(fs.readFileSync(process.argv[1])).then(({instance})=>{try{instance.exports.bl_fn_kernel(1n);process.exitCode=1;}catch(e){if(!(e instanceof WebAssembly.RuntimeError))throw e;}});"
            subprocess.run(['node','-e',js,str(artifact)],check=True,capture_output=True,timeout=10)
            successful.append('wasm-'+profile+':'+name)
        # The pipe supplies one snapshot for entry validation and native compilation.
        result = subprocess.check_output(
            [str(ROOT/'vive'), 'numeric', 'run', '/dev/stdin', '--profile', profile],
            input='pub fn kernel(n:i64)->i64 {if false && n/0==0 {return 9;}return 7;}', text=True)
        assert json.loads(result)['result']==7
        successful.append(profile+':short-circuit')
        ordered=out/'left-to-right.vive';ordered.write_text('fn fail()->i64{return 1/0;} fn spin()->i64{while true {} return 0;} pub fn kernel(n:i64)->i64{return fail()+spin();}')
        result=subprocess.run([str(ROOT/'vive'),'numeric','run',str(ordered),'--profile',profile],capture_output=True,text=True,timeout=5,preexec_fn=no_core)
        assert result.returncode<0, ('evaluation order',profile,result.returncode)
        successful.append(profile+':left-to-right')
    report=dict(inventory=100,dossiers=100,pros=47,cons=44,requirements=24,matrix=91,
                compiler_negative_cases=len(compiler_cases),resource_ir_fixtures=len(fixtures()),arithmetic_checks=successful,
                scope='Research integrity and arithmetic subset; full proposed semantics unimplemented')
    (docs/'results/verification.json').write_text(json.dumps(report,indent=2)+'\n')
    from verify_domains import main as verify_numeric_domains
    domain_report=verify_numeric_domains()
    print(json.dumps(dict(report,domain_frontend=dict(native_valid_checks=domain_report['native_valid_checks'],native_sampled_traps=domain_report['native_sampled_traps'],wasm_all_case_checks=domain_report['wasm_all_case_checks'])),indent=2))


if __name__ == '__main__': main()
