#!/usr/bin/env python3
"""Check the pinned Lean model and audit transitive theorem axioms."""
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

ROOT=Path(__file__).resolve().parents[1]
PROJECT=ROOT/'proofs/lean'


def main():
    env=os.environ.copy()
    cached=ROOT/'.research-cache/lean/bin-path'
    if cached.exists():env['PATH']=cached.read_text().strip()+os.pathsep+env.get('PATH','')
    lake=shutil.which('lake',path=env.get('PATH'))
    lean=shutil.which('lean',path=env.get('PATH'))
    if not lake or not lean:raise SystemExit('Lean is unavailable. Install the pinned lean-toolchain with elan, then run make proof. No proof was checked.')
    version=subprocess.check_output([lean,'--version'],cwd=PROJECT,env=env,text=True).strip()
    pinned=(PROJECT/'lean-toolchain').read_text().strip().split(':v')[-1]
    if not re.search(r'\b'+re.escape(pinned)+r'\b',version):raise SystemExit('Lean version does not match lean-toolchain')
    subprocess.run([lake,'build'],cwd=PROJECT,env=env,check=True)
    result=subprocess.run([lake,'env','lean','AxiomAudit.lean'],cwd=PROJECT,env=env,text=True,capture_output=True,check=True)
    audit=result.stdout
    allowed={'propext','Classical.choice','Quot.sound'}
    used=set()
    for group in re.findall(r'depends on axioms:\s*\[([^]]*)\]',audit):
        used.update(name.strip() for name in group.split(',') if name.strip())
    if used-allowed:raise SystemExit('Unexpected transitive axioms: '+str(sorted(used-allowed)))
    declarations=re.findall(r"'ViveProofs\.([^']+)'",audit)
    if len(declarations)!=13:raise SystemExit('Axiom report did not contain every required theorem: '+audit)
    forbidden=re.compile(r'\b(?:sorry|admit|axiom|native_decide|unsafe)\b')
    for source in [PROJECT/'ViveProofs.lean',*(PROJECT/'ViveProofs').glob('*.lean')]:
        if forbidden.search(source.read_text()):raise SystemExit('Unsupported proof shortcut in '+str(source.relative_to(ROOT)))
    sources=[str(path.relative_to(ROOT)) for path in sorted(PROJECT.rglob('*.lean')) if '.lake' not in path.parts]
    git_base=subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip()
    report=dict(status='kernel-checked',toolchain=version,theorems=declarations,transitive_axioms=sorted(used),axiom_audit=audit,git_base=git_base,source_paths=sources,
                scope='Mathematical domain checks and uniform finite binary-TM simulation by an idealized two-stack while core',
                not_proved=['Current Python frontend accepts this core','Current fixed-width frontend is Turing complete','Parser, inference, C/Clang or Wasm compiler correctness','Full language type/resource/effect soundness'])
    (ROOT/'docs/vive/results/lean-core.json').write_text(json.dumps(report,indent=2)+'\n')
    print(audit)
    print('Lean model checked; implementation bridge and whole-language proofs remain open.')


if __name__=='__main__':main()
