#!/usr/bin/env python3
"""Count qualified vector clients with explicit authored and dependency boundaries."""
import argparse
import json
from pathlib import Path
import re
import subprocess

import tiktoken
from evidence import validate, validate_core

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[3]


def git(*args):return subprocess.check_output(['git',*args],cwd=ROOT,text=True).strip()


def closure(path):
    seen=set();builtins=set()
    def visit(current):
        current=current.resolve()
        if current in seen:return
        seen.add(current)
        for module in re.findall(r'(?m)^import ([^\s#]+)\s*$',current.read_text()):
            if module=='storage':builtins.add(module);continue
            child=(current.parent/module).resolve()
            assert child.is_file(),('missing dependency',current,module)
            assert child.is_relative_to(ROOT)
            visit(child)
    visit(path)
    return seen,builtins


def main():
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--output',type=Path,required=True);args=parser.parse_args()
    assert tiktoken.__version__=='0.12.0'
    surface_record=ROOT/'docs/spec/results/surface-vector.json'
    core_record=ROOT/'docs/spec/results/surface-vector-core.json'
    surface=json.loads(surface_record.read_text());core=json.loads(core_record.read_text())
    validate(surface);validate_core(core)
    source_pins={name:record['runs']['clang']['source_state_start']['commit']
                 for name,record in [('surface',surface),('core_direct',core),('core_adapter',core)]}
    authored={'surface':{HERE/'program.vive',HERE/'library.vive'},
              'core_direct':{HERE/'core-direct.vive'},'core_adapter':{HERE/'core-adapter.vive',HERE/'library.vive'}}
    dependencies={};builtins={}
    for arm,files in authored.items():
        dependencies[arm]=set();builtins[arm]=set()
        for path in files:
            paths,profiles=closure(path);dependencies[arm]|=paths;builtins[arm]|=profiles
        for path in dependencies[arm]:
            prior=subprocess.check_output(['git','show',source_pins[arm]+':'+str(path.relative_to(ROOT))],cwd=ROOT)
            assert prior==path.read_bytes(),('changed since qualification',arm,path)
    paths=set().union(*dependencies.values())
    inputs=paths|{surface_record,core_record,HERE/'cases.json',HERE/'count.py',HERE/'evidence.py',HERE/'ACCOUNTING.md'}
    relative=sorted(str(path.relative_to(ROOT)) for path in inputs)
    subprocess.check_output(['git','ls-files','--error-unmatch','--',*relative],cwd=ROOT)
    assert subprocess.run(['git','diff','--quiet','HEAD','--',*relative],cwd=ROOT).returncode==0
    report=dict(status='counted-after-qualification',git_base=git('rev-parse','HEAD'),qualified_sources=source_pins,
        tokenizer_version=tiktoken.__version__,inputs=relative,builtin_profiles={k:sorted(v) for k,v in builtins.items()},
        authored_paths={k:sorted(str(p.relative_to(ROOT)) for p in v) for k,v in authored.items()},
        complete_paths={k:sorted(str(p.relative_to(ROOT)) for p in v) for k,v in dependencies.items()},counts={},
        held_out=False,minimum_gate_established=False,whole_agent_cost='unmeasured',binary_size='unmeasured')
    for encoding in ('cl100k_base','o200k_base'):
        tokenizer=tiktoken.get_encoding(encoding)
        per_file={str(path.relative_to(ROOT)):len(tokenizer.encode(path.read_text(),disallowed_special=())) for path in sorted(paths)}
        result={'files':per_file}
        for boundary,groups in [('authored',authored),('complete',dependencies)]:
            totals={arm:sum(per_file[str(p.relative_to(ROOT))] for p in members) for arm,members in groups.items()}
            best=min(('core_direct','core_adapter'),key=totals.get)
            result[boundary]={'tokens':totals,'strongest_core':best,'surface_core_ratio':totals['surface']/totals[best],
                              'core_surface_efficiency':totals[best]/totals['surface']}
        report['counts'][encoding]=result
    report['limitations']=['One visible value/allocation workload; no aggregate or whole-agent gate.',
        'Both boundaries retain task-specific adapters; complete closure counts whole imported files, including unused bodies.',
        'No generated Core authoring denominator; both Core arms independently qualified against the same oracle.',
        'Common observers, compiler implementation and teaching are outside source accounting; actual agent costs remain open.']
    args.output.parent.mkdir(parents=True,exist_ok=True);args.output.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report['counts'],indent=2))


if __name__=='__main__':main()
