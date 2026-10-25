#!/usr/bin/env python3
"""Conservative identical-code-folding control on the unchanged pinned Rust CLI."""
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import time
from artifacts import inspect_elf

ROOT=Path(__file__).resolve().parents[1]
SOURCE=ROOT/'.research-cache/defradb-rust-baseline'
OUT=ROOT/'experiments/out/defra-baseline'


def main():
    baseline=json.loads((ROOT/'docs/vive/results/defra-baseline-rust.json').read_text())
    pin=baseline['commit']
    assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=SOURCE,text=True).strip()==pin
    assert not subprocess.check_output(['git','status','--porcelain','--untracked-files=no'],cwd=SOURCE,text=True).strip()
    original=ROOT/baseline['artifacts'][0]['path']
    assert hashlib.sha256(original.read_bytes()).hexdigest()==baseline['artifacts'][0]['elf']['sha256']
    destination=ROOT/'docs/vive/results/defra-linker-control.json'
    command=['cargo','+1.98.0','rustc','--release','--locked','-p','cli','--bin','defra','--','-C','link-arg=-Wl,--icf=safe']
    environment={'CARGO_BUILD_JOBS':'2','GIT_CONFIG_GLOBAL':'/dev/null','GIT_TERMINAL_PROMPT':'0'}
    env=os.environ.copy();env.update(environment)
    report=dict(scope='Same default CLI capability bundle; safe ICF linker control, not a language rewrite',commit=pin,status='building',
                command=command,environment=environment,baseline_sha256=hashlib.sha256(original.read_bytes()).hexdigest(),
                recorded_at=datetime.now(timezone.utc).isoformat())
    def save():destination.write_text(json.dumps(report,indent=2)+'\n')
    save();started=time.perf_counter();log=OUT/'logs/rust-icf-safe.log'
    print('Building same-capability safe-ICF control with upstream release profile.',flush=True)
    with log.open('w') as stream:
        result=subprocess.run(command,cwd=SOURCE,env=env,stdout=stream,stderr=subprocess.STDOUT)
    report['build_seconds']=time.perf_counter()-started
    report['log_sha256']=hashlib.sha256(log.read_bytes()).hexdigest()
    if result.returncode:
        report.update(status='build-failed',failure_tail=log.read_text(errors='replace').splitlines()[-25:]);save();raise SystemExit(result.returncode)
    output=OUT/'rust-cli-icf-safe';shutil.copy2(SOURCE/'target/release/defra',output)
    original_info=inspect_elf(original);info=inspect_elf(output)
    assert original_info['needed']==info['needed']
    assert original_info['exports']==info['exports']
    assert not info['executable_stack'] and not info['writable_executable_load'] and info['relro']
    smoke=subprocess.run([str(output),'--help'],capture_output=True,text=True)
    (OUT/'logs/rust-icf-help.log').write_text(smoke.stdout+smoke.stderr)
    assert smoke.returncode==0
    report.update(status='built-and-help-smoke-passed',artifact=str(output.relative_to(ROOT)),elf=info,
                  baseline_bytes=original_info['file_bytes'],bytes_saved=original_info['file_bytes']-info['file_bytes'],
                  baseline_executable_bytes=original_info['executable_section_bytes'],executable_bytes_saved=original_info['executable_section_bytes']-info['executable_section_bytes'],
                  smoke_command=[str(output),'--help'],smoke_exit_code=smoke.returncode,
                  tracked_source_edits=subprocess.check_output(['git','status','--porcelain','--untracked-files=no'],cwd=SOURCE,text=True).strip(),
                  limitations=['Full CLI integration/FFI suite has not executed against this control',
                               'No app throughput, startup or RSS measurement','This is available to Rust itself and cannot count as an intrinsic language advantage'])
    assert not report['tracked_source_edits'];save();print(json.dumps({key:report[key] for key in ['status','baseline_bytes','bytes_saved','executable_bytes_saved']},indent=2))


if __name__=='__main__':main()
