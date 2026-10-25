#!/usr/bin/env python3
"""Link the candidate into an added test of the unchanged pinned document crate."""
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import time
from compiler import compile_source, emit

ROOT=Path(__file__).resolve().parents[1]
SOURCE=ROOT/'.research-cache/defradb-rust-baseline'
OUT=ROOT/'experiments/out/defra-counter-ffi'


def sha(path):return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def main():
    pin='53981f6b4b1b73bdcb5acfa793e49c1aeca01b14'
    assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=SOURCE,text=True).strip()==pin
    assert not subprocess.check_output(['git','status','--porcelain','--untracked-files=no'],cwd=SOURCE,text=True).strip()
    OUT.mkdir(parents=True,exist_ok=True)
    original=ROOT/'examples/defra/int64_counter.vive'
    prior=json.loads((ROOT/'docs/vive/results/defra-counter.json').read_text())
    assert sha(original)==prior['source_sha256']
    generated=OUT/'counter.c';generated.write_text(emit(compile_source(original.read_text()),['merge_int64_operand']))
    obj=OUT/'counter.o';archive=OUT/'libvive_counter.a'
    commands=[['clang','-std=gnu11','-c','-O3','-fPIC','-ffunction-sections','-fdata-sections','-fno-strict-aliasing','-funwind-tables','-fasynchronous-unwind-tables',str(generated),'-o',str(obj)],
              ['ar','rcsD',str(archive),str(obj)]]
    for command in commands:subprocess.run(command,check=True,capture_output=True)
    fixture=ROOT/'experiments/fixtures/defra_counter_ffi.rs'
    installed=SOURCE/'crates/document/tests/vive_counter_parity.rs';installed.parent.mkdir(parents=True,exist_ok=True)
    if installed.exists():assert sha(installed)==sha(fixture),'Existing harness differs'
    else:shutil.copy2(fixture,installed)
    command=['cargo','+1.98.0','rustc','--release','--locked','-p','document','--test','vive_counter_parity','--message-format=json','--','-L','native='+str(OUT)]
    commands.append(command)
    env=os.environ.copy();env.update(CARGO_BUILD_JOBS='2',GIT_CONFIG_GLOBAL='/dev/null',GIT_TERMINAL_PROMPT='0')
    report=dict(scope='Added native FFI parity fixture against unchanged pinned StoredDocument::apply, not a full database replacement',
                commit=pin,status='building',commands=commands,source_sha256=sha(original),generated_c_sha256=sha(generated),
                harness_sha256=sha(fixture),archive_sha256=sha(archive),archive_file_bytes=archive.stat().st_size,
                recorded_at=datetime.now(timezone.utc).isoformat())
    destination=ROOT/'docs/vive/results/defra-counter-ffi.json'
    def save():destination.write_text(json.dumps(report,indent=2)+'\n')
    save();print('Building added FFI parity target; existing build lock may be held by baseline compilation.',flush=True)
    started=time.perf_counter()
    with (OUT/'build.jsonl').open('w') as stream, (OUT/'build.stderr.log').open('w') as errors:
        child=subprocess.run(command,cwd=SOURCE,env=env,stdout=stream,stderr=errors)
    report['build_seconds']=time.perf_counter()-started
    if child.returncode:
        report.update(status='build-failed',error_tail=(OUT/'build.stderr.log').read_text(errors='replace').splitlines()[-25:]);save();raise SystemExit(child.returncode)
    executables=[]
    for line in (OUT/'build.jsonl').read_text().splitlines():
        item=json.loads(line)
        if item.get('reason')=='compiler-artifact' and item.get('target',{}).get('name')=='vive_counter_parity' and item.get('executable'):
            executables.append(item['executable'])
    assert len(executables)==1
    result=subprocess.run([executables[0],'--nocapture'],capture_output=True,text=True,cwd=SOURCE)
    (OUT/'test.log').write_text(result.stdout+result.stderr)
    report.update(status='passed' if result.returncode==0 else 'tests-failed',test_command=[executables[0],'--nocapture'],
                  test_output=result.stdout,test_exit_code=result.returncode,test_log_sha256=sha(OUT/'test.log'),
                  tracked_source_edits=subprocess.check_output(['git','status','--porcelain','--untracked-files=no'],cwd=SOURCE,text=True).strip(),
                  limitations=['The pinned implementation is the reference; it has not been replaced in shipping binaries',
                               'An added, separately hashed harness is untracked in the isolated checkout; tracked files and Cargo.lock remain unchanged',
                               'Only the scalar Int64 operand boundary and stored-document representation are compared; full FFI/header/integration parity is unrun'])
    assert not report['tracked_source_edits'];save()
    assert result.returncode==0,result.stdout+result.stderr
    print(result.stdout);print('REPORT '+str(destination.relative_to(ROOT)))


if __name__=='__main__':main()
