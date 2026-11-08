"""Run the frozen N07 study on a dedicated worktree. Never execute a retained worker."""
import argparse
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
from time import perf_counter_ns

sys.path.insert(0, str(Path(__file__).resolve().parent))
from guard import Guard
from inputs import dedicated_checkout, git, placement, prepare, read_json, require, save_json


def image(repo, path):
    path = Path(path).resolve()
    return dict(path=str(path), bytes=path.stat().st_size,
                blob=git(repo, 'hash-object', '--no-filters', str(path)).decode().strip())


def environment(state, meter, revision):
    data = read_json(state/'inputs.json')
    repo = Path(data['checkout'])
    source = Path(__file__).resolve().parent
    revision = git(repo, 'rev-parse', '--verify', revision+'^{commit}').decode().strip()
    driver = {}
    for path in sorted(source.glob('*.py')):
        name = 'docs/research/qualification_guard/' + path.name
        require(git(repo,'show',revision+':'+name) == path.read_bytes(), 'different study source: '+name)
        driver[name] = git(repo,'rev-parse',revision+':'+name).decode().strip()
    raw_origins = git(repo,'config','--null','--show-origin','--name-only','--list').split(b'\0')
    config_files = sorted({x.decode() for x in raw_origins[:-1:2]})
    keys = ('core.untrackedCache', 'core.fsmonitor', 'core.excludesFile', 'core.attributesFile',
            'core.preloadIndex', 'core.preloadIndexBulk', 'core.ignoreCase', 'core.fileMode',
            'index.version', 'feature.manyFiles')
    config = {}
    for key in keys:
        p = subprocess.run(['/usr/bin/git','config','--show-origin','--get-all',key], cwd=repo, capture_output=True)
        require(p.returncode in (0,1), 'could not read Git config: '+key)
        config[key] = p.stdout.decode().splitlines()
    cpu = (subprocess.check_output(['sysctl','-n','machdep.cpu.brand_string']).decode().strip()
           if sys.platform == 'darwin' else next((v.split(':',1)[1].strip() for v in
           Path('/proc/cpuinfo').read_text().splitlines() if v.startswith('model name')), platform.machine()))
    return dict(host=platform.platform(), machine=platform.machine(), cpu=cpu, runtime=data['runtime'],
                python=sys.version, interpreter=image(repo,sys.executable), git=image(repo,'/usr/bin/git'),
                study_revision=revision, driver=driver, git_config_origins=config_files,
                git_version=git(repo,'--version').decode().strip(), git_config=config, meter=image(repo,meter),
                git_exec_path=git(repo,'--exec-path').decode().strip(),
                git_files_env={key:os.environ[key] for key in ('GIT_CONFIG_GLOBAL','GIT_CONFIG_SYSTEM',
                    'GIT_CONFIG_NOSYSTEM','GIT_INDEX_FILE','GIT_OBJECT_DIRECTORY','GIT_ALTERNATE_OBJECT_DIRECTORIES',
                    'XDG_CONFIG_HOME','GIT_NO_LAZY_FETCH') if key in os.environ},
                meter_flags=['-l'] if sys.platform=='darwin' else ['-f','%M'],
                git_admin=[data['git_dir'],data['git_common']], optional_files=len(data['receipts']),
                optional_bytes=sum(r['bytes'] for r in data['receipts']))


def observations(state, mode):
    g = Guard(state,mode)
    g.run(observe_files=True)
    directories = dict(namespace={n:list(tree or {}) for n,tree in g.c.namespace_before.items()},
                       installation=list(g.c.installation_before), case=list(g.c.case_before))
    return dict(reads=dict(g.read_calls), logical_bytes=dict(g.read_bytes), directories_and_nodes=directories,
                git=[x['argv'] for x in g.git_calls], python_logical=g.inputs['python_link'],
                interpreter=g.inputs['external']['interpreter'], report_writes=[str(g.c.out/n) for n in
                ('report.tmp','report.json')], git_admin=[g.inputs['git_dir'],g.inputs['git_common']],
                study_source=str(Path(__file__).resolve().parent), state_inputs=[str(state/n) for n in
                ('inputs.json','baseline-report.json')], setup_only=g.inputs['external_at_setup'],
                python_module_origins=sorted({p for m in list(sys.modules.values()) if m is not None
                for p in [getattr(m,'__file__',None)] if p and os.path.isabs(p)}),
                retained_snapshot_bytes=sum(len(v[1]) for v in g.snapshots.values()),
                limits='Program-domain file observations; runtime and Git may additionally open OS libraries, configuration and administrative files. No device-I/O inference.')


def worker(state, mode):
    g = Guard(state,mode)
    g.run()
    g.run()
    elapsed, commands = g.elapsed_ns, g.git_calls
    terminal = g.terminal()
    return dict(guard_ns=elapsed, git=commands, artifact_enrollment_ns=g.enrollment_ns, terminal_ns=terminal)


def measure(state, meter, revision):
    data = read_json(state/'inputs.json')
    dedicated_checkout(Path(data['checkout']))
    output = state/'measurement'
    output.mkdir()
    env = environment(state,meter,revision)
    save_json(output/'environment.json',env)
    flags = env['meter_flags']
    try:
        for inside in (False,True):
            placement(state,data,inside)
            for mode in ('full','snapshot'):
                save_json(output/f'observed-{int(inside)}-{mode}.json',observations(state,mode))
        with (output/'samples.jsonl').open('x') as stream:
            for block in range(24):
                for place_index, inside in enumerate((True,False) if block%2==0 else (False,True)):
                    placement(state,data,inside)
                    modes = ('full','snapshot') if (block//2+place_index)%2==0 else ('snapshot','full')
                    for mode in modes:
                        label=f'{block:02d}-{"inside" if inside else "outside"}-{mode}'
                        report=output/(label+'-time.txt')
                        argv=[str(meter),*flags,'-o',str(report), sys.executable,'-I','-S','-B',
                              str(Path(__file__).resolve()),'worker',str(state),mode]
                        start=perf_counter_ns()
                        proc=subprocess.run(argv,capture_output=True)
                        total=perf_counter_ns()-start
                        if proc.returncode or proc.stderr:
                            raise RuntimeError(f'{label}: {proc.returncode} {proc.stderr.decode()}')
                        native=report.read_text()
                        rss=(int(next(line.split()[0] for line in native.splitlines()
                             if 'maximum resident set size' in line)) if sys.platform=='darwin' else int(native.strip())*1024)
                        row=dict(block=block,inside=inside,mode=mode,peak_rss_bytes=rss,
                                 child_wall_ns=total,native_report=report.name,**json.loads(proc.stdout))
                        stream.write(json.dumps(row)+'\n')
                        stream.flush()
    finally:
        placement(state,data,False)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    commands=parser.add_subparsers(dest='action',required=True)
    p=commands.add_parser('prepare')
    for name in ('checkout','state','evidence','elf','receipts'):
        p.add_argument('--'+name,type=Path,required=True)
    p.add_argument('--runtime',choices=('producer','control'),required=True)
    for action in ('controls','measure','worker'):
        p=commands.add_parser(action)
        p.add_argument('state',type=Path)
        if action=='worker':p.add_argument('mode',choices=('full','snapshot'))
        if action=='measure':
            p.add_argument('--meter',type=Path,default=Path('/usr/bin/time'))
            p.add_argument('--revision',required=True,help='Git commit containing the measurement source')
    a=parser.parse_args()
    if a.action=='prepare':
        prepare(a.checkout,a.state,a.evidence,a.elf,a.receipts,a.runtime)
    elif a.action=='worker':
        print(json.dumps(worker(a.state.resolve(),a.mode)))
    elif a.action=='controls':
        from mutations import compare
        state=a.state.resolve()
        require(not (state/'controls.json').exists(),'retain existing control record')
        save_json(state/'controls.json',compare(state))
    else:
        require((a.state/'controls.json').is_file(),'run the frozen mutation comparison first')
        measure(a.state.resolve(),a.meter.resolve(),a.revision)


if __name__=='__main__':
    main()
