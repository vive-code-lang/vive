"""Check warm package cache invalidation for private EBML header inference.

Prepare only unless --execute is supplied. Nine existing package check commands;
no execution of Vive programs, native compilation or token/cost qualification.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import signal
import sqlite3
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
PACKET = '1b3946f3613427f4fde4b39c1674d8b891965850'


def require(value, message):
    if not value:
        raise ValueError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def versions(original):
    """Literal mutations of the frozen source, with no language parser."""
    calls = [
        (b'  call ebml_width byte maximum marker width -> success refused\n', b'  jump success\n', 1),
        (b'  call ebml_width byte maximum marker width -> observed refused\n', b'  jump observed\n', 1),
        (b'  call ebml_width byte maximum marker width -> observed observed\n', b'  jump observed\n', 2),
    ]
    no_calls = original
    for old, new, count in calls:
        require(no_calls.count(old) == count, 'frozen call anchor/count differs')
        no_calls = no_calls.replace(old, new)
    require(original.count(b'  call ebml_width ') == 4 and b'  call ebml_width ' not in no_calls,
            'all four physical calls must be removed')
    local = b'  locals marker:word width:word\n'
    require(original.count(local) == 3, 'three explicit observer-local declarations required')
    conflict = original.replace(local, b'  locals marker:bool width:word\n', 1)
    header = b'private fn ebml_width(byte, maximum, edit marker, edit width)\n'
    require(original.count(header) == 1, 'frozen private header differs')
    readonly = original.replace(header, header+b'  add(byte, byte, 1)\n', 1)
    result = dict(original=original, no_calls=no_calls, conflicting_local=conflict, readonly_body=readonly)
    headers = lambda source: [line for line in source.splitlines() if line.startswith((b'private fn ', b'proc '))]
    require(all(headers(source) == headers(original) for source in result.values()), 'authored headers changed')
    prefix = original.split(b'\nproc ebml_width_probe ', 1)[0]
    require(all(source.split(b'\nproc ebml_width_probe ', 1)[0] == prefix for source in (no_calls, conflict)),
            'inference-evidence mutations changed the helper')
    require(len(no_calls.splitlines()) == len(conflict.splitlines()) == len(original.splitlines()),
            'caller-only mutations must retain original line numbers')
    return result


def snapshot(cache):
    """Observe the maintained SQLite artifacts table without modifying it."""
    database = cache/'packages.sqlite'
    if not database.exists():
        return dict(exists=False)
    with sqlite3.connect(database.as_uri()+'?mode=ro', uri=True) as db:
        rows = db.execute('SELECT kind,COUNT(*),MIN(generation),MAX(generation),SUM(LENGTH(value)) '
                          'FROM artifacts GROUP BY kind ORDER BY kind').fetchall()
    return dict(exists=True, artifacts=[dict(kind=k, rows=n, generation_min=a,
        generation_max=z, value_bytes=size) for k,n,a,z,size in rows],
        files=[dict(name=p.name, bytes=p.stat().st_size) for p in sorted(cache.iterdir()) if p.is_file()])


def admission_steps():
    """The original nine-step caller/header/body invalidation sequence."""
    return [
        dict(id='cold', source='original', exit=0),
        dict(id='warm', source='original', exit=0, warm=True),
        dict(id='remove-all-caller-evidence', source='no_calls', exit=1,
             diagnostic=['S_INFERENCE','unresolved private type hole']),
        dict(id='restore-after-no-calls', source='original', exit=0),
        dict(id='conflicting-caller-local', source='conflicting_local', exit=1,
             diagnostic=['S_TYPE','incompatible contracts','word','bool']),
        dict(id='restore-after-conflict', source='original', exit=0),
        dict(id='readonly-helper-body-write', source='readonly_body', exit=1,
             diagnostic=["logical input 'byte' requires edit"]),
        dict(id='restore-after-body-write', source='original', exit=0),
        dict(id='final-warm', source='original', exit=0, warm=True),
    ]


def main(*, here=HERE, packet=PACKET, make_versions=versions,
         make_steps=admission_steps, extra_inputs=(), extra_frozen=()):
    HERE, PACKET = Path(here).resolve(), packet
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--revision', required=True)
    parser.add_argument('--tools-source', required=True)
    parser.add_argument('--package-core', type=Path, required=True)
    parser.add_argument('--execute', action='store_true')
    args = parser.parse_args()
    require(args.output.is_absolute(), 'absolute fresh output required')
    out = args.output.resolve()
    require(out != Path('/tmp') and out.is_relative_to(Path('/tmp')), 'new /tmp child required')
    out.mkdir(parents=True, exist_ok=False)
    report = dict(status='preparing', commands=[], retired=[])
    code = 1
    cache = out/'package-cache'

    def save():
        (out/'report.json').write_text(json.dumps(report, indent=2)+'\n')

    def git(*argv):
        return subprocess.check_output(['git', *map(str, argv)], cwd=ROOT)

    try:
        require(all(re.fullmatch('[0-9a-fA-F]{40}',v) for v in (args.revision,args.tools_source)),
                'full source and declared tool commits required')
        revision = git('rev-parse','HEAD').decode().strip()
        require(revision == args.revision.lower(), 'HEAD differs')
        require(git('cat-file','-t',args.tools_source).strip() == b'commit', 'available tools-source commit required')
        require(args.package_core.is_absolute() and args.package_core.is_file() and os.access(args.package_core,os.X_OK),
                'absolute executable prebuilt packageCore required')
        inputs = [Path(__file__).resolve(), HERE/'type-holes.vive', HERE/'vive.toml', HERE/'ORIGINS.json',
                  ROOT/'vive',*extra_inputs,*[HERE/name for name in extra_frozen],
                  *sorted((ROOT/'core/tools/packages').glob('*.py'))]
        blobs = {}
        for path in inputs:
            relative = path.relative_to(ROOT).as_posix()
            require(path.read_bytes() == git('show',revision+':'+relative), 'input differs from Git: '+relative)
            blobs[relative] = git('rev-parse',revision+':'+relative).decode().strip()
        for name in dict.fromkeys(('type-holes.vive','vive.toml','ORIGINS.json',*extra_frozen)):
            relative = (HERE/name).relative_to(ROOT).as_posix()
            require((HERE/name).read_bytes() == git('show',PACKET+':'+relative), 'frozen packet changed: '+name)
        source_versions = make_versions((HERE/'type-holes.vive').read_bytes())
        retained = out/'inputs';retained.mkdir()
        for name, data in source_versions.items():
            (retained/(name+'.vive')).write_bytes(data)
        package = out/'package';package.mkdir()
        source = package/'candidate.vive'
        source.write_bytes(source_versions['original'])
        manifest = (HERE/'vive.toml').read_text()
        require(manifest.count('"explicit.vive"') == 1, 'frozen manifest selection differs')
        manifest_path = package/'vive.toml'
        manifest_path.write_text(manifest.replace('"explicit.vive"','"candidate.vive"',1))
        command = list(map(str,[ROOT/'vive','package','check',package,'--cache',cache]))
        steps = make_steps()
        counts = dict(commands=len(steps),accepted=sum(s["exit"]==0 for s in steps),
                      semantic_refusals=sum(s["exit"]!=0 for s in steps))
        frozen = inputs+[manifest_path,*sorted(retained.glob('*.vive'))]
        hashes = {str(path):digest(path) for path in frozen}
        tools = [args.package_core, Path(sys.executable).resolve()]
        stats = {str(path):(path.stat().st_size,path.stat().st_mtime_ns) for path in tools}
        plan = dict(revision=revision,tools_source_declared=args.tools_source,packet_revision=PACKET,
            argv=command,steps=steps,expected=counts,
            versions={name:dict(path=str(retained/(name+'.vive')),sha256=hashlib.sha256(data).hexdigest(),
                bytes=len(data)) for name,data in source_versions.items()},
            scope='Warm typed-package source/header context invalidation only. No program/native execution, token benefit, timing comparison or broader inference claim.',
            cache='One fresh owned cache reused for every step; actual CLI stats and read-only SQLite summaries retained.')
        (out/'plan.json').write_text(json.dumps(plan,indent=2)+'\n')
        report.update(status='prepared',revision=revision,input_blobs=blobs,input_hashes=hashes,
            tools={str(path):dict(sha256=digest(path),size=stats[str(path)][0],mtime_ns=stats[str(path)][1]) for path in tools},
            tools_source_declared=args.tools_source,scope=plan['scope'],cache_before=snapshot(cache))
        save()

        def guard(expected_source):
            require(git('rev-parse','HEAD').decode().strip() == revision, 'HEAD changed')
            require(all((path.stat().st_size,path.stat().st_mtime_ns) == stats[str(path)] for path in tools), 'tool changed')
            require(all(digest(Path(path)) == value for path,value in hashes.items()), 'frozen input changed')
            require(source.read_bytes() == expected_source, 'staged source differs from frozen step')

        if args.execute:
            report['status'] = 'running'
            env = dict(os.environ,VIVE_PACKAGE_CORE=str(args.package_core),PYTHONDONTWRITEBYTECODE='1')
            staged_expected = source_versions['original']
            for step in steps:
                guard(staged_expected)
                data = source_versions[step['source']]
                # Preserve genuine unchanged-file warm checks rather than touching mtimes.
                if staged_expected != data:
                    source.write_bytes(data)
                staged_expected = data
                guard(data)
                record = dict(id=step['id'],argv=command,expected_exit=step['exit'],
                    expected_diagnostic=step.get('diagnostic',[]),source=step['source'],
                    source_sha256=digest(source),cache_before=snapshot(cache))
                started = time.monotonic()
                with subprocess.Popen(command,cwd=ROOT,env=env,text=True,stdout=subprocess.PIPE,
                        stderr=subprocess.PIPE,start_new_session=True) as child:
                    try:
                        stdout,stderr = child.communicate(timeout=600)
                    except (subprocess.TimeoutExpired,KeyboardInterrupt) as error:
                        try:os.killpg(child.pid,signal.SIGKILL)
                        except ProcessLookupError:pass
                        stdout,stderr = child.communicate()
                        record.update(interrupted=isinstance(error,KeyboardInterrupt),timed_out=isinstance(error,subprocess.TimeoutExpired))
                    record.update(exit=child.returncode,stdout=stdout,stderr=stderr,seconds=time.monotonic()-started)
                (out/(step['id']+'.stdout')).write_text(stdout)
                (out/(step['id']+'.stderr')).write_text(stderr)
                report['commands'].append(record);save()
                record['cache_after'] = snapshot(cache)
                save()
                guard(data)
                if record.get('interrupted'):
                    raise KeyboardInterrupt
                require(not record.get('timed_out') and not record.get('interrupted'), step['id']+': interrupted or timed out')
                require(record['exit'] == step['exit'], step['id']+': unexpected actual exit '+str(record['exit']))
                require(all(text in stdout+'\n'+stderr for text in step.get('diagnostic',[])), step['id']+': semantic diagnostic differs')
                if step['exit'] == 0:
                    record['package_stats'] = json.loads(stdout);save()
                    actual = record['package_stats']
                    require(actual.get('objects') == [] and actual.get('optimized') == [] and actual.get('linked') is False,
                            step['id']+': check unexpectedly produced native work')
                    if step.get('warm'):
                        require(all(actual.get(key) == [] for key in ('checked','admitted_packages','refreshed_packages')),
                                step['id']+': unchanged warm cache did not reuse admission')
            guard(source_versions['original'])
            require(len(report['commands'])==counts['commands'],'incomplete cache sequence')
            report.update(status='passed',counts=counts)
            files_owned = [path for path in cache.rglob('*') if path.is_file()]
            report['retired'].append(dict(path=str(cache),bytes=sum(p.stat().st_size for p in files_owned),
                allocated=sum(p.stat().st_blocks*512 for p in files_owned),kind='owned package cache after final consumer'))
            require(cache.parent == out and not cache.is_symlink(), 'cache ownership differs')
            shutil.rmtree(cache)
        code = 0
    except KeyboardInterrupt:
        report.update(status='interrupted',failure='KeyboardInterrupt');code = 130
    except Exception as error:
        report.update(status='failed',failure=str(error))
    if report['status'] not in ('prepared','passed') and cache.exists():
        report['retained_cache'] = str(cache)
    save();(out/'actual.exit').write_text(str(code)+'\n')
    print(json.dumps({key:report.get(key) for key in ('status','failure','counts')}))
    return code


if __name__ == '__main__':
    raise SystemExit(main())
