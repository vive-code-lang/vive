#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Measure the published proof claims and the combined certificate on a Git source tree."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from fnmatch import fnmatchcase
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tarfile
from tempfile import TemporaryDirectory

import census_inputs as inputs
import census_providers as providers
import census_report as report

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT))
from benchmarks.build import lake_for
from benchmarks.inputs import PINS


def build(compiler, work, source, needs_pack, discover=False):
    """Compile the probe against this checkout's actual reader implementation."""
    work.mkdir()
    lib = compiler / 'proofs/lean'
    lake = lake_for(lib, os.getenv('LAKE'))
    if os.path.dirname(lake):
        lake = str(Path(lake).absolute())
        os.environ['PATH'] += os.pathsep + str(Path(lake).parent)
    version = subprocess.check_output([lake, 'env', 'lean', '--version'], cwd=lib, text=True).strip()
    if needs_pack:
        subprocess.run([lake, 'build', 'packageCore'], cwd=compiler / 'core', check=True, stdout=sys.stderr)
    (work / 'lakefile.toml').write_text(f"""name = "viveCensus"
[[require]]
name = "viveProofs"
path = {json.dumps(str(lib), ensure_ascii=False)}
[[lean_lib]]
name = "CensusSupport"
roots = ["CensusGrammar","CensusBatch","CensusTasks","CensusKeys","CensusResident","CensusSlices","CensusText","CensusComposition"]
moreLeanArgs = ["--error=hasSorry"]
[[lean_exe]]
name = "census"
root = "Census"
[[lean_exe]]
name = "suppliers"
root = "CensusProviders"
""")
    shutil.copyfile(lib / 'lean-toolchain', work / 'lean-toolchain')
    for src in HERE.glob('Census*.lean'):
        shutil.copyfile(src, work / src.name)
    module = Path('ViveProofs/Specification/Modules.lean')
    support = work / 'CensusBatch.lean'
    if (lib / module).is_file():
        support.write_text('import ViveProofs.Specification.Modules\n')
    else:
        # Build the shared per-file reader on compilers preceding the module API.
        shutil.copyfile(HERE.parent / module.with_name('FileReader.lean'), support)
    task_reader = lib / 'tools/CensusTasks.lean'
    if task_reader.is_file():
        shutil.copyfile(task_reader, work / task_reader.name)
    else:
        (work / task_reader.name).write_text(
            'import Vive.Compiler.Coverage.File\n'
            'def Census.sourceTasks (_ : Vive.Compiler.Coverage.FileInput) : List (String × Vive.JsonOutput.Value) := []\n')
    if not (lib / 'ViveProofs/CoreSyntax/Composition/Prepared.lean').is_file():
        (work / 'CensusComposition.lean').write_text(
            'import Vive.Compiler.Coverage.File\n'
            'def Census.composition (_ : Vive.Compiler.Coverage.FileInput) : IO (List (String × Vive.JsonOutput.Value)) := pure []\n')
    text_reader = lib / 'tools/CensusText.lean'
    if text_reader.is_file():
        shutil.copyfile(text_reader, work / text_reader.name)
    else:
        (work / text_reader.name).write_text(
            'import Vive.Compiler.Coverage.File\n'
            'def Census.fileText (_ : α) : List (String × Vive.JsonOutput.Value) := []\n'
            'def Census.clientText (_ : α) (_ : β) : List (String × Vive.JsonOutput.Value) := []\n'
            'def Census.packageText (_ : α) (_ : String) : List (String × Vive.JsonOutput.Value) := []\n')
    readers = [('CensusKeys', 'StructuralKeys', 'keyClaims'),
               ('CensusResident', 'Resident/Sort/Contract', 'residentClaims'),
               ('CensusSlices', 'Slices', 'sliceClaims')]
    for module, library, check in readers:
        if not (lib / f'ViveProofs/Libraries/{library}.lean').is_file():
            (work / f'{module}.lean').write_text(
                'import Vive.Compiler.Coverage.File\n'
                f'def Census.{check} (_ : Vive.Compiler.Correspondence.Selection.Validation src input graph named root) : '
                'List (String × Vive.JsonOutput.Value) := []\n')
    # ModuleGraph.bundled looks three levels above the executable for std.
    (work / 'std').symlink_to(source / 'core/std', target_is_directory=True)
    targets = ['census', 'suppliers'] if discover else ['census']
    subprocess.run([lake, 'build', *targets], cwd=work, check=True, stdout=sys.stderr)
    return work / '.lake/build/bin/census', version


def generate_clients(source, cohort, revision):
    """Generate clients with the harness's declaration reader, once per fresh cohort."""
    jobs = [job for job in cohort if job['kind'] == 'forwarding']
    if not jobs:
        return
    lib = HERE.parent
    lake = lake_for(lib, os.getenv('LAKE'))
    subprocess.run([lake, 'build', '+ViveProofs.Libraries.Forwarding'], cwd=lib, check=True, stdout=sys.stderr)
    command = [lake, 'env', 'lean', '--run', 'tools/GenerateForwarding.lean']
    paths = [source / job['path'] for job in jobs]
    results = subprocess.check_output([*command, *paths], text=True, cwd=lib)
    for job, line in zip(jobs, results.splitlines(), strict=True):
        client = json.loads(line)
        job['generated'] = dict(revision=revision, **client)
        if 'label' in client:
            job['copies'] = {client['label']: job['path']}


def query(source, prepared, exe, job):
    directory = prepared if job['kind'] == 'fixture' else source
    request = {'path': job['path'], 'provider': job.get('provider')}
    if job['kind'] == 'host':
        request['grants'] = job['grants'].replace('$ORIGIN', str(source / job['path']))
    if reason := job.get('generated', {}).get('error'):
        return dict(unavailable=reason, stage='generate')
    if job['kind'] in ('staged', 'vendored', 'forwarding'):
        request['path'] = str(inputs.vendor(source, source.parent / job['kind'], job))
    if job['kind'] in ('package', 'fixture'):
        cmd = [sys.executable, source / 'core/tools/packages/editor.py', directory / job['path']]
        resolver = subprocess.run(cmd, capture_output=True, text=True, cwd=source)
        if resolver.returncode:
            return dict(unavailable=resolver.stderr.strip(), stage='manifest', resolverExit=resolver.returncode)
        request['packages'] = json.loads(resolver.stdout)
    run = subprocess.run([exe], input=json.dumps(request), capture_output=True, text=True, cwd=directory)
    if run.returncode:
        return dict(failed=run.stderr.strip(),exit=run.returncode)
    row = json.loads(run.stdout)
    if 'unavailable' in row:
        row['stage'] = 'load/admit'
    return dict(exit=run.returncode, **row)


def repeat(previous, prepared):
    with tarfile.open(previous) as f:
        meta = json.load(f.extractfile('meta.json'))
        cohort = json.load(f.extractfile('cohort.json'))
        if prepared is not None:
            for member in f:
                if member.name.startswith('fixture/'):
                    f.extract(member, prepared.parent, filter='data')
        return meta, cohort


def run(args, work):
    compiler = args.compiler.resolve()
    current = inputs.git(compiler, 'rev-parse', 'HEAD')
    harness = inputs.git(ROOT, 'rev-parse', 'HEAD')
    changes = inputs.git(compiler, 'diff', '--name-only', 'HEAD', '--', 'core', 'proofs/lean').splitlines()
    source = work / 'source'
    prepared = work / 'fixture'
    prepared.mkdir()

    def selected(path):
        return not args.select or any(fnmatchcase(str(path), pat) for pat in args.select)

    previous = args.repeat or args.discover or args.imports
    if previous:
        meta, cohort = repeat(previous, prepared if args.repeat else None)
        revision = meta['sourceRevision']
        built = meta['fixtureCompiler'] if args.repeat else current
        projects = meta.get('applications', {})
    else:
        revision = inputs.git(compiler, 'rev-parse', args.source_revision or 'HEAD')
        built = current
        projects = args.application
    grammar = meta.get('grammarRevision', revision) if previous else revision
    if args.grammar_revision:
        grammar = inputs.git(compiler, 'rev-parse', args.grammar_revision)
    inputs.extract(compiler, revision, source)
    if grammar != revision:
        path = 'surface/spec/grammar.ebnf'
        (source / path).write_bytes(subprocess.check_output(['git', 'show', f'{grammar}:{path}'], cwd=compiler))
    edition = None
    if (compiler / 'proofs/lean/ViveProofs/CoreSyntax/Composition/Prepared.lean').is_file():
        pinned = meta.get('compositionRevision') if previous else None
        edition = inputs.git(compiler, 'rev-parse', args.composition_revision or pinned or current)
        pair = work / 'grammars'
        for path in ('surface/spec/grammar.ebnf', 'core/spec/SPEC.md'):
            (pair / path).parent.mkdir(parents=True, exist_ok=True)
            (pair / path).write_bytes(subprocess.check_output(['git', 'show', f'{edition}:{path}'], cwd=compiler))
        os.environ['VIVE_CENSUS_COMPOSITION_DIR'] = str(pair)
    applications = inputs.applications(source, projects)
    if not previous:
        cohort = inputs.contexts(source)
    def wanted(job):
        kind = 'package' if job['kind'] == 'fixture' else job['kind']
        return selected(job['path']) and (not args.kind or kind in args.kind)

    if args.imports:
        cohort = providers.imports(args.imports, source)
    if not args.discover:
        cohort = list(filter(wanted, cohort))
        if not cohort:
            raise ValueError('no input matched this selection')
    if not previous:
        generate_clients(source, cohort, harness)
    pack = not previous and any(job['kind'] == 'package' for job in cohort)
    exe, version = build(compiler, work / 'build', source, pack, discover=args.discover)
    if args.discover:
        pairs = providers.discover(args.discover, source, prepared, exe.with_name('suppliers'), selected, current)
        cohort = list(filter(wanted, pairs))
    if pack:
        cohort.extend(inputs.prepare(source, prepared, compiler, selected))
    raw = work / 'raw'
    raw.mkdir()

    def survey(job_number):
        n, job = job_number
        row = dict(input=job, **query(source, prepared, exe, job))
        line = json.dumps(row, separators=(',', ':')).replace(str(work), '$CENSUS')
        path = raw / f'{n}.json'
        path.write_text(line + '\n')

    # Start the large files first. Preserve cohort order in the archive.
    jobs = sorted(enumerate(cohort), key=lambda pair: (source / pair[1]['path']).stat().st_size, reverse=True)
    with ThreadPoolExecutor() as pool:
        list(pool.map(survey, jobs))
    result_file = work / 'results.jsonl'
    with result_file.open('wb') as output:
        for n in range(len(cohort)):
            path = raw / f'{n}.json'
            with path.open('rb') as f:
                shutil.copyfileobj(f, output)
            path.unlink()

    meta = dict(sourceRevision=revision, grammarRevision=grammar, compositionRevision=edition, applications=applications,
                compilerRevision=current, fixtureCompiler=built,
                harnessRevision=harness, trackedCompilerChanges=changes,
                toolchain=version, machine=platform.machine())
    with result_file.open() as f:
        summary = report.summary(map(json.loads, f))
    for name, data in [('meta', meta), ('cohort', cohort), ('summary', summary)]:
        (work / f'{name}.json').write_text(json.dumps(data, indent=2) + '\n')
    with TemporaryDirectory(dir=args.report.parent) as d:
        result = Path(d) / 'census.tar.xz'
        with tarfile.open(result, 'w:xz', preset=1) as archive:
            for name in ('meta.json', 'cohort.json', 'summary.json', 'fixture', 'results.jsonl'):
                archive.add(work / name, arcname=name)
        result.replace(args.report)
    report.print_totals(summary)
    return int(any(v['inputs'].get('failed') for v in summary.values()))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest='command', required=True)
    p = commands.add_parser('run', help='produce a tar.xz with inputs and per-entry reader results')
    p.add_argument('report', type=Path)
    p.add_argument('--compiler', type=Path, default=ROOT, help='checkout to build the readers from')
    p.add_argument('--application', choices=PINS, action='append',
                   help="include this application's benchmark pin when creating a corpus")
    choice = p.add_mutually_exclusive_group()
    choice.add_argument('--source-revision', help='Git revision of the source corpus, defaults to compiler HEAD')
    choice.add_argument('--repeat', type=Path, help='replay the source revision, queries and fixtures from this archive')
    choice.add_argument('--imports', type=Path, help='promote imported modules of supplied clients to entries with the same provider')
    choice.add_argument('--discover', type=Path, help='try supplied providers for unadmitted files in this archive')
    p.add_argument('--composition-revision', help='Git revision of the paired Surface and Core grammars for composition queries')
    p.add_argument('--grammar-revision', help='use the Surface EBNF from this Git revision for recognition')
    p.add_argument('--select', action='append', help='include sources or manifests matching this glob')
    p.add_argument('--kind', choices=['file', 'package', 'client', 'binding', 'vendored', 'host', 'forwarding', 'trial', 'family', 'dependency', 'staged'], action='append',
                   help='limit the survey to this input context, including fixture variants for packages')
    p = commands.add_parser('compare', help='compare per-entry coverage for two runs')
    p.add_argument('before', type=Path)
    p.add_argument('after', type=Path)
    p = commands.add_parser('paths', help='count distinct file paths across contexts in a shared source tree')
    p.add_argument('archives', nargs='+', type=Path)
    args = parser.parse_args()
    if args.command == 'paths':
        print(json.dumps(report.source_paths(args.archives), indent=2))
        return 0
    if args.command == 'compare':
        print(json.dumps(report.compare(args.before, args.after), indent=2))
        return 0
    with TemporaryDirectory(prefix='vive-proof-census-') as d:
        return run(args, Path(d).resolve())


if __name__ == '__main__':
    sys.exit(main())
